#![allow(clippy::duplicate_mod)]

use core::fmt;

use fictionet_buf::Fork;
use p256::elliptic_curve::sec1::ToSec1Point;
use zeroize::Zeroizing;

use crate::budget::crypto::{BytePayment, CryptoRoom};
use crate::crypto::{
    ActiveExchange, ActiveKeyExchange, FfdheGroup, SecureRandom, SharedSecret, SupportedKxGroup,
};
use crate::error::{Error, PeerMisbehaved};
use crate::msgs::enums::NamedGroup;

/// An elliptic-curve key-exchange group of this provider.
///
/// Its secrets are drawn from the random source the connection's provider
/// gives, and its exchanges are plain values, so a connection that holds
/// one forks with it.
#[derive(Clone, Copy)]
pub struct KxGroup {
    /// The IANA "TLS Supported Groups" name of the group
    name: NamedGroup,

    /// Whether the algorithm is allowed by FIPS
    ///
    /// `SupportedKxGroup::fips()` is true if and only if the algorithm is allowed,
    /// _and_ the implementation is FIPS-validated.
    fips_allowed: bool,

    public_len: usize,
    secret_len: usize,
}

impl SupportedKxGroup for KxGroup {
    fn start_room(&self) -> usize {
        size_of::<crate::crypto::KeyExchange>() + self.secret_len
    }

    fn public_key_len(&self) -> usize {
        self.public_len
    }

    fn start(
        &self,
        room: &mut CryptoRoom,
        random: &dyn SecureRandom,
    ) -> Result<ActiveExchange, Error> {
        let payment = room.boxed::<crate::crypto::KeyExchange>()?;
        let output = room.bytes(self.secret_len)?;
        let secret = match self.name {
            NamedGroup::X25519 => {
                let mut bytes = Zeroizing::new([0; 32]);
                random.fill(bytes.as_mut())?;
                Secret::X25519(x25519_dalek::StaticSecret::from(*bytes))
            }
            NamedGroup::secp256r1 => loop {
                let mut bytes = Zeroizing::new([0; 32]);
                random.fill(bytes.as_mut())?;
                if let Ok(secret) = p256::SecretKey::from_slice(bytes.as_ref()) {
                    break Secret::P256(secret);
                }
            },
            NamedGroup::secp384r1 => loop {
                let mut bytes = Zeroizing::new([0; 48]);
                random.fill(bytes.as_mut())?;
                if let Ok(secret) = p384::SecretKey::from_slice(bytes.as_ref()) {
                    break Secret::P384(secret);
                }
            },
            _ => unreachable!("a group of this provider"),
        };
        let mut public = [0; MAX_PUBLIC];
        match &secret {
            Secret::X25519(secret) => public[..self.public_len]
                .copy_from_slice(x25519_dalek::PublicKey::from(secret).as_bytes()),
            Secret::P256(secret) => public[..self.public_len]
                .copy_from_slice(secret.public_key().to_sec1_point(false).as_bytes()),
            Secret::P384(secret) => public[..self.public_len]
                .copy_from_slice(secret.public_key().to_sec1_point(false).as_bytes()),
        }
        let exchange = payment.build(
            KeyExchange {
                secret,
                public,
                public_len: self.public_len,
                group: self.name,
            }
            .into(),
        );
        Ok(ActiveExchange::new(exchange, output))
    }

    fn ffdhe_group(&self) -> Option<FfdheGroup<'static>> {
        None
    }

    fn name(&self) -> NamedGroup {
        self.name
    }

    fn fips(&self) -> bool {
        self.fips_allowed && super::fips()
    }
}

impl fmt::Debug for KxGroup {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.name.fmt(f)
    }
}

/// Ephemeral ECDH on curve25519 (see RFC7748)
pub static X25519: &KxGroup = &KxGroup {
    name: NamedGroup::X25519,

    // "Curves that are included in SP 800-186 but not included in SP 800-56Arev3 are
    //  not approved for key agreement. E.g., the ECDH X25519 and X448 key agreement
    //  schemes (defined in RFC 7748) that use Curve25519 and Curve448, respectively,
    //  are not compliant to SP 800-56Arev3."
    // -- <https://csrc.nist.gov/csrc/media/Projects/cryptographic-module-validation-program/documents/fips%20140-3/FIPS%20140-3%20IG.pdf>
    fips_allowed: false,

    public_len: 32,
    secret_len: 32,
};

/// Ephemeral ECDH on secp256r1 (aka NIST-P256)
pub static SECP256R1: &KxGroup = &KxGroup {
    name: NamedGroup::secp256r1,
    fips_allowed: true,
    public_len: 65,
    secret_len: 32,
};

/// Ephemeral ECDH on secp384r1 (aka NIST-P384)
pub static SECP384R1: &KxGroup = &KxGroup {
    name: NamedGroup::secp384r1,
    fips_allowed: true,
    public_len: 97,
    secret_len: 48,
};

/// The longest public key of these groups: an uncompressed P-384 point.
const MAX_PUBLIC: usize = 97;

/// A secret of one of the groups. Each zeroizes itself when dropped,
/// including on a failure path.
enum Secret {
    X25519(x25519_dalek::StaticSecret),
    P256(p256::SecretKey),
    P384(p384::SecretKey),
}

/// An in-progress key exchange: our secret and our public key.
pub(crate) struct KeyExchange {
    secret: Secret,
    public: [u8; MAX_PUBLIC],
    public_len: usize,
    group: NamedGroup,
}

/// A fork holds a copy of the same secret, so it completes the exchange as
/// the original would.
impl Fork for KeyExchange {
    fn fork(&self) -> Self {
        Self {
            secret: match &self.secret {
                Secret::X25519(secret) => Secret::X25519(secret.clone()),
                Secret::P256(secret) => Secret::P256(secret.clone()),
                Secret::P384(secret) => Secret::P384(secret.clone()),
            },
            public: self.public,
            public_len: self.public_len,
            group: self.group,
        }
    }
}

fn invalid_share() -> Error {
    PeerMisbehaved::InvalidKeyShare.into()
}

/// Whether `point` is shaped as an uncompressed point of `len` bytes.
///
/// See `UncompressedPointRepresentation`, which is a retelling of SEC1
/// section 2.3.3 "Elliptic-Curve-Point-to-Octet-String Conversion"
/// <https://datatracker.ietf.org/doc/html/rfc8446#section-4.2.8.2>. Parsing
/// the point then rejects points off the curve and the identity.
fn uncompressed_point(point: &[u8], len: usize) -> bool {
    point.len() == len && point.first() == Some(&0x04)
}

impl KeyExchange {
    /// Completes the exchange with the peer's share `peer`.
    pub(crate) fn complete_value(
        self,
        peer: &[u8],
        output: BytePayment,
    ) -> Result<SharedSecret, Error> {
        match &self.secret {
            Secret::X25519(secret) => {
                let bytes: [u8; 32] = peer.try_into().map_err(|_| invalid_share())?;
                let shared = secret.diffie_hellman(&x25519_dalek::PublicKey::from(bytes));
                if !shared.was_contributory() {
                    return Err(invalid_share());
                }
                SharedSecret::new(shared.as_bytes().as_slice(), output)
            }
            Secret::P256(secret) => {
                if !uncompressed_point(peer, 65) {
                    return Err(invalid_share());
                }
                let public = p256::PublicKey::from_sec1_bytes(peer).map_err(|_| invalid_share())?;
                let shared =
                    p256::ecdh::diffie_hellman(secret.to_nonzero_scalar(), public.as_affine());
                SharedSecret::new(&shared.raw_secret_bytes()[..], output)
            }
            Secret::P384(secret) => {
                if !uncompressed_point(peer, 97) {
                    return Err(invalid_share());
                }
                let public = p384::PublicKey::from_sec1_bytes(peer).map_err(|_| invalid_share())?;
                let shared =
                    p384::ecdh::diffie_hellman(secret.to_nonzero_scalar(), public.as_affine());
                SharedSecret::new(&shared.raw_secret_bytes()[..], output)
            }
        }
    }
}

impl ActiveKeyExchange for KeyExchange {
    fn complete(
        self: alloc::boxed::Box<Self>,
        peer: &[u8],
        output: BytePayment,
    ) -> Result<SharedSecret, Error> {
        (*self).complete_value(peer, output)
    }

    fn ffdhe_group(&self) -> Option<FfdheGroup<'static>> {
        None
    }

    /// Return the group being used.
    fn group(&self) -> NamedGroup {
        self.group
    }

    /// Return the public key being used.
    fn pub_key(&self) -> &[u8] {
        &self.public[..self.public_len]
    }
}

#[cfg(test)]
mod tests {
    use std::format;

    #[test]
    fn kxgroup_fmt_yields_name() {
        assert_eq!("X25519", format!("{:?}", super::X25519));
    }
}

#[cfg(bench)]
mod benchmarks {
    #[bench]
    fn bench_x25519(b: &mut test::Bencher) {
        bench_any(b, super::X25519);
    }

    #[bench]
    fn bench_ecdh_p256(b: &mut test::Bencher) {
        bench_any(b, super::SECP256R1);
    }

    #[bench]
    fn bench_ecdh_p384(b: &mut test::Bencher) {
        bench_any(b, super::SECP384R1);
    }

    fn bench_any(b: &mut test::Bencher, kxg: &dyn super::SupportedKxGroup) {
        b.iter(|| {
            let mut room = CryptoRoom::new(None);
            assert!(room.reserve(kxg.start_room()));
            let akx = kxg
                .start(&mut room, &*super::super::default_provider().secure_random)
                .unwrap();
            let pub_key = akx.pub_key().to_vec();
            test::black_box(akx.complete(&pub_key).unwrap());
        });
    }
}

#[cfg(all(test, feature = "std"))]
mod costs {
    use super::*;
    use crate::budget::costs::alloc;
    use crate::budget::costs::cost::{Charged, Costs, Linear};
    use crate::budget::testing::Limit;
    use crate::budget::{BudgetHandle, BufferBudget};
    use crate::sync::Arc;
    use core::sync::atomic::{AtomicUsize, Ordering};

    struct Checked {
        limit: Arc<Limit>,
        previous_live: AtomicUsize,
    }

    impl BufferBudget for Checked {
        fn take(&self, bytes: usize) -> bool {
            self.limit.take(bytes)
        }
        fn give_back(&self, bytes: usize) {
            self.limit.give_back(bytes);
            let live = self.previous_live.load(Ordering::Relaxed) as i128 + alloc::live_now();
            assert!(
                live <= self.limit.used() as i128,
                "key exchange refunded live storage"
            );
        }
    }

    #[test]
    fn all_groups_keep_concrete_exchange_and_shared_output_paid() {
        let no_requests = Linear {
            num: 0,
            den: 1,
            fixed: 0,
        };
        let random = super::super::default_provider().secure_random;
        for group in [X25519, SECP256R1, SECP384R1] {
            let bytes = group.start_room();
            let mut peer_room = CryptoRoom::new(None);
            assert!(peer_room.reserve(bytes));
            let peer = group.start(&mut peer_room, &*random).unwrap();
            for valid in [false, true] {
                let limit = Limit::new(bytes - 1);
                let checked = Arc::new(Checked {
                    limit: limit.clone(),
                    previous_live: AtomicUsize::new(0),
                });
                let mut room = CryptoRoom::new(Some(BudgetHandle::from_shared(checked.clone())));
                let mut costs = Costs::new("concrete key exchange");
                costs.step(0, 0, no_requests, || {
                    assert!(!room.reserve(bytes));
                    assert!(matches!(
                        group.start(&mut room, &*random),
                        Err(Error::InvalidCryptoBudget)
                    ));
                    assert!(room.reserve(bytes - 1));
                    assert!(matches!(
                        group.start(&mut room, &*random),
                        Err(Error::InvalidCryptoBudget)
                    ));
                    room.release();
                    assert_eq!(limit.used(), 0);
                    Charged::new((), 0)
                });
                limit.set_limit(bytes);
                let exchange = costs.step(0, 0, no_requests, || {
                    assert!(room.reserve(bytes));
                    let exchange = group.start(&mut room, &*random).unwrap();
                    assert_eq!(exchange.pub_key().len(), group.public_key_len());
                    assert_eq!(limit.used(), bytes);
                    Charged::new(exchange, bytes)
                });
                assert_eq!(costs.live(), size_of::<crate::crypto::KeyExchange>());
                checked.previous_live.store(costs.live(), Ordering::Relaxed);
                let secret = costs.step(
                    peer.pub_key().len(),
                    limit.used(),
                    Linear {
                        num: 0,
                        den: 1,
                        fixed: group.secret_len,
                    },
                    || {
                        drop(room);
                        assert_eq!(limit.used(), bytes);
                        let result = exchange.complete(if valid { peer.pub_key() } else { &[] });
                        assert_eq!(result.is_ok(), valid);
                        if let Ok(secret) = &result {
                            assert_eq!(secret.secret_bytes().len(), group.secret_len);
                            assert_eq!(limit.used(), group.secret_len);
                        } else {
                            assert_eq!(limit.used(), 0);
                        }
                        Charged::new(result.ok(), 0)
                    },
                );
                assert_eq!(costs.live(), if valid { group.secret_len } else { 0 });
                checked.previous_live.store(costs.live(), Ordering::Relaxed);
                costs.step(0, limit.used(), no_requests, || {
                    drop(secret);
                    assert_eq!(limit.used(), 0);
                    Charged::new((), 0)
                });
                assert_eq!(costs.live(), 0);
                costs.print();
            }
        }
    }
}

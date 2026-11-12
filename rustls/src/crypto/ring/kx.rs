#![allow(clippy::duplicate_mod)]

use alloc::boxed::Box;
use core::fmt;

use super::ring_like::agreement;
use super::ring_like::rand::SystemRandom;
use crate::budget::crypto::{BytePayment, CryptoRoom};
use crate::crypto::{
    ActiveExchange, ActiveKeyExchange, FfdheGroup, SharedSecret, SupportedKxGroup,
};
use crate::error::{Error, PeerMisbehaved};
use crate::msgs::enums::NamedGroup;
use crate::rand::GetRandomFailed;

/// A key-exchange group supported by *ring*.
#[derive(Clone, Copy)]
pub struct KxGroup {
    /// The IANA "TLS Supported Groups" name of the group
    name: NamedGroup,

    /// The corresponding ring agreement::Algorithm
    agreement_algorithm: &'static agreement::Algorithm,

    /// Whether the algorithm is allowed by FIPS
    ///
    /// `SupportedKxGroup::fips()` is true if and only if the algorithm is allowed,
    /// _and_ the implementation is FIPS-validated.
    fips_allowed: bool,

    /// Validate the public key encoding required by TLS:
    /// - TLS1.3 outlaws other encodings,
    /// - TLS1.2 negotiates other encodings (we only offer uncompressed), and
    ///   defaults to uncompressed if negotiation is not done.
    ///
    /// This function should return `true` if the basic shape of its argument
    /// is consistent with an uncompressed point encoding.  It does not need
    /// to verify that the point is on the curve (if the curve requires that
    /// for security); ring must do that.
    pub_key_validator: fn(&[u8]) -> bool,
    public_len: usize,
    secret_len: usize,
}

impl SupportedKxGroup for KxGroup {
    fn start_room(&self) -> usize {
        size_of::<KeyExchange>() + self.secret_len
    }

    fn public_key_len(&self) -> usize {
        self.public_len
    }

    fn start(&self, room: &mut CryptoRoom) -> Result<ActiveExchange, Error> {
        let payment = room.boxed::<KeyExchange>()?;
        let output = room.bytes(self.secret_len)?;
        let rng = SystemRandom::new();
        let priv_key = agreement::EphemeralPrivateKey::generate(self.agreement_algorithm, &rng)
            .map_err(|_| GetRandomFailed)?;

        let pub_key = priv_key.compute_public_key().map_err(|_| GetRandomFailed)?;

        let exchange = payment.build(KeyExchange {
            name: self.name,
            agreement_algorithm: self.agreement_algorithm,
            priv_key,
            pub_key,
            pub_key_validator: self.pub_key_validator,
        });
        Ok(ActiveExchange::new(
            exchange.erase::<dyn ActiveKeyExchange>(),
            output,
        ))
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
    agreement_algorithm: &agreement::X25519,

    // "Curves that are included in SP 800-186 but not included in SP 800-56Arev3 are
    //  not approved for key agreement. E.g., the ECDH X25519 and X448 key agreement
    //  schemes (defined in RFC 7748) that use Curve25519 and Curve448, respectively,
    //  are not compliant to SP 800-56Arev3."
    // -- <https://csrc.nist.gov/csrc/media/Projects/cryptographic-module-validation-program/documents/fips%20140-3/FIPS%20140-3%20IG.pdf>
    fips_allowed: false,

    pub_key_validator: |point: &[u8]| point.len() == 32,
    public_len: 32,
    secret_len: 32,
};

/// Ephemeral ECDH on secp256r1 (aka NIST-P256)
pub static SECP256R1: &KxGroup = &KxGroup {
    name: NamedGroup::secp256r1,
    agreement_algorithm: &agreement::ECDH_P256,
    fips_allowed: true,
    pub_key_validator: uncompressed_point,
    public_len: 65,
    secret_len: 32,
};

/// Ephemeral ECDH on secp384r1 (aka NIST-P384)
pub static SECP384R1: &KxGroup = &KxGroup {
    name: NamedGroup::secp384r1,
    agreement_algorithm: &agreement::ECDH_P384,
    fips_allowed: true,
    pub_key_validator: uncompressed_point,
    public_len: 97,
    secret_len: 48,
};

fn uncompressed_point(point: &[u8]) -> bool {
    // See `UncompressedPointRepresentation`, which is a retelling of
    // SEC1 section 2.3.3 "Elliptic-Curve-Point-to-Octet-String Conversion"
    // <https://datatracker.ietf.org/doc/html/rfc8446#section-4.2.8.2>
    matches!(point.first(), Some(0x04))
}

/// An in-progress key exchange.  This has the algorithm,
/// our private key, and our public key.
struct KeyExchange {
    name: NamedGroup,
    agreement_algorithm: &'static agreement::Algorithm,
    priv_key: agreement::EphemeralPrivateKey,
    pub_key: agreement::PublicKey,
    pub_key_validator: fn(&[u8]) -> bool,
}

impl ActiveKeyExchange for KeyExchange {
    /// Completes the key exchange, given the peer's public key.
    fn complete(self: Box<Self>, peer: &[u8], output: BytePayment) -> Result<SharedSecret, Error> {
        if !(self.pub_key_validator)(peer) {
            return Err(PeerMisbehaved::InvalidKeyShare.into());
        }
        let peer_key = agreement::UnparsedPublicKey::new(self.agreement_algorithm, peer);
        super::ring_shim::agree_ephemeral(self.priv_key, &peer_key, output)
    }

    fn ffdhe_group(&self) -> Option<FfdheGroup<'static>> {
        None
    }

    /// Return the group being used.
    fn group(&self) -> NamedGroup {
        self.name
    }

    /// Return the public key being used.
    fn pub_key(&self) -> &[u8] {
        self.pub_key.as_ref()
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
            let akx = kxg.start(&mut room).unwrap();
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
        for group in [X25519, SECP256R1, SECP384R1] {
            let bytes = group.start_room();
            let mut peer_room = CryptoRoom::new(None);
            assert!(peer_room.reserve(bytes));
            let peer = group.start(&mut peer_room).unwrap();
            for valid in [false, true] {
                let limit = Limit::new(bytes - 1);
                let checked = Arc::new(Checked {
                    limit: limit.clone(),
                    previous_live: AtomicUsize::new(0),
                });
                let mut room = CryptoRoom::new(Some(BudgetHandle::from_shared(checked.clone())));
                let mut costs = Costs::new("concrete ring key exchange");
                costs.step(0, 0, no_requests, || {
                    assert!(!room.reserve(bytes));
                    assert!(matches!(
                        group.start(&mut room),
                        Err(Error::InvalidCryptoBudget)
                    ));
                    assert!(room.reserve(bytes - 1));
                    assert!(matches!(
                        group.start(&mut room),
                        Err(Error::InvalidCryptoBudget)
                    ));
                    room.release();
                    assert_eq!(limit.used(), 0);
                    Charged::new((), 0)
                });
                limit.set_limit(bytes);
                let exchange = costs.step(0, 0, no_requests, || {
                    assert!(room.reserve(bytes));
                    let exchange = group.start(&mut room).unwrap();
                    assert_eq!(exchange.pub_key().len(), group.public_key_len());
                    assert_eq!(limit.used(), bytes);
                    Charged::new(exchange, bytes)
                });
                assert_eq!(costs.live(), size_of::<KeyExchange>());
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

//! A value's [`Heap`] measure is what the allocator holds for it, and a
//! value parsed with [`parse_paid`] is charged exactly that. An SSH key
//! exchange allocates no more than the scratch its transport states.

use std::collections::VecDeque;

use crate::common::alloc::{left_allocated, measuring};
use fictionet::heap_of;
use fictionet::stdlib::codec::{Heap, HeapBound, most_list_places, parse_paid};
use fictionet::stdlib::layer::Budget;
use fictionet::{Entropy, Seed, SeededEntropy};

struct Record {
    name: String,
    lines: Vec<Vec<u8>>,
    queue: VecDeque<u32>,
    note: Option<Box<str>>,
    code: u16,
}

heap_of! { Record { name, lines, queue, note, code } }

/// A record grown the ways code grows values: pushed, collected,
/// reserved, boxed, and sometimes left empty.
fn record(rng: &SeededEntropy) -> Record {
    let mut name = String::new();
    for _ in 0..rng.random_below(40) {
        name.push('n');
    }
    let lines = (0..rng.random_below(6))
        .map(|_| {
            let mut line = Vec::with_capacity(rng.random_below(16) as usize);
            line.extend((0..rng.random_below(24)).map(|b| b as u8));
            line
        })
        .collect();
    let mut queue = VecDeque::new();
    for value in 0..rng.random_below(20) {
        queue.push_back(value as u32);
    }
    let note = (rng.random_below(2) == 0)
        .then(|| "note".repeat(rng.random_below(5) as usize).into_boxed_str());
    Record {
        name,
        lines,
        queue,
        note,
        code: rng.random_below(9) as u16,
    }
}

#[test]
fn a_measure_is_what_the_allocator_holds() {
    let rng = SeededEntropy::new(Seed::from_u64(3));
    for _ in 0..256 {
        let (record, live) = left_allocated(|| record(&rng));
        assert_eq!(i128::try_from(record.heap()).unwrap(), live);
        assert!(record.code < 9);
    }
}

/// Comma-separated names, each parsed into its own string.
struct Names {
    names: Vec<String>,
}

heap_of! { Names { names } }

/// Each name takes at least its comma; the strings hold at most the bytes
/// of the input.
impl HeapBound for Names {
    fn most_heap(len: usize) -> usize {
        most_list_places::<String>(len + 1, 1) + len
    }
}

fn names(bytes: &[u8]) -> Result<Names, std::str::Utf8Error> {
    let text = std::str::from_utf8(bytes)?;
    Ok(Names {
        names: text.split(',').map(str::to_owned).collect(),
    })
}

#[test]
fn a_paid_parse_is_charged_what_the_allocator_holds() {
    let rng = SeededEntropy::new(Seed::from_u64(5));
    for _ in 0..256 {
        let mut input = Vec::new();
        for name in 0..rng.random_below(48) {
            if name > 0 {
                input.push(b',');
            }
            input.extend((0..rng.random_below(3)).map(|_| b'a'));
        }
        let budget = Budget::new(Names::most_heap(input.len()));
        let (paid, live) = left_allocated(|| parse_paid(&budget, &input, names));
        let paid = paid.expect("the bound fits").expect("the input parses");
        assert_eq!(i128::try_from(paid.charged()).unwrap(), live);
        assert_eq!(budget.used(), paid.charged());
        assert!(paid.charged() <= Names::most_heap(input.len()));
    }
}

/// The client's first key exchange message for `kex`: its share, or for
/// a group exchange its request, from a fixed secret.
fn client_share(kex: fictionet::stdlib::protocols::ssh::transport::Kex) -> Vec<u8> {
    use fictionet::stdlib::protocols::ssh::transport::{DhGroup, Kex};
    use p256::elliptic_curve::sec1::ToSec1Point;
    let string = |number: u8, bytes: &[u8]| {
        let mut out = vec![number];
        out.extend_from_slice(&(bytes.len() as u32).to_be_bytes());
        out.extend_from_slice(bytes);
        out
    };
    let x25519 = |seed| {
        x25519_dalek::PublicKey::from(&x25519_dalek::StaticSecret::from([seed; 32]))
            .as_bytes()
            .to_vec()
    };
    let dh = |group: DhGroup| {
        let p = rsa::BigUint::from_bytes_be(group.prime());
        let g = rsa::BigUint::from_bytes_be(group.generator());
        mpint(
            &g.modpow(&rsa::BigUint::from_bytes_be(&[0x5a; 64]), &p)
                .to_bytes_be(),
        )
    };
    match kex {
        Kex::Curve25519 => string(30, &x25519(9)),
        Kex::Curve25519Libssh => string(30, &x25519(5)),
        Kex::EcdhP256 => string(
            30,
            p256::SecretKey::from_slice(&[3; 32])
                .unwrap()
                .public_key()
                .to_sec1_point(false)
                .as_bytes(),
        ),
        Kex::EcdhP384 => string(
            30,
            p384::SecretKey::from_slice(&[3; 48])
                .unwrap()
                .public_key()
                .to_sec1_point(false)
                .as_bytes(),
        ),
        Kex::EcdhP521 => {
            let mut scalar = [3; 66];
            scalar[0] = 1;
            string(
                30,
                p521::SecretKey::from_slice(&scalar)
                    .unwrap()
                    .public_key()
                    .to_sec1_point(false)
                    .as_bytes(),
            )
        }
        Kex::Sntrup761X25519 => {
            let (public, _) = sntrup761::generate_key_from_seed([4; 32]);
            let mut share = public.as_ref().to_vec();
            share.extend_from_slice(&x25519(6));
            string(30, &share)
        }
        Kex::Group14Sha256 => dh_init(30, &dh(DhGroup::modp_2048())),
        Kex::Group16Sha512 => dh_init(30, &dh(DhGroup::modp_4096())),
        Kex::Group18Sha512 => dh_init(30, &dh(DhGroup::modp_8192())),
        Kex::GroupExchangeSha256 => group_request(2048, 8192, 8192),
    }
}

/// An unsigned magnitude as an mpint's body.
fn mpint(magnitude: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    if magnitude.first().is_some_and(|&b| b >= 0x80) {
        out.push(0);
    }
    out.extend_from_slice(magnitude);
    out
}

/// A message carrying one mpint body as a string.
fn dh_init(number: u8, body: &[u8]) -> Vec<u8> {
    let mut out = vec![number];
    out.extend_from_slice(&(body.len() as u32).to_be_bytes());
    out.extend_from_slice(body);
    out
}

/// Handles `payload` and checks the transport allocated at most the
/// scratch it stated for it, besides what it keeps, and that the scratch
/// is within twice what it allocated.
fn measure_step(
    transport: &mut fictionet::stdlib::protocols::ssh::transport::Transport,
    payload: Vec<u8>,
    sequence: u32,
    freed: usize,
    what: &str,
) {
    use fictionet::stdlib::codec::Decode;
    use fictionet::stdlib::protocols::ssh::transport::TransportEvent;
    let scratch = transport.scratch(&payload);
    let held = transport.held();
    let mut out = Vec::with_capacity(1 << 16);
    let room = out.capacity();
    let event = TransportEvent::Packet { sequence, payload };
    let (answered, stats) = measuring(|| transport.handle(event, &mut out));
    assert!(answered.unwrap().is_none(), "{what}");
    assert_eq!(out.capacity(), room, "{what}: the reply fit the room given");
    // What the transport keeps: its state now, less its state before,
    // with what it freed only on returning.
    let kept = (transport.held() + freed).saturating_sub(held);
    assert!(
        stats.peak_live_bytes <= scratch + kept,
        "{what}: {} bytes live at the peak, more than the scratch {scratch} and the {kept} \
         bytes kept",
        stats.peak_live_bytes
    );
    // The scratch follows from what the exchange works with, not from an
    // allowance: it is within twice what it allocates.
    assert!(
        scratch <= 2 * stats.peak_live_bytes.max(kept),
        "{what}: the scratch {scratch} is more than twice the {} bytes the exchange allocates",
        stats.peak_live_bytes
    );
}

/// Answering a key exchange allocates at most the transport's stated
/// scratch for each message, besides what the transport keeps (the
/// session identifier, a group exchange's group and exponent, and the
/// next incoming keys, which its state's charge covers): for every key
/// exchange method, every kind of host key, and every kind of cipher. An
/// RSA signer's big integers and Diffie-Hellman's are counted too.
#[test]
fn an_ssh_key_exchange_allocates_at_most_its_scratch() {
    use fictionet::stdlib::protocols::ssh::transport::{Curve, DhGroup, HostKey, HostKeys, Kex};
    use std::sync::Arc;

    let keys = [
        ("ssh-ed25519", HostKey::ed25519_from_seed([7; 32]).unwrap()),
        (
            "ecdsa-sha2-nistp256",
            HostKey::ecdsa_from_seed(Curve::P256, [7; 32]).unwrap(),
        ),
        (
            "rsa-sha2-512",
            HostKey::rsa_from_seed([7; 32], 2048).unwrap(),
        ),
        (
            "rsa-sha2-256",
            HostKey::rsa_from_seed([8; 32], 3072).unwrap(),
        ),
    ];
    let suites: [(&str, &str); 4] = [
        ("chacha20-poly1305@openssh.com", "hmac-sha2-256"),
        ("aes256-gcm@openssh.com", "hmac-sha2-256"),
        ("aes128-ctr", "hmac-sha2-512-etm@openssh.com"),
        ("aes256-ctr", "umac-128@openssh.com"),
    ];
    for (host, key) in keys {
        let host_keys = Arc::new(HostKeys::from(key));
        for &kex in Kex::ALL {
            for (cipher, mac) in suites {
                let what = format!("{kex} with {host}, {cipher} and {mac}");
                let (mut transport, freed) =
                    negotiated(host_keys.clone(), None, [kex.name(), host, cipher, mac]);
                let first = client_share(kex);
                if kex.is_group_exchange() {
                    measure_step(&mut transport, first, 1, 0, &format!("{what}, request"));
                    // The request allows 8192 bits only, and RFC 3526's
                    // group 18 is the one group of that size.
                    group_value(&mut transport, &DhGroup::modp_8192(), freed, &what);
                } else {
                    measure_step(&mut transport, first, 1, freed, &what);
                }
            }
        }
    }
}

/// A transport that has taken the client's version line and a KEXINIT
/// naming one key exchange, host key algorithm, cipher and MAC, and the
/// bytes of the two proposals it frees once the exchange is done.
fn negotiated(
    host_keys: std::sync::Arc<fictionet::stdlib::protocols::ssh::transport::HostKeys>,
    moduli: Option<std::sync::Arc<dyn fictionet::stdlib::protocols::ssh::transport::Moduli>>,
    [kex, host, cipher, mac]: [&str; 4],
) -> (
    fictionet::stdlib::protocols::ssh::transport::Transport,
    usize,
) {
    use fictionet::stdlib::codec::Wire;
    use fictionet::stdlib::protocols::ssh::transport::{Transport, TransportEvent};
    use fictionet::stdlib::protocols::ssh::{Identification, Message};
    let mut transport = Transport::new(
        host_keys,
        Identification::new("2.0", "server", None).unwrap(),
    );
    if let Some(moduli) = moduli {
        transport.set_moduli(moduli).unwrap();
    }
    transport.seed([1; 32]).unwrap();
    let mut out = Vec::new();
    transport.start(&mut out).unwrap();
    let peer = Identification::new("2.0", "client", None).unwrap();
    transport
        .handle(TransportEvent::Version(peer), &mut out)
        .unwrap();
    let ours = Message::KexInit(transport.proposal().clone())
        .to_bytes()
        .unwrap();
    let mut proposal = transport.proposal().clone();
    proposal.kex_algorithms = vec![kex.to_owned()];
    proposal.server_host_key_algorithms = vec![host.to_owned()];
    proposal.encryption_client_to_server = vec![cipher.to_owned()];
    proposal.encryption_server_to_client = vec![cipher.to_owned()];
    proposal.mac_client_to_server = vec![mac.to_owned()];
    proposal.mac_server_to_client = vec![mac.to_owned()];
    let theirs = Message::KexInit(proposal).to_bytes().unwrap();
    let event = TransportEvent::Packet {
        sequence: 0,
        payload: theirs.clone(),
    };
    transport.handle(event, &mut out).unwrap();
    (transport, ours.len() + theirs.len())
}

/// A group exchange request for these bounds.
fn group_request(min: u32, preferred: u32, max: u32) -> Vec<u8> {
    let mut request = vec![34];
    for bits in [min, preferred, max] {
        request.extend_from_slice(&bits.to_be_bytes());
    }
    request
}

/// The client's value in `group`, measured as the exchange's second step.
fn group_value(
    transport: &mut fictionet::stdlib::protocols::ssh::transport::Transport,
    group: &fictionet::stdlib::protocols::ssh::transport::DhGroup,
    freed: usize,
    what: &str,
) {
    let p = rsa::BigUint::from_bytes_be(group.prime());
    let g = rsa::BigUint::from_bytes_be(group.generator());
    let e = g.modpow(&rsa::BigUint::from_bytes_be(&[0x5a; 64]), &p);
    measure_step(
        transport,
        dh_init(32, &mpint(&e.to_bytes_be())),
        2,
        freed,
        &format!("{what}, value"),
    );
}

/// A group exchange over Ubuntu's moduli that finds no prime within the
/// request's bounds falls back, as OpenSSH does, to a group larger than
/// the request's largest: RFC 3526's 4096-bit group for (3100, 3100,
/// 3500), and its 8192-bit group for (6200, 6200, 6300). The request is
/// charged for the group the moduli may choose, not the largest the
/// client asked for.
#[test]
fn a_group_exchange_that_falls_back_allocates_at_most_its_scratch() {
    use fictionet::stdlib::protocols::ssh::transport::{DhGroup, HostKey, HostKeys};
    use fictionet_extras::ssh::moduli::OpenSshModuli;
    use std::sync::Arc;
    let host_keys = Arc::new(HostKeys::from(HostKey::ed25519_from_seed([7; 32]).unwrap()));
    let moduli = Arc::new(OpenSshModuli::ubuntu_24_04());
    for ((min, preferred, max), group) in [
        ((3100, 3100, 3500), DhGroup::modp_4096()),
        ((6200, 6200, 6300), DhGroup::modp_8192()),
    ] {
        let what = format!("group exchange {min} {preferred} {max}");
        let (mut transport, freed) = negotiated(
            host_keys.clone(),
            Some(moduli.clone()),
            [
                "diffie-hellman-group-exchange-sha256",
                "ssh-ed25519",
                "aes128-ctr",
                "hmac-sha2-256",
            ],
        );
        let request = group_request(min, preferred, max);
        measure_step(&mut transport, request, 1, 0, &format!("{what}, request"));
        group_value(&mut transport, &group, freed, &what);
    }
}

/// A deliberately wrong part is caught: moduli that choose as Ubuntu's
/// do but say their groups are no larger than the request's largest are
/// not trusted. The larger group they choose was not paid for, and the
/// exchange is refused.
#[test]
fn moduli_that_understate_their_groups_are_refused() {
    use fictionet::stdlib::protocols::ssh::transport::{
        DhGroup, GroupRequest, HostKey, HostKeys, Moduli, TransportError, TransportEvent,
    };
    use fictionet_extras::ssh::moduli::OpenSshModuli;
    use std::sync::Arc;
    struct Understated(OpenSshModuli);
    impl Moduli for Understated {
        fn choose(
            &self,
            request: GroupRequest,
            draw: &mut dyn FnMut(usize) -> usize,
        ) -> Option<DhGroup> {
            self.0.choose(request, draw)
        }
        fn most_bits(&self, request: GroupRequest) -> u32 {
            request.max
        }
    }
    let host_keys = Arc::new(HostKeys::from(HostKey::ed25519_from_seed([7; 32]).unwrap()));
    let (mut transport, _) = negotiated(
        host_keys,
        Some(Arc::new(Understated(OpenSshModuli::ubuntu_24_04()))),
        [
            "diffie-hellman-group-exchange-sha256",
            "ssh-ed25519",
            "aes128-ctr",
            "hmac-sha2-256",
        ],
    );
    let event = TransportEvent::Packet {
        sequence: 1,
        payload: group_request(3100, 3100, 3500),
    };
    assert_eq!(
        transport.handle(event, &mut Vec::new()),
        Err(TransportError::State)
    );
}

/// Checking a signed SSH request allocates at most what
/// `Request::most_verify_heap` states, for users and keys of every
/// length the generator reaches. Ed25519 checks allocate nothing in
/// `ring`, so everything counted is the request's own.
#[test]
fn checking_an_ssh_signature_allocates_at_most_its_bound() {
    use fictionet::stdlib::codec::Wire;
    use fictionet::stdlib::protocols::ssh::auth::{Method, Request};
    use fictionet::stdlib::protocols::ssh::transport::Rfc4253Keys;
    use ring::signature::{Ed25519KeyPair, KeyPair};

    fn string(out: &mut Vec<u8>, bytes: &[u8]) {
        out.extend_from_slice(&(bytes.len() as u32).to_be_bytes());
        out.extend_from_slice(bytes);
    }
    let rng = SeededEntropy::new(Seed::from_u64(23));
    for _ in 0..64 {
        let mut seed = [0; 32];
        rng.fill_random(&mut seed);
        let pair = Ed25519KeyPair::from_seed_unchecked(&seed).unwrap();
        let mut key = Vec::new();
        string(&mut key, b"ssh-ed25519");
        string(&mut key, pair.public_key().as_ref());
        let session_id: Vec<u8> = (0..rng.random_below(65)).map(|b| b as u8).collect();
        let mut request = Request {
            user: "u".repeat(rng.random_below(2000) as usize).into(),
            service: "ssh-connection".into(),
            method: Method::PublicKey {
                algorithm: "ssh-ed25519".into(),
                key,
                host_key: None,
                flag: 1,
                signature: Some(Vec::new()),
            },
        };
        let prefix = request.to_bytes().unwrap();
        let mut signed = Vec::new();
        string(&mut signed, &session_id);
        signed.extend_from_slice(&prefix[..prefix.len() - 4]);
        let signature = pair.sign(&signed);
        let mut blob = Vec::new();
        string(&mut blob, b"ssh-ed25519");
        string(&mut blob, signature.as_ref());
        if let Method::PublicKey { signature, .. } = &mut request.method {
            *signature = Some(blob);
        }
        let raw = request.to_bytes().unwrap();
        let (verified, stats) =
            measuring(|| request.verify_public_key(&session_id, &request.user, &Rfc4253Keys));
        assert!(verified.unwrap());
        let bound = Request::most_verify_heap(raw.len(), session_id.len());
        assert!(
            stats.peak_live_bytes <= bound,
            "checking {} bytes allocated {}, more than the bound {bound}",
            raw.len(),
            stats.peak_live_bytes
        );
    }
}

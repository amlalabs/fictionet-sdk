//! MP_CAPABLE token and IDSN derivation (RFC 8684 §3.1) against the
//! RustCrypto SHA-256, and the token an MP_JOIN SYN carries (§3.2), with the
//! keys the Linux packetdrill suite uses.

use crate::support;

use fictionet_engine_mptcp::capability::{Scalar, key_identity};
use fictionet_proto_mptcp::mptcp::{Join, MptcpOption};
use sha2::{Digest, Sha256};
use support::{Rng, emit, parse};

/// §3.1: "the token MUST be a truncated (most significant 32 bits) SHA-256
/// hash of the key", the IDSN "the least significant 64 bits", and "the key
/// MUST be hashed in network byte order".
fn reference(key: u64) -> (u32, u64) {
    let digest = Sha256::digest(key.to_be_bytes());
    let token = u32::from_be_bytes(digest[..4].try_into().unwrap());
    let idsn = u64::from_be_bytes(digest[24..].try_into().unwrap());
    (token, idsn)
}

#[test]
fn token_and_idsn_match_sha256_for_any_key() {
    let mut rng = Rng::new(256);
    let mut keys: Vec<u64> = (0..20_000).map(|_| rng.next()).collect();
    // The packetdrill keys (ckey=2, skey=2, mp_fastclose ckey=42) and the
    // edges of the key space, each bit alone and its complement.
    keys.extend([0, 1, 2, 42, u64::MAX, u64::MAX - 1, 1 << 63]);
    keys.extend((0..64).map(|bit| 1u64 << bit));
    keys.extend((0..64).map(|bit| !(1u64 << bit)));
    for key in keys {
        let ours = key_identity::<Scalar>(key);
        assert_eq!((ours.token, ours.idsn), reference(key), "key {key:#018x}");
    }
}

/// mp_join_server.pkt: the joining SYN carries `token=sha256_32(skey)`,
/// the token of the listener's key from the first subflow's SYN/ACK. The
/// token a listener derives from its own key routes that SYN (§3.2), and a
/// SYN with another token is the bad-token case (mp_join_server_bad_token.pkt,
/// answered with a RST: §3.8).
#[test]
fn join_syn_token_routes_to_the_key_that_made_it() {
    let mut rng = Rng::new(3_2);
    for _ in 0..1000 {
        let listener_key = rng.next();
        let other_key = rng.next();
        let token = reference(listener_key).0;
        let syn = MptcpOption::Join(Join::Syn {
            backup: rng.flip(),
            address_id: rng.next() as u8,
            token,
            random: rng.next() as u32,
        });
        let wire = emit(&syn, &[]).unwrap();
        let Ok(MptcpOption::Join(Join::Syn { token: carried, .. })) = parse(&wire) else {
            panic!("join SYN does not decode: {wire:02x?}");
        };
        assert_eq!(carried, key_identity::<Scalar>(listener_key).token);
        if reference(other_key).0 != token {
            assert_ne!(carried, key_identity::<Scalar>(other_key).token);
        }
    }
}

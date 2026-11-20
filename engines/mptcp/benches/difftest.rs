//! The difftest lane's paired smoke rows: the same work on our engine and
//! on the fastest reference we can run in process.
//!
//! - `key_identity`: the MP_CAPABLE token and IDSN of one key (RFC 8684
//!   §3.1) against RustCrypto `sha2` 0.11, which uses the SHA extensions
//!   where the CPU has them (Linux's `mptcp_crypto_key_sha` calls the
//!   kernel's generic `sha256`). Ours runs with the proved scalar SHA-256
//!   and with `sha2`'s block function passed in as the hash.
//! - `dss_checksum`: the DSS checksum over the pseudo-header and a 1460
//!   octet mapping (§3.3.1) against the `internet-checksum` crate 0.2.1 over
//!   the same 1476 octets. `checksum-bench` compares the underlying sum
//!   with Linux's and DPDK's C.
//!
//! Each row's result is checked against the other side before timing.

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_engine_mptcp::capability::{self, Scalar, key_identity};
use fictionet_engine_mptcp::dss::checksum;
use sha2::{Digest, Sha256};
use std::hint::black_box;

/// The SHA-256 a world passes for speed: the block function of RustCrypto
/// `sha2`, the backend of `fictionet-crypto`, which uses the SHA extensions
/// where the CPU has them.
struct Sha2Block;

impl capability::Sha256 for Sha2Block {
    fn first_block(block: &[u8; 64]) -> [u32; 8] {
        let mut state = [
            0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
            0x5be0cd19,
        ];
        sha2::block_api::compress256(&mut state, core::slice::from_ref(block));
        state
    }
}

fn main() {
    fictionet_bench_support::main();
}

const KEYS: usize = 256;

fn keys() -> [u64; KEYS] {
    core::array::from_fn(|i| (i as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15))
}

fn sha2_identity(key: u64) -> (u32, u64) {
    let digest = Sha256::digest(key.to_be_bytes());
    let token = u32::from_be_bytes(digest[..4].try_into().unwrap());
    let idsn = u64::from_be_bytes(digest[24..].try_into().unwrap());
    (token, idsn)
}

#[inline(never)]
fn ours_keys<H: capability::Sha256>(keys: &[u64; KEYS]) -> u64 {
    let mut acc = 0u64;
    for &key in keys {
        let identity = key_identity::<H>(black_box(key));
        acc = acc.wrapping_add(u64::from(identity.token) ^ identity.idsn);
    }
    acc
}

#[inline(never)]
fn sha2_keys(keys: &[u64; KEYS]) -> u64 {
    let mut acc = 0u64;
    for &key in keys {
        let (token, idsn) = sha2_identity(black_box(key));
        acc = acc.wrapping_add(u64::from(token) ^ idsn);
    }
    acc
}

/// `ours` is the proved scalar SHA-256; `ours-sha2` is the same key
/// identity with the `sha2` block function passed in; `sha2` is the whole
/// digest from `sha2`.
#[divan::bench(args = ["ours", "ours-sha2", "sha2"])]
fn key_identity_256(bencher: Bencher, side: &str) {
    let keys = keys();
    let expected = sha2_keys(&keys);
    for &key in &keys {
        for ours in [key_identity::<Scalar>(key), key_identity::<Sha2Block>(key)] {
            assert_eq!((ours.token, ours.idsn), sha2_identity(key));
        }
    }
    let run: fn(&[u64; KEYS]) -> u64 = match side {
        "ours" => ours_keys::<Scalar>,
        "ours-sha2" => ours_keys::<Sha2Block>,
        _ => sha2_keys,
    };
    assert_eq!(run(&keys), expected);
    Bench::new(bencher)
        .case(side)
        .items(KEYS)
        .steady_state()
        .run(|| run(black_box(&keys)));
}

const DSN: u64 = 0x0123_4567_89ab_cdef;
const SSN: u32 = 0x0001_0001;
const LEN: usize = 1460;

fn payload() -> Vec<u8> {
    (0..LEN)
        .map(|i| (i.wrapping_mul(151) ^ (i >> 8)) as u8)
        .collect()
}

/// The pseudo-header of RFC 8684 Figure 10 followed by the payload.
fn covered(payload: &[u8]) -> Vec<u8> {
    let mut bytes = Vec::with_capacity(16 + payload.len());
    bytes.extend(DSN.to_be_bytes());
    bytes.extend(SSN.to_be_bytes());
    bytes.extend((LEN as u16).to_be_bytes());
    bytes.extend([0, 0]);
    bytes.extend_from_slice(payload);
    bytes
}

fn reference(bytes: &[u8]) -> u16 {
    let value = u16::from_be_bytes(internet_checksum::checksum(bytes));
    // RFC 8684 writes the all-ones form of zero; both are valid.
    if value == 0 { u16::MAX } else { value }
}

#[divan::bench(args = ["ours", "internet-checksum"])]
fn dss_checksum_1460(bencher: Bencher, side: &str) {
    let payload = payload();
    let bytes = covered(&payload);
    assert_eq!(checksum(DSN, SSN, LEN as u16, &payload), reference(&bytes));
    let bench = Bench::new(bencher).case(side).bytes(LEN).steady_state();
    if side == "ours" {
        bench.run(|| {
            checksum(
                black_box(DSN),
                black_box(SSN),
                LEN as u16,
                black_box(&payload),
            )
        });
    } else {
        bench.run(|| reference(black_box(&bytes)));
    }
}

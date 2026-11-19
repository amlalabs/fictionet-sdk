//! The difftest lane's paired smoke rows: the same work on our engine and
//! on the fastest reference we can run in process.
//!
//! - `key_identity`: the MP_CAPABLE token and IDSN of one key (RFC 8684
//!   §3.1) against RustCrypto `sha2` 0.11, which uses the SHA extensions
//!   where the CPU has them (Linux's `mptcp_crypto_key_sha` calls the
//!   kernel's generic `sha256`).
//! - `dss_checksum`: the DSS checksum over the pseudo-header and a 1460
//!   octet mapping (§3.3.1) against the `internet-checksum` crate 0.2.1 over
//!   the same 1476 octets. `checksum-bench` compares the underlying sum
//!   with Linux's and DPDK's C.
//!
//! Each row's result is checked against the other side before timing.

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_engine_mptcp::capability::key_identity;
use fictionet_engine_mptcp::dss::checksum;
use sha2::{Digest, Sha256};
use std::hint::black_box;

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
fn ours_keys(keys: &[u64; KEYS]) -> u64 {
    let mut acc = 0u64;
    for &key in keys {
        let identity = key_identity(black_box(key));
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

#[divan::bench(args = ["ours", "sha2"])]
fn key_identity_256(bencher: Bencher, side: &str) {
    let keys = keys();
    let expected = sha2_keys(&keys);
    for &key in &keys {
        let ours = key_identity(key);
        assert_eq!((ours.token, ours.idsn), sha2_identity(key));
    }
    let run: fn(&[u64; KEYS]) -> u64 = if side == "ours" { ours_keys } else { sha2_keys };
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

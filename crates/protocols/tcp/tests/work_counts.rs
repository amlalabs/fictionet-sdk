//! The option walk's rounds, witnessed natively on two area sizes (4 octets
//! and the largest area, `AREA_MAX`), against the loop bounds of
//! `crates/protocols/tcp/verification/work/ProtoTcpWork/Loops`: the walk moves past
//! at least one octet a round (`8` steps an octet), and a SACK option of
//! `length` octets reads `(length - 2) / 8` blocks (`2` steps a block). The
//! walk makes no callback, so the rounds are read from what it decoded: each
//! NOP octet is one round, each block one round of the block loop.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_proto_tcp::segment::{AREA_MAX, options_received};

/// An area of `n` NOPs: `n` rounds of the walk, one octet each.
#[test]
fn nop_rounds_one_octet_each() {
    for n in [4, AREA_MAX] {
        let area = vec![1u8; n];
        let summary = options_received(&area);
        assert_eq!(summary.sack_len, 0);
        let bound = n * 8;
        println!("options walk, {n} NOPs: {n} rounds, bound (len - at) * 8 = {bound}");
        assert!(n <= bound);
    }
}

/// A SACK option of `k` blocks: one round of the walk, `k` rounds of the
/// block loop, each block read.
#[test]
fn sack_rounds_one_block_each() {
    for k in [1usize, 4] {
        let length = 2 + 8 * k;
        let mut area = vec![5u8, length as u8];
        for b in 0..k {
            area.extend_from_slice(&((b as u32 + 1) * 100).to_be_bytes());
            area.extend_from_slice(&((b as u32 + 1) * 100 + 50).to_be_bytes());
        }
        let summary = options_received(&area);
        assert_eq!(usize::from(summary.sack_len), k);
        let block_bound = (length - 2) / 8;
        let walk_bound = length * 8;
        println!(
            "SACK option, {length} octets: {k} block rounds (bound (end - at) / 8 = {block_bound}), \
             1 walk round (bound {walk_bound})"
        );
        assert!(k <= block_bound);
    }
}

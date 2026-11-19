//! Linux's and DPDK's Internet checksums, their original C (see build.rs),
//! behind safe calls.
//!
//! Both Linux versions read whole 8-byte words: arm64's `do_csum` from the
//! first byte's word rounded down to a multiple of 8, x86-64's
//! `csum_partial` up to 7 bytes past the last byte. So they take a
//! [`Padded`] message, which has 8 readable bytes on each side.
#![allow(
    unsafe_code,
    reason = "calls into the C, whose reads `Padded` keeps in bounds"
)]

use crate::Padded;
use core::ffi::{c_int, c_void};

unsafe extern "C" {
    /// Linux's `ip_compute_csum`: `csum_fold(csum_partial(buff, len, 0))`
    /// on x86-64, `~do_csum(buff, len)` on arm64.
    fn ip_compute_csum(buff: *const c_void, len: c_int) -> u16;
    /// DPDK's `~rte_raw_cksum(buf, len)` (c/dpdk.c).
    fn fictionet_bench_dpdk(buf: *const c_void, len: usize) -> u16;
}

#[cfg(fictionet_bench_gcc)]
unsafe extern "C" {
    /// `ip_compute_csum` as GCC compiles it.
    fn gcc_ip_compute_csum(buff: *const c_void, len: c_int) -> u16;
    /// `fictionet_bench_dpdk` as GCC compiles it.
    fn fictionet_bench_dpdk_gcc(buf: *const c_void, len: usize) -> u16;
}

/// Linux's Internet checksum of the message, in network order.
///
/// # Panics
///
/// When the message is longer than `i32::MAX` bytes, which Linux's `int`
/// length cannot hold.
#[must_use]
pub fn linux(message: Padded<'_>) -> u16 {
    let bytes = message.bytes();
    let len = c_int::try_from(bytes.len()).expect("a length Linux's int holds");
    // SAFETY: `Padded` keeps 8 readable bytes on each side of `bytes`, which
    // covers every word Linux's code reads, and the C only reads.
    let sum = unsafe { ip_compute_csum(bytes.as_ptr().cast(), len) };
    u16::from_be(sum)
}

/// DPDK's Internet checksum of the message, in network order.
#[must_use]
pub fn dpdk(message: Padded<'_>) -> u16 {
    let bytes = message.bytes();
    // SAFETY: `rte_raw_cksum` reads the `len` bytes from `buf` only.
    let sum = unsafe { fictionet_bench_dpdk(bytes.as_ptr().cast(), bytes.len()) };
    u16::from_be(sum)
}

/// [`linux`] as GCC compiles it (x86-64 Linux with gcc only).
///
/// # Panics
///
/// When the message is longer than `i32::MAX` bytes.
#[cfg(fictionet_bench_gcc)]
#[must_use]
pub fn linux_gcc(message: Padded<'_>) -> u16 {
    let bytes = message.bytes();
    let len = c_int::try_from(bytes.len()).expect("a length Linux's int holds");
    // SAFETY: as in `linux`.
    let sum = unsafe { gcc_ip_compute_csum(bytes.as_ptr().cast(), len) };
    u16::from_be(sum)
}

/// [`dpdk`] as GCC compiles it (x86-64 Linux with gcc only).
#[cfg(fictionet_bench_gcc)]
#[must_use]
pub fn dpdk_gcc(message: Padded<'_>) -> u16 {
    let bytes = message.bytes();
    // SAFETY: as in `dpdk`.
    let sum = unsafe { fictionet_bench_dpdk_gcc(bytes.as_ptr().cast(), bytes.len()) };
    u16::from_be(sum)
}

#![no_std]

#[path = "../../../src/stdlib/network/ip/checksum.rs"]
pub mod checksum;

pub fn incremental_update(hc: u16, old: u16, new: u16) -> u16 {
    checksum::update(hc, old, new)
}

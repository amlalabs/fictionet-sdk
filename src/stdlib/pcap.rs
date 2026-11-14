//! Captures in the pcapng format, which Wireshark and tcpdump read.
//!
//! Default captures contain raw IP with no link layer (`LINKTYPE_RAW`);
//! [`start_ethernet`](crate::stdlib::pcap::start_ethernet) instead preserves original Ethernet frames. Available
//! TLS secrets go in a Decryption Secrets Block, so Wireshark decrypts the
//! TLS in the file with no `SSLKEYLOGFILE` setting. The writer appends one
//! block at a time, so a caller can send a file in pieces as it walks the
//! packets.

/// `LINKTYPE_RAW`: each packet starts with its IPv4 or IPv6 header.
const LINKTYPE_RAW: u16 = 101;
/// The secrets type of a TLS key log: "TLSK".
const TLS_KEY_LOG: u32 = 0x544c_534b;

fn block(out: &mut Vec<u8>, kind: u32, body: &[u8]) {
    let padded = body.len().div_ceil(4) * 4;
    let total = (12 + padded) as u32;
    out.extend_from_slice(&kind.to_le_bytes());
    out.extend_from_slice(&total.to_le_bytes());
    out.extend_from_slice(body);
    out.resize(out.len() + padded - body.len(), 0);
    out.extend_from_slice(&total.to_le_bytes());
}

/// Appends the section header, the one interface and, if `keylog` (an
/// `SSLKEYLOGFILE`) is not empty, its Decryption Secrets Block.
pub fn start(out: &mut Vec<u8>, keylog: &[u8]) {
    start_link(out, keylog, LINKTYPE_RAW);
}

/// Appends a section with one Ethernet interface, preserving complete frames.
pub fn start_ethernet(out: &mut Vec<u8>) {
    start_link(out, &[], 1);
}

fn start_link(out: &mut Vec<u8>, keylog: &[u8], link_type: u16) {
    // Section header: byte-order magic, version 1.0, length unknown.
    let mut shb = Vec::new();
    shb.extend_from_slice(&0x1a2b_3c4du32.to_le_bytes());
    shb.extend_from_slice(&1u16.to_le_bytes());
    shb.extend_from_slice(&0u16.to_le_bytes());
    shb.extend_from_slice(&(-1i64).to_le_bytes());
    block(out, 0x0a0d_0d0a, &shb);
    // One interface. Timestamps are in microseconds, the default.
    let mut idb = Vec::new();
    idb.extend_from_slice(&link_type.to_le_bytes());
    idb.extend_from_slice(&0u16.to_le_bytes());
    idb.extend_from_slice(&0u32.to_le_bytes());
    block(out, 1, &idb);
    if !keylog.is_empty() {
        let mut dsb = Vec::with_capacity(8 + keylog.len() + 3);
        dsb.extend_from_slice(&TLS_KEY_LOG.to_le_bytes());
        dsb.extend_from_slice(&(keylog.len() as u32).to_le_bytes());
        dsb.extend_from_slice(keylog);
        dsb.resize(8 + keylog.len().div_ceil(4) * 4, 0);
        block(out, 0x0000_000a, &dsb);
    }
}

/// Appends one packet with its time in microseconds since the Unix epoch.
/// `original` is its length on the link; `data` may be shorter.
pub fn packet(out: &mut Vec<u8>, micros: u64, original: usize, data: &[u8], comment: Option<&str>) {
    let mut epb = Vec::with_capacity(20 + data.len());
    epb.extend_from_slice(&0u32.to_le_bytes());
    epb.extend_from_slice(&((micros >> 32) as u32).to_le_bytes());
    epb.extend_from_slice(&(micros as u32).to_le_bytes());
    epb.extend_from_slice(&(data.len() as u32).to_le_bytes());
    epb.extend_from_slice(&(original.max(data.len()) as u32).to_le_bytes());
    epb.extend_from_slice(data);
    if let Some(mut comment) = comment {
        epb.resize(20 + data.len().div_ceil(4) * 4, 0);
        while !comment.is_empty() {
            let mut len = comment.len().min(u16::MAX as usize);
            while !comment.is_char_boundary(len) {
                len -= 1;
            }
            epb.extend_from_slice(&1u16.to_le_bytes());
            epb.extend_from_slice(&(len as u16).to_le_bytes());
            epb.extend_from_slice(&comment.as_bytes()[..len]);
            epb.resize(epb.len().div_ceil(4) * 4, 0);
            comment = &comment[len..];
        }
        epb.extend_from_slice(&[0; 4]);
    }
    block(out, 6, &epb);
}


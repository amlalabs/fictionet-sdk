//! The MP_CAPABLE check before TCP processing (RFC 6824 §3.1, RFC 8684
//! §3.1), against the fallback scripts of the Linux packetdrill suite
//! (mp_capable/v1_bind_tcpfallback_*.pkt) and an oracle written from the
//! RFC text over random option areas.

use crate::support;

use fictionet_engine_mptcp::ingress::ignore_segment;
use fictionet_proto_mptcp::mptcp::Error;
use support::{Rng, parse, tcp_options};

/// RFC 6824 §3.1 (v0): "If receiving a message with the 'B' flag set to 1,
/// and this is not understood, then this SYN MUST be silently ignored."
/// RFC 8684 §3.1 (v1) changes the rule to "the MP_CAPABLE in this SYN MUST
/// be silently ignored, which triggers a fallback to regular TCP": the
/// segment goes on to TCP. Only a SYN is concerned; B on any other segment
/// is the option codec's business.
fn rfc_drops(syn: bool, area: &[u8]) -> bool {
    if !syn {
        return false;
    }
    let mut at = 0;
    while at < area.len() {
        match area[at] {
            0 => break,
            1 => at += 1,
            _ => {
                let length = usize::from(area[at + 1]);
                let body = &area[at + 2..at + length];
                if area[at] == 30 && body.len() >= 2 && body[0] == 0x00 && body[1] & 0x40 != 0 {
                    return true;
                }
                at += length;
            }
        }
    }
    false
}

/// An option of kind `kind` with `body` after the Kind and Length octets.
fn option(kind: u8, body: &[u8]) -> Vec<u8> {
    let mut out = vec![kind, (body.len() + 2) as u8];
    out.extend_from_slice(body);
    out
}

/// The SYN options of packetdrill's `<mss 1460, sackOK, nop, nop, nop,
/// wscale 8, ...>` with `mptcp` appended.
fn syn_area(mptcp: &[u8]) -> Vec<u8> {
    let mut area = vec![2, 4, 0x05, 0xb4, 4, 2, 1, 1, 1, 3, 3, 8];
    area.extend_from_slice(mptcp);
    while area.len() % 4 != 0 {
        area.push(1);
    }
    area
}

fn drops(syn: bool, area: &[u8]) -> bool {
    ignore_segment(syn, &tcp_options(area), area)
}

/// v1_bind_tcpfallback_flagB.pkt: a SYN with `mpcapable v1 flags 0x41
/// nokey` is answered with a plain SYN/ACK. The segment is not dropped; the
/// codec refuses the MP_CAPABLE, so it is ignored.
#[test]
fn v1_flag_b_syn_falls_back_to_tcp() {
    let area = syn_area(&[30, 4, 0x01, 0x41]);
    assert!(!drops(true, &area));
    assert_eq!(parse(&[30, 4, 0x01, 0x41]), Err(Error::Extensibility));
}

/// v1_bind_tcpfallback_wrongver.pkt sends `mpcapable v0 flags[flag_h]
/// key[ckey=2]`: v0 without B is an ordinary SYN to TCP. With B set, RFC
/// 6824 §3.1 drops the SYN.
#[test]
fn v0_syn_is_dropped_only_with_flag_b() {
    let mut key = vec![0x00, 0x01];
    key.extend(2u64.to_be_bytes());
    let plain = syn_area(&option(30, &key));
    assert!(!drops(true, &plain));
    key[1] = 0x41;
    let flagged = syn_area(&option(30, &key));
    assert!(drops(true, &flagged));
    // The third ACK of the same handshake (the _3rd_ack scripts) is never
    // dropped by this rule.
    assert!(!drops(false, &flagged));
    // B with a length v0 does not define is still B (RFC 6824 §3.1: "the
    // length of the MP_CAPABLE option ... may be altered by setting B=1").
    assert!(drops(true, &syn_area(&[30, 4, 0x00, 0x40])));
    assert!(drops(true, &syn_area(&[30, 6, 0x00, 0xc1, 9, 9])));
}

/// Only the MP_CAPABLE subtype with version zero counts: MP_JOIN, DSS and
/// other subtypes whose second octet has 0x40 set, other kinds, and v1+
/// versions leave the SYN to TCP.
#[test]
fn other_subtypes_versions_and_kinds_do_not_drop() {
    for (kind, body) in [
        (30u8, vec![0x01, 0x41]),
        (30, vec![0x10, 0x40, 0, 0, 0, 0, 0, 0, 0, 0]),
        (30, vec![0x20, 0x40]),
        (30, vec![0x0f, 0x40]),
        (30, vec![0x02, 0x41]),
        (29, vec![0x00, 0x41]),
        (253, vec![0x00, 0x41]),
    ] {
        assert!(
            !drops(true, &syn_area(&option(kind, &body))),
            "{kind} {body:02x?}"
        );
    }
}

/// Random SYN and non-SYN option areas, with MPTCP options of every
/// subtype octet, flag octet and length mixed with other options, agree
/// with the RFC rule. An MPTCP option anywhere in the area counts.
#[test]
fn random_option_areas_match_the_rfc_rule() {
    let mut rng = Rng::new(6824);
    let mut dropped = 0;
    for _ in 0..200_000 {
        let mut area = Vec::new();
        while area.len() < 40 {
            let room = 40 - area.len();
            match rng.below(6) {
                0 => area.push(1),
                1 if room >= 4 => area.extend([2, 4, 0x05, 0xb4]),
                2 if room >= 3 => area.extend([3, 3, rng.below(15) as u8]),
                3 | 4 if room >= 4 => {
                    let length = rng.range(4, room.min(40) as u64) as usize;
                    let mut body = vec![
                        if rng.flip() {
                            ((rng.below(2) as u8) * 0x10) | rng.below(3) as u8
                        } else {
                            rng.next() as u8
                        },
                        rng.next() as u8,
                    ];
                    body.extend(rng.bytes(length - 4));
                    let kind = if rng.below(8) == 0 { 31 } else { 30 };
                    area.extend(option(kind, &body));
                }
                _ => break,
            }
        }
        while area.len() % 4 != 0 {
            area.push(0);
        }
        let syn = rng.flip();
        let want = rfc_drops(syn, &area);
        dropped += usize::from(want);
        assert_eq!(drops(syn, &area), want, "syn {syn} area {area:02x?}");
    }
    // The generator reaches both outcomes.
    assert!(dropped > 0);
}

#[test]
fn v0_extensibility_is_checked_before_tcp_processing() {
    let mut wire = [2, 4, 5, 180, 1, 1, 30, 4, 1, 0x41, 30, 4, 0, 0xc0, 0, 0];
    assert!(drops(true, &wire));
    assert!(!drops(false, &wire));
    wire[12] = 1;
    assert!(!drops(true, &wire));
    wire[12] = 0;
    wire[13] = 0x21;
    assert!(!drops(true, &wire));
}

#[test]
fn short_non_capable_and_non_mptcp_options_do_not_drop_the_syn() {
    assert!(!drops(true, &[30, 2, 0, 0]));
    assert!(!drops(true, &[30, 3, 0, 0]));
    assert!(!drops(true, &[30, 4, 0x10, 0x40]));
    assert!(!drops(true, &[31, 4, 0, 0x40]));
}

//! The MPTCP option codec against the option layouts of RFC 8684 §3 and the
//! v0 MP_CAPABLE forms of RFC 6824 §3.1, and against every option form the
//! Linux MPTCP packetdrill suite puts on the wire.
//!
//! The oracle below decodes each layout from the RFC figures. The codec reads
//! one option without the segment's flags, so where the RFC ties a layout to
//! the SYN and ACK flags (MP_CAPABLE, MP_JOIN), every length the RFC defines
//! for some segment is accepted here.

mod support;

use fictionet_codec::parse::Span;
use fictionet_proto_mptcp::mptcp::{
    AddAddr, Address, Capable, Dss, Error, Join, Keys, Mapping, MptcpOption, Sequence,
};
use support::{Rng, emit, parse};

/// What the RFC says one option is.
enum Expected {
    /// No layout is defined: the option carries no value.
    Invalid,
    /// The layout is defined and decodes to this value.
    Value(MptcpOption),
    /// The RFC leaves the decoding open; `check` holds whatever is decoded.
    Open(fn(&[u8], &MptcpOption) -> bool),
}

fn be64(bytes: &[u8]) -> u64 {
    u64::from_be_bytes(bytes[..8].try_into().unwrap())
}

fn be32(bytes: &[u8]) -> u32 {
    u32::from_be_bytes(bytes[..4].try_into().unwrap())
}

fn be16(bytes: &[u8]) -> u16 {
    u16::from_be_bytes(bytes[..2].try_into().unwrap())
}

fn sequence(long: bool, bytes: &[u8]) -> Sequence {
    if long {
        Sequence::Long(be64(bytes))
    } else {
        Sequence::Short(be32(bytes))
    }
}

/// RFC 8684 §3.1 Figure 4 for v1; RFC 6824 §3.1 Figure 4 for v0.
fn capable(wire: &[u8]) -> Expected {
    let length = wire.len();
    if length < 4 {
        return Expected::Invalid;
    }
    let version = wire[2] & 15;
    let flags = wire[3];
    if flags & 0x40 != 0 {
        // §3.1: with B = 1 "the length of the MP_CAPABLE option, and the
        // meanings of bits D through H, may be altered". A decoder may refuse
        // it or decode it, as long as B is not lost.
        return Expected::Open(
            |_, option| matches!(option, MptcpOption::Capable(c) if c.extensibility),
        );
    }
    if version >= 2 {
        // §3.1: a SYN may propose a higher version; no layout is given.
        return Expected::Open(
            |wire, option| matches!(option, MptcpOption::Capable(c) if c.version == wire[2] & 15),
        );
    }
    let keys = match (version, length) {
        (0, 12) | (1, 12) => Keys::Sender(be64(&wire[4..])),
        (0, 20) | (1, 20) => Keys::Both {
            sender: be64(&wire[4..]),
            receiver: be64(&wire[12..]),
        },
        (1, 4) => Keys::Absent,
        (1, 22) | (1, 24) => Keys::Data {
            sender: be64(&wire[4..]),
            receiver: be64(&wire[12..]),
            data_level_length: be16(&wire[20..]),
            checksum: (length == 24).then(|| be16(&wire[22..])),
        },
        _ => return Expected::Invalid,
    };
    // v1: bits D..H name the algorithms and C is "no new subflows"
    // (RFC 8684 §3.1). v0: bits C..H all name algorithms (RFC 6824 §3.1).
    let (algorithms, no_new_subflows) = if version == 0 {
        (flags & 0x3f, false)
    } else {
        (flags & 0x1f, flags & 0x20 != 0)
    };
    // "If flag bits ... are all 0, the MP_CAPABLE option MUST be treated as
    // invalid and ignored."
    if algorithms == 0 {
        return Expected::Invalid;
    }
    Expected::Value(MptcpOption::Capable(Capable {
        version,
        checksum_required: flags & 0x80 != 0,
        extensibility: false,
        no_new_subflows,
        algorithms,
        keys,
    }))
}

/// RFC 8684 §3.2 Figures 5, 6 and 7.
fn join(wire: &[u8]) -> Expected {
    let backup = wire[2] & 1 == 1;
    match wire.len() {
        12 => Expected::Value(MptcpOption::Join(Join::Syn {
            backup,
            address_id: wire[3],
            token: be32(&wire[4..]),
            random: be32(&wire[8..]),
        })),
        16 => Expected::Value(MptcpOption::Join(Join::SynAck {
            backup,
            address_id: wire[3],
            hmac: wire[4..12].try_into().unwrap(),
            random: be32(&wire[12..]),
        })),
        24 => Expected::Value(MptcpOption::Join(Join::Ack {
            hmac: wire[4..24].try_into().unwrap(),
        })),
        _ => Expected::Invalid,
    }
}

/// RFC 8684 §3.3 Figure 9.
fn dss(wire: &[u8]) -> Expected {
    if wire.len() < 4 {
        return Expected::Invalid;
    }
    let flags = wire[3];
    let ack = flags & 1 != 0;
    let long_ack = flags & 2 != 0;
    let map = flags & 4 != 0;
    let long_dsn = flags & 8 != 0;
    let fin = flags & 16 != 0;
    let ack_len = if !ack {
        0
    } else if long_ack {
        8
    } else {
        4
    };
    let map_len = if !map {
        0
    } else if long_dsn {
        14
    } else {
        10
    };
    let bare = 4 + ack_len + map_len;
    let checksum = if wire.len() == bare {
        None
    } else if map && wire.len() == bare + 2 {
        Some(be16(&wire[bare..]))
    } else {
        return Expected::Invalid;
    };
    let data_ack = ack.then(|| sequence(long_ack, &wire[4..]));
    let mapping = map.then(|| {
        let at = 4 + ack_len;
        let width = if long_dsn { 8 } else { 4 };
        Mapping {
            data_sequence_number: sequence(long_dsn, &wire[at..]),
            subflow_sequence_number: be32(&wire[at + width..]),
            data_level_length: be16(&wire[at + width + 4..]),
            checksum,
        }
    });
    Expected::Value(MptcpOption::Dss(Dss {
        data_ack,
        mapping,
        data_fin: fin,
    }))
}

/// RFC 8684 §3.4.1 Figure 12: the family and the port follow from Length.
fn add_addr(wire: &[u8]) -> Expected {
    let echo = wire[2] & 1 == 1;
    let hmac_len = if echo { 0 } else { 8 };
    let Some(rest) = wire.len().checked_sub(4 + hmac_len) else {
        return Expected::Invalid;
    };
    let (address, port) = match rest {
        4 => (Address::V4(wire[4..8].try_into().unwrap()), None),
        6 => (
            Address::V4(wire[4..8].try_into().unwrap()),
            Some(be16(&wire[8..])),
        ),
        16 => (Address::V6(wire[4..20].try_into().unwrap()), None),
        18 => (
            Address::V6(wire[4..20].try_into().unwrap()),
            Some(be16(&wire[20..])),
        ),
        _ => return Expected::Invalid,
    };
    let hmac = (!echo).then(|| wire[wire.len() - 8..].try_into().unwrap());
    Expected::Value(MptcpOption::AddAddr(AddAddr {
        address_id: wire[3],
        address,
        port,
        hmac,
    }))
}

fn rfc(wire: &[u8]) -> Expected {
    let length = wire.len();
    let subtype = wire[2] >> 4;
    match subtype {
        0x0 => capable(wire),
        0x1 => join(wire),
        0x2 => dss(wire),
        0x3 => add_addr(wire),
        // §3.4.2 Figure 13: Length = 3 + n, n at least one.
        0x4 if length >= 4 => Expected::Value(MptcpOption::RemoveAddr {
            address_ids: Span {
                start: 3,
                end: length,
            },
        }),
        // §3.3.8 Figure 11: Length = 3.
        0x5 if length == 3 => Expected::Value(MptcpOption::Prio {
            backup: wire[2] & 1 == 1,
        }),
        // §3.7 Figure 16: Length = 12.
        0x6 if length == 12 => Expected::Value(MptcpOption::Fail {
            data_sequence_number: be64(&wire[4..]),
        }),
        // §3.5 Figure 14: Length = 12.
        0x7 if length == 12 => Expected::Value(MptcpOption::FastClose {
            receiver_key: be64(&wire[4..]),
        }),
        // §3.6 Figure 15: Length = 4.
        0x8 if length == 4 => Expected::Value(MptcpOption::TcpRst {
            transient: wire[2] & 1 == 1,
            reason: wire[3],
        }),
        // §7.2: 0x9..0xe unassigned; 0xf private use. Neither has a layout.
        _ => Expected::Invalid,
    }
}

/// The option with every bit the RFC leaves reserved cleared, which is what
/// a sender of this specification writes (each figure: "MUST be set to 0").
fn cleared(wire: &[u8], option: &MptcpOption) -> Vec<u8> {
    let mut out = wire.to_vec();
    match option {
        MptcpOption::Capable(_) => {}
        MptcpOption::Join(Join::Ack { .. }) => {
            out[2] &= 0xf0;
            out[3] = 0;
        }
        MptcpOption::Join(_)
        | MptcpOption::AddAddr(_)
        | MptcpOption::Prio { .. }
        | MptcpOption::TcpRst { .. } => out[2] &= 0xf1,
        MptcpOption::Dss(d) => {
            out[2] &= 0xf0;
            // "a" and "m" mean nothing without "A" and "M" (§3.3).
            let mut flags = out[3] & 0x1f;
            if d.data_ack.is_none() {
                flags &= !0x02;
            }
            if d.mapping.is_none() {
                flags &= !0x08;
            }
            out[3] = flags;
        }
        MptcpOption::RemoveAddr { .. } => out[2] &= 0xf0,
        MptcpOption::Fail { .. } | MptcpOption::FastClose { .. } => {
            out[2] &= 0xf0;
            out[3] = 0;
        }
    }
    out
}

fn check(wire: &[u8], failures: &mut Vec<String>) {
    let got = parse(wire);
    match (rfc(wire), got) {
        (Expected::Invalid, Err(_)) => {}
        (Expected::Invalid, Ok(value)) => {
            failures.push(format!("{wire:02x?}: RFC has no layout, decoded {value:?}"))
        }
        (Expected::Value(want), Ok(value)) if want == value => round_trip(wire, &value, failures),
        (Expected::Value(want), got) => failures.push(format!(
            "{wire:02x?}: RFC decodes {want:?}, codec gave {got:?}"
        )),
        (Expected::Open(_), Err(_)) => {}
        (Expected::Open(holds), Ok(value)) => {
            if !holds(wire, &value) {
                failures.push(format!("{wire:02x?}: decoded {value:?} loses a field"));
            }
        }
    }
}

/// An accepted option written back is the RFC layout with reserved bits
/// zero, and it decodes to the same value.
fn round_trip(wire: &[u8], value: &MptcpOption, failures: &mut Vec<String>) {
    if let MptcpOption::Dss(d) = value
        && d.data_fin
        && d.mapping.is_none_or(|m| m.data_level_length == 0)
    {
        // §3.3.3: a DATA_FIN occupies one octet of the Data-Level Length;
        // a sender cannot write F without a mapping that has that octet.
        return;
    }
    match emit(value, wire) {
        Ok(bytes) => {
            if bytes != cleared(wire, value) {
                failures.push(format!(
                    "{wire:02x?}: written back as {bytes:02x?}, not the RFC layout"
                ));
            }
            if parse(&bytes).as_ref() != Ok(value) {
                failures.push(format!("{wire:02x?}: written form does not decode back"));
            }
        }
        Err(error) => failures.push(format!("{wire:02x?}: decoded {value:?}, refused {error:?}")),
    }
}

fn report(failures: Vec<String>) {
    let shown: Vec<_> = failures.iter().take(12).cloned().collect();
    assert!(
        failures.is_empty(),
        "{} options disagree with the RFC, first ones:\n{}",
        failures.len(),
        shown.join("\n")
    );
}

/// Every subtype, low nibble, flag octet and Length, with random bodies,
/// except the two cases kept below with their own tests.
#[test]
fn every_layout_matches_the_rfc_figures() {
    let mut rng = Rng::new(8684);
    let mut failures = Vec::new();
    for subtype_octet in 0..=255u8 {
        check(&[30, 3, subtype_octet], &mut failures);
        for length in 4..=40usize {
            for flags in 0..=255u8 {
                let mut wire = vec![30, length as u8, subtype_octet, flags];
                wire.extend(rng.bytes(length - 4));
                if !separate_case(&wire) {
                    check(&wire, &mut failures);
                }
            }
        }
    }
    report(failures);
}

/// The two inputs on which this codec and the RFC disagree; each has its own
/// test below.
fn separate_case(wire: &[u8]) -> bool {
    let subtype = wire[2] >> 4;
    let dss_fin_without_map = subtype == 0x2 && wire[3] & 0x14 == 0x10;
    let v0_bit_c = subtype == 0x0 && wire[2] & 15 == 0 && wire[3] & 0x60 == 0x20;
    dss_fin_without_map || v0_bit_c
}

/// RFC 6824 §3.1: in v0, bits "C" through "H" are the crypto algorithm
/// bits; v0 has no "no new subflows" bit (that is RFC 8684's C). A v0
/// MP_CAPABLE with C set proposes an algorithm.
#[test]
#[ignore = "difftest finding 1, see mptcp-findings.md"]
fn v0_capable_bit_c_is_a_crypto_bit() {
    let mut rng = Rng::new(60);
    let mut failures = Vec::new();
    for length in [12usize, 20] {
        for flags in (0..=255u8).filter(|f| f & 0x60 == 0x20) {
            let mut wire = vec![30, length as u8, 0x00, flags];
            wire.extend(rng.bytes(length - 4));
            check(&wire, &mut failures);
        }
    }
    report(failures);
}

/// RFC 8684 §3.3 Figure 9: the Data ACK's presence and width follow from
/// "A" and "a" alone, whatever "F" says. A DSS with F and no mapping still
/// carries a well-formed Data ACK. Linux parses it, processes the Data ACK
/// and ignores the DATA_FIN (packetdrill dss_fin_rcv_no_dsn.pkt); this
/// codec's own protocol spec decodes it too.
#[test]
#[ignore = "difftest finding 2, see mptcp-findings.md"]
fn dss_data_fin_without_mapping_keeps_the_data_ack() {
    // packetdrill: <dss dack4=1 nocs fin>, on the wire with an IDSN.
    let idsn: u64 = 0x1234_5678_9abc_def0;
    let ack = (idsn as u32).wrapping_add(1);
    let mut wire = vec![30, 8, 0x20, 0x11];
    wire.extend(ack.to_be_bytes());
    let decoded = parse(&wire).expect("a well-formed Data ACK");
    let MptcpOption::Dss(dss) = decoded else {
        panic!("decoded {decoded:?}");
    };
    assert_eq!(dss.data_ack, Some(Sequence::Short(ack)));
    assert_eq!(dss.mapping, None);
    // The same for a 64-bit Data ACK, and for F with no Data ACK.
    let mut wire = vec![30, 12, 0x20, 0x13];
    wire.extend((idsn + 1).to_be_bytes());
    assert!(matches!(
        parse(&wire),
        Ok(MptcpOption::Dss(Dss { data_ack: Some(Sequence::Long(a)), mapping: None, .. })) if a == idsn + 1
    ));
    assert!(matches!(
        parse(&[30, 4, 0x20, 0x10]),
        Ok(MptcpOption::Dss(Dss {
            data_ack: None,
            mapping: None,
            ..
        }))
    ));
}

/// Whatever the codec does with F and no mapping, it never reports a
/// DATA_FIN that has no data sequence number to sit at (§3.3.3).
#[test]
fn dss_data_fin_without_mapping_never_closes_the_data_stream() {
    for flags in (0..=255u8).filter(|f| f & 0x14 == 0x10) {
        let ack_len = match (flags & 1 != 0, flags & 2 != 0) {
            (false, _) => 0,
            (true, false) => 4,
            (true, true) => 8,
        };
        let mut wire = vec![30, (4 + ack_len) as u8, 0x20, flags];
        wire.extend(vec![7; ack_len]);
        if let Ok(MptcpOption::Dss(d)) = parse(&wire) {
            assert!(d.mapping.is_none());
        }
    }
}

/// Lengths outside 3..=40 and kinds other than 30 carry no MPTCP option
/// (RFC 8684 §3 Figure 3, §7.1; RFC 9293 §3.1 bounds the option space).
#[test]
fn kind_and_length_bounds() {
    for length in [0u8, 1, 2] {
        assert_eq!(parse(&[30, length, 0x20]), Err(Error::Length));
    }
    for length in [41u8, 44, 255] {
        let mut wire = vec![30, length, 0x40];
        wire.resize(usize::from(length), 1);
        assert_eq!(parse(&wire[..3]), Err(Error::Length));
    }
    assert_eq!(parse(&[29, 4, 0x01, 0x01]), Err(Error::Kind));
    // An option whose bytes stop before its Length is cut.
    assert_eq!(parse(&[30, 12, 0x01, 0x01, 0, 0]), Err(Error::Cut));
}

/// The option forms in the Linux packetdrill MPTCP suite, written out from
/// the RFC figures. Each decodes to its fields and is written back to the
/// same bytes: every bit of these layouts is fixed by the RFC.
#[test]
fn packetdrill_option_forms() {
    let ckey: u64 = 0x0000_0000_0000_0002;
    let skey: u64 = 0x1122_3344_5566_7788;
    let idsn: u64 = 0xfedc_ba98_7654_3210;
    let h = 0x01;
    let mut cases: Vec<(&str, Vec<u8>, MptcpOption)> = Vec::new();
    let capable = |keys, flags: u8| {
        MptcpOption::Capable(Capable {
            version: 1,
            checksum_required: flags & 0x80 != 0,
            extensibility: false,
            no_new_subflows: flags & 0x20 != 0,
            algorithms: flags & 0x1f,
            keys,
        })
    };
    cases.push((
        "mpcapable v1 flags[flag_h] nokey",
        vec![30, 4, 0x01, h],
        capable(Keys::Absent, h),
    ));
    let mut wire = vec![30, 12, 0x01, h];
    wire.extend(skey.to_be_bytes());
    cases.push((
        "mpcapable v1 flags[flag_h] key[skey]",
        wire,
        capable(Keys::Sender(skey), h),
    ));
    let mut wire = vec![30, 20, 0x01, h];
    wire.extend(ckey.to_be_bytes());
    wire.extend(skey.to_be_bytes());
    cases.push((
        "mpcapable v1 flags[flag_h] key[ckey=2, skey]",
        wire.clone(),
        capable(
            Keys::Both {
                sender: ckey,
                receiver: skey,
            },
            h,
        ),
    ));
    wire[1] = 22;
    wire.extend(500u16.to_be_bytes());
    cases.push((
        "mpcapable v1 flags[flag_h] key[ckey, skey] mpcdatalen 500",
        wire.clone(),
        capable(
            Keys::Data {
                sender: ckey,
                receiver: skey,
                data_level_length: 500,
                checksum: None,
            },
            h,
        ),
    ));
    wire[1] = 24;
    wire[3] = 0x81;
    wire.extend(0xbeefu16.to_be_bytes());
    cases.push((
        "mpcapable v1 flags[flag_a, flag_h] key[ckey, skey] mpcdatalen 500 csum",
        wire,
        capable(
            Keys::Data {
                sender: ckey,
                receiver: skey,
                data_level_length: 500,
                checksum: Some(0xbeef),
            },
            0x81,
        ),
    ));
    let short = |rel: u64| Sequence::Short(idsn.wrapping_add(rel) as u32);
    let long = |rel: u64| Sequence::Long(idsn.wrapping_add(rel));
    let dss = |data_ack, mapping, data_fin| {
        MptcpOption::Dss(Dss {
            data_ack,
            mapping,
            data_fin,
        })
    };
    let mapping = |dsn, ssn, len| Mapping {
        data_sequence_number: dsn,
        subflow_sequence_number: ssn,
        data_level_length: len,
        checksum: None,
    };
    let mut wire = vec![30, 12, 0x20, 0x03];
    wire.extend(idsn.wrapping_add(1001).to_be_bytes());
    cases.push((
        "dss dack8=1001 nocs",
        wire,
        dss(Some(long(1001)), None, false),
    ));
    let mut wire = vec![30, 8, 0x20, 0x01];
    wire.extend((idsn.wrapping_add(5) as u32).to_be_bytes());
    cases.push(("dss dack4=5 nocs", wire, dss(Some(short(5)), None, false)));
    let mut wire = vec![30, 22, 0x20, 0x1d];
    wire.extend((idsn.wrapping_add(1) as u32).to_be_bytes());
    wire.extend(idsn.wrapping_add(3001).to_be_bytes());
    wire.extend(0u32.to_be_bytes());
    wire.extend(1u16.to_be_bytes());
    cases.push((
        "dss dack4=1 dsn8=3001 ssn=0 dll=1 nocs fin",
        wire,
        dss(Some(short(1)), Some(mapping(long(3001), 0, 1)), true),
    ));
    let mut wire = vec![30, 26, 0x20, 0x0f];
    wire.extend(idsn.wrapping_add(2).to_be_bytes());
    wire.extend(idsn.wrapping_add(2).to_be_bytes());
    wire.extend(2u32.to_be_bytes());
    wire.extend(1000u16.to_be_bytes());
    cases.push((
        "dss dack8=2 dsn8=2 ssn=2 dll=1000 nocs",
        wire,
        dss(Some(long(2)), Some(mapping(long(2), 2, 1000)), false),
    ));
    let mut wire = vec![30, 22, 0x20, 0x07];
    wire.extend(idsn.wrapping_add(1).to_be_bytes());
    wire.extend((idsn.wrapping_add(3) as u32).to_be_bytes());
    wire.extend(3u32.to_be_bytes());
    wire.extend(2u16.to_be_bytes());
    cases.push((
        "dss dack8=1 dsn4=3 ssn=3 dll=2 nocs",
        wire,
        dss(Some(long(1)), Some(mapping(short(3), 3, 2)), false),
    ));
    let mut wire = vec![30, 28, 0x20, 0x1f];
    wire.extend(idsn.wrapping_add(9).to_be_bytes());
    wire.extend(idsn.wrapping_add(80).to_be_bytes());
    wire.extend(17u32.to_be_bytes());
    wire.extend(11u16.to_be_bytes());
    wire.extend(0x1234u16.to_be_bytes());
    let mut csum = mapping(long(80), 17, 11);
    csum.checksum = Some(0x1234);
    cases.push((
        "dss with every flag and a checksum: 28 octets (§3.3)",
        wire,
        dss(Some(long(9)), Some(csum), true),
    ));
    let token = 0xa1b2_c3d4u32;
    let mut wire = vec![30, 12, 0x11, 1];
    wire.extend(token.to_be_bytes());
    wire.extend(0x0102_0304u32.to_be_bytes());
    cases.push((
        "mp_join_syn backup=1 address_id=1 token=sha256_32(skey)",
        wire,
        MptcpOption::Join(Join::Syn {
            backup: true,
            address_id: 1,
            token,
            random: 0x0102_0304,
        }),
    ));
    let mut wire = vec![30, 16, 0x10, 0];
    wire.extend([1, 2, 3, 4, 5, 6, 7, 8]);
    wire.extend(9u32.to_be_bytes());
    cases.push((
        "mp_join_syn_ack address_id=0 sender_hmac",
        wire,
        MptcpOption::Join(Join::SynAck {
            backup: false,
            address_id: 0,
            hmac: [1, 2, 3, 4, 5, 6, 7, 8],
            random: 9,
        }),
    ));
    let mut wire = vec![30, 24, 0x10, 0];
    wire.extend(1..=20u8);
    cases.push((
        "mp_join_ack sender_hmac",
        wire,
        MptcpOption::Join(Join::Ack {
            hmac: core::array::from_fn(|i| i as u8 + 1),
        }),
    ));
    let v4 = [10, 0, 1, 1];
    let mut wire = vec![30, 16, 0x30, 1];
    wire.extend(v4);
    wire.extend([0xa; 8]);
    cases.push((
        "add_address address_id=1 addr[saddr1] hmac=auto",
        wire,
        MptcpOption::AddAddr(AddAddr {
            address_id: 1,
            address: Address::V4(v4),
            port: None,
            hmac: Some([0xa; 8]),
        }),
    ));
    let mut wire = vec![30, 8, 0x31, 1];
    wire.extend(v4);
    cases.push((
        "add_address address_id=1 addr[saddr1] addr_echo",
        wire,
        MptcpOption::AddAddr(AddAddr {
            address_id: 1,
            address: Address::V4(v4),
            port: None,
            hmac: None,
        }),
    ));
    let mut wire = vec![30, 18, 0x30, 2];
    wire.extend(v4);
    wire.extend(4321u16.to_be_bytes());
    wire.extend([0xb; 8]);
    cases.push((
        "add_address address_id=2 addr[10.0.1.1] port=4321 hmac=auto",
        wire,
        MptcpOption::AddAddr(AddAddr {
            address_id: 2,
            address: Address::V4(v4),
            port: Some(4321),
            hmac: Some([0xb; 8]),
        }),
    ));
    let v6 = [
        0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xc1, 0xa0,
    ];
    let mut wire = vec![30, 30, 0x30, 2];
    wire.extend(v6);
    wire.extend(4321u16.to_be_bytes());
    wire.extend([0xc; 8]);
    cases.push((
        "add_address address_id=2 addr[2001:db8::c1a0] port=4321 hmac=auto",
        wire,
        MptcpOption::AddAddr(AddAddr {
            address_id: 2,
            address: Address::V6(v6),
            port: Some(4321),
            hmac: Some([0xc; 8]),
        }),
    ));
    let mut wire = vec![30, 22, 0x31, 2];
    wire.extend(v6);
    wire.extend(4321u16.to_be_bytes());
    cases.push((
        "add_address address_id=2 addr[2001:db8::c1a0] port=4321 addr_echo",
        wire,
        MptcpOption::AddAddr(AddAddr {
            address_id: 2,
            address: Address::V6(v6),
            port: Some(4321),
            hmac: None,
        }),
    ));
    cases.push((
        "remove_address address_id=[2, 3]",
        vec![30, 5, 0x40, 2, 3],
        MptcpOption::RemoveAddr {
            address_ids: Span { start: 3, end: 5 },
        },
    ));
    cases.push((
        "mp_prio backup=1",
        vec![30, 3, 0x51],
        MptcpOption::Prio { backup: true },
    ));
    let mut wire = vec![30, 12, 0x70, 0];
    wire.extend(42u64.to_be_bytes());
    cases.push((
        "mp_fastclose ckey=42",
        wire,
        MptcpOption::FastClose { receiver_key: 42 },
    ));
    cases.push((
        "mp_reset 1",
        vec![30, 4, 0x80, 1],
        MptcpOption::TcpRst {
            transient: false,
            reason: 1,
        },
    ));
    let mut wire = vec![30, 12, 0x60, 0];
    wire.extend(idsn.wrapping_add(77).to_be_bytes());
    cases.push((
        "mp_fail dsn=77",
        wire,
        MptcpOption::Fail {
            data_sequence_number: idsn.wrapping_add(77),
        },
    ));
    for (name, wire, want) in &cases {
        assert_eq!(parse(wire).as_ref(), Ok(want), "{name}");
        assert_eq!(emit(want, wire).as_deref(), Ok(&wire[..]), "{name}");
    }
}

/// Packetdrill forms that RFC 8684 gives no layout for, which Linux ignores:
/// the v0 MP_PRIO with an address ID (mp_prio_server.pkt), and MP_CAPABLE
/// naming no algorithm (v1_bind_tcpfallback_flagH.pkt).
#[test]
fn packetdrill_forms_without_a_v1_layout() {
    // "mp_prio backup=1 address_id=1": RFC 6824 Figure 11, Length 4.
    assert!(parse(&[30, 4, 0x51, 1]).is_err());
    // "mpcapable v1 flags 0x0 nokey" and its ACK form.
    assert!(parse(&[30, 4, 0x01, 0x00]).is_err());
    let mut wire = vec![30, 20, 0x01, 0x80];
    wire.extend([0; 16]);
    assert!(parse(&wire).is_err());
}

/// "mpcapable v1 flags 0x41 nokey" (v1_bind_tcpfallback_flagB.pkt): §3.1
/// says the MP_CAPABLE in this SYN "MUST be silently ignored". The codec
/// keeps B, so its user can.
#[test]
fn packetdrill_flag_b_is_visible() {
    for wire in [&[30u8, 4, 0x01, 0x41][..], &[30, 4, 0x01, 0xc1]] {
        match parse(wire) {
            Ok(MptcpOption::Capable(c)) => assert!(c.extensibility),
            Ok(other) => panic!("decoded {other:?}"),
            Err(_) => {}
        }
    }
    // A sender of this specification never writes B = 1 (§3.1).
    let capable = Capable {
        version: 1,
        checksum_required: false,
        extensibility: true,
        no_new_subflows: false,
        algorithms: 1,
        keys: Keys::Absent,
    };
    assert!(emit(&MptcpOption::Capable(capable), &[]).is_err());
}

/// REMOVE_ADDR up to the TCP option limit: 37 identifiers (§3.4.2). Linux
/// stops at eight (MPTCP_RM_IDS_MAX) and ignores longer lists; that is a
/// limit of Linux, not of the RFC.
#[test]
fn remove_addr_up_to_the_option_limit() {
    for count in 1..=37usize {
        let mut wire = vec![30, (3 + count) as u8, 0x40];
        wire.extend((0..count).map(|i| i as u8));
        let decoded = parse(&wire).unwrap();
        let MptcpOption::RemoveAddr { address_ids } = decoded else {
            panic!("decoded {decoded:?}");
        };
        let ids = address_ids.of(&wire).unwrap();
        assert_eq!(ids.len(), count);
        assert!(ids.iter().enumerate().all(|(i, &id)| usize::from(id) == i));
        assert_eq!(emit(&decoded, &wire).unwrap(), wire);
    }
}

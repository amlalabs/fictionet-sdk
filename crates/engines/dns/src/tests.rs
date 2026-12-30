//! Properties of names and zones as octets.

use crate::*;

fn name(labels: &[&[u8]]) -> Name {
    let mut wire = std::vec::Vec::new();
    for label in labels {
        wire.push(label.len() as u8);
        wire.extend_from_slice(label);
    }
    wire.push(0);
    Name::from_wire(&wire).expect("name fits")
}

/// Two names placed at the given offsets of one buffer, with filler
/// octets around them, so the reads start away from 0.
fn placed(first: &Name, second: &Name) -> (std::vec::Vec<u8>, usize, usize) {
    let mut octets = std::vec![0xee, 0x41];
    let a = octets.len();
    octets.extend_from_slice(first.wire());
    octets.push(0x5a);
    let b = octets.len();
    octets.extend_from_slice(second.wire());
    octets.push(0x07);
    (octets, a, b)
}

#[test]
fn flat_names_compare_without_case_label_by_label() {
    let www = name(&[b"www", b"Example", b"COM"]);
    let cases = [
        (name(&[b"WWW", b"example", b"com"]), true),
        (name(&[b"www", b"example", b"con"]), false),
        (name(&[b"www", b"example"]), false),
        (name(&[b"www", b"example", b"com", b"x"]), false),
        (name(&[b"wwwexample", b"com"]), false),
        (name(&[b"www@", b"example", b"com"]), false),
        (Name::ROOT, false),
    ];
    for (other, same) in cases {
        let (octets, a, b) = placed(&www, &other);
        assert_eq!(zones::same_name(&octets, a, &octets, b), same);
        assert_eq!(zones::same_name(&octets, b, &octets, a), same);
        assert_eq!(zones::same_name(www.wire(), 0, other.wire(), 0), same);
    }
    // '@' (0x40) and '`' (0x60) are not letters: they fold to themselves.
    let at = name(&[b"a@"]);
    let tick = name(&[b"a`"]);
    assert!(!zones::same_name(at.wire(), 0, tick.wire(), 0));
    assert!(zones::same_name(Name::ROOT.wire(), 0, Name::ROOT.wire(), 0));
}

#[test]
fn a_flat_name_cut_short_matches_nothing() {
    // The right side ends where its root would be.
    assert!(!zones::same_name(&[0], 0, &[], 0));
    assert!(!zones::same_name(&[1, b'a', 0], 0, &[1, b'A'], 0));
    // The right side's label body is cut short; past the end is not 0.
    assert!(!zones::same_name(&[1, 0, 0], 0, &[1], 0));
    assert!(!zones::same_name(&[2, b'a', 0, 0], 0, &[2, b'a'], 0));
    // The left side's label body is cut short.
    assert!(!zones::same_name(&[2, b'a'], 0, &[2, b'a', 0, 0], 0));
    // Mixed case on whole names still matches.
    assert!(zones::same_name(&[1, b'a', 0], 0, &[1, b'A', 0], 0));
}

#[test]
fn a_flat_name_is_valid_with_short_labels_and_255_octets_at_most() {
    let mut long = std::vec![0xee];
    long.push(64);
    long.extend_from_slice(&[b'a'; 64]);
    long.push(0);
    assert!(!zones::valid_name(&long, 1));
    assert_eq!(zones::name_end(&long, 1), long.len());
    let mut edge = std::vec![0xee];
    edge.push(63);
    edge.extend_from_slice(&[b'a'; 63]);
    edge.push(0);
    assert!(zones::valid_name(&edge, 1));
    assert_eq!(zones::name_end(&edge, 1), edge.len());
    // Four labels of 63 octets and one of 1: 4 * 64 + 2 + 1 = 259 octets.
    // Three of 63 and one of 61: 3 * 64 + 62 + 1 = 255, the most allowed.
    for (last, valid) in [(61usize, true), (62, false)] {
        let mut name = std::vec![];
        for _ in 0..3 {
            name.push(63);
            name.extend_from_slice(&[b'b'; 63]);
        }
        name.push(last as u8);
        name.extend(core::iter::repeat_n(b'c', last));
        name.push(0);
        assert_eq!(zones::valid_name(&name, 0), valid);
        assert_eq!(zones::name_end(&name, 0), name.len());
    }
    assert!(zones::valid_name(Name::ROOT.wire(), 0));
    // A name the octets cut off before its root is not valid.
    assert!(!zones::valid_name(&[3, b'w', b'w', b'w'], 0));
}

/// One record in the zone set's layout: owner, TYPE, CLASS, TTL, a
/// 4-octet RDATA length, RDATA.
fn zone_record(owner: &Name, kind: u16, class: u16, ttl: u32, rdata: &[u8]) -> std::vec::Vec<u8> {
    let mut out = owner.wire().to_vec();
    out.extend_from_slice(&kind.to_be_bytes());
    out.extend_from_slice(&class.to_be_bytes());
    out.extend_from_slice(&ttl.to_be_bytes());
    out.extend_from_slice(&(rdata.len() as u32).to_be_bytes());
    out.extend_from_slice(rdata);
    out
}

#[test]
fn a_zone_record_has_a_valid_owner_the_zone_class_a_ttl_and_a_data_type() {
    let origin = name(&[b"example", b"com"]);
    let www = name(&[b"WWW", b"example", b"com"]);
    let check = |owner: &Name, kind: u16, class: u16, ttl: u32| {
        let mut octets = origin.wire().to_vec();
        let at = octets.len();
        octets.extend(zone_record(owner, kind, class, ttl, &[192, 0, 2, 1]));
        zones::record_fields_ok(&octets, at, 0, 1)
    };
    assert!(check(&www, 1, 1, 3600));
    assert!(check(&origin, 2, 1, 0x7fff_ffff));
    assert!(!check(&name(&[b"www", b"example", b"org"]), 1, 1, 3600));
    assert!(!check(&www, 1, 3, 3600));
    assert!(!check(&www, 1, 1, 0x8000_0000));
    assert!(!check(&www, 41, 1, 3600));
    for meta in 251..=255 {
        assert!(!check(&www, meta, 1, 3600));
    }
    assert!(check(&www, 250, 1, 3600));
    assert!(check(&www, 256, 1, 3600));
    // An owner with a 64-octet label is not valid.
    let mut octets = origin.wire().to_vec();
    let at = octets.len();
    octets.push(64);
    octets.extend_from_slice(&[b'a'; 64]);
    octets.extend_from_slice(origin.wire());
    octets.extend_from_slice(&[0, 1, 0, 1, 0, 0, 0, 60, 0, 0, 0, 0]);
    assert!(!zones::record_fields_ok(&octets, at, 0, 1));
}

/// One zone in the zone set's layout: origin, CLASS, primary, record
/// count, records.
fn zone_octets(
    origin: &Name,
    class: u16,
    primary: &Name,
    records: &[std::vec::Vec<u8>],
) -> std::vec::Vec<u8> {
    let mut out = origin.wire().to_vec();
    out.extend_from_slice(&class.to_be_bytes());
    out.extend_from_slice(primary.wire());
    out.extend_from_slice(&(records.len() as u32).to_be_bytes());
    for record in records {
        out.extend_from_slice(record);
    }
    out
}

#[test]
fn a_zone_header_and_every_record_pass_the_field_checks() {
    let origin = name(&[b"example", b"com"]);
    let primary = name(&[b"ns1", b"example", b"com"]);
    let ns = zone_record(&origin, 2, 1, 3600, primary.wire());
    let www = zone_record(
        &name(&[b"www", b"example", b"com"]),
        1,
        1,
        60,
        &[192, 0, 2, 1],
    );
    let wrong = zone_record(
        &name(&[b"www", b"example", b"org"]),
        1,
        1,
        60,
        &[192, 0, 2, 1],
    );
    let zone = zone_octets(&origin, 1, &primary, &[ns.clone(), www.clone()]);
    assert!(zones::zone_fields_ok(&zone, 0));
    let mut placed = std::vec![0x11, 0x22, 0x33];
    placed.extend_from_slice(&zone);
    assert!(zones::zone_fields_ok(&placed, 3));
    let first = origin.wire().len() + 2 + primary.wire().len() + 4;
    assert_eq!(zones::record_end(&zone, first), first + ns.len());
    assert_eq!(zones::record_end(&zone, first + ns.len()), zone.len());
    // The last record is the one that fails.
    let bad = zone_octets(&origin, 1, &primary, &[ns.clone(), www.clone(), wrong]);
    assert!(!zones::zone_fields_ok(&bad, 0));
    // The count says how many records are read: one fewer skips it.
    let mut short = bad.clone();
    let count_at = first - 4;
    short[count_at + 3] = 2;
    assert!(zones::zone_fields_ok(&short, 0));
    assert!(!zones::zone_fields_ok(
        &zone_octets(&origin, 255, &primary, &[]),
        0
    ));
    assert!(!zones::zone_fields_ok(
        &zone_octets(&origin, 1, &name(&[b"EXAMPLE", b"com"]), &[]),
        0
    ));
    assert!(zones::zone_fields_ok(
        &zone_octets(&origin, 1, &primary, &[]),
        0
    ));
    let mut long_primary = origin.wire().to_vec();
    long_primary.extend_from_slice(&[0, 1]);
    long_primary.push(64);
    long_primary.extend_from_slice(&[b'n'; 64]);
    long_primary.push(0);
    long_primary.extend_from_slice(&[0, 0, 0, 0]);
    assert!(!zones::zone_fields_ok(&long_primary, 0));
}

#[test]
fn a_zone_has_an_apex_ns_only_if_a_record_of_type_ns_is_owned_by_the_origin() {
    let origin = name(&[b"Example", b"com"]);
    let primary = name(&[b"ns1", b"example", b"com"]);
    let first = origin.wire().len() + 2 + primary.wire().len() + 4;
    let apex_ns = zone_record(&name(&[b"example", b"COM"]), 2, 1, 3600, primary.wire());
    let below_ns = zone_record(
        &name(&[b"sub", b"example", b"com"]),
        2,
        1,
        3600,
        primary.wire(),
    );
    let apex_a = zone_record(&origin, 1, 1, 3600, &[192, 0, 2, 1]);
    let check = |records: &[std::vec::Vec<u8>]| {
        let zone = zone_octets(&origin, 1, &primary, records);
        zones::has_apex_ns(&zone, first, records.len() as u32, 0)
    };
    assert!(check(core::slice::from_ref(&apex_ns)));
    assert!(check(&[apex_a.clone(), below_ns.clone(), apex_ns.clone()]));
    assert!(!check(&[apex_a.clone(), below_ns.clone()]));
    assert!(!check(&[]));
    // A count that stops before the apex NS does not see it.
    let zone = zone_octets(&origin, 1, &primary, &[apex_a, apex_ns]);
    assert!(!zones::has_apex_ns(&zone, first, 1, 0));
}

#[test]
fn a_flat_name_is_below_its_ancestors_only() {
    let www = name(&[b"www", b"Example", b"com"]);
    let cases = [
        (Name::ROOT, true),
        (name(&[b"COM"]), true),
        (name(&[b"example", b"com"]), true),
        (name(&[b"WWW", b"example", b"com"]), true),
        (name(&[b"xample", b"com"]), false),
        (name(&[b"ample", b"com"]), false),
        (name(&[b"example", b"org"]), false),
        (name(&[b"a", b"www", b"example", b"com"]), false),
    ];
    for (parent, is_below) in cases {
        let (octets, a, b) = placed(&www, &parent);
        assert_eq!(zones::below(&octets, a, &octets, b), is_below);
        assert_eq!(zones::below(www.wire(), 0, parent.wire(), 0), is_below);
    }
    assert!(zones::below(Name::ROOT.wire(), 0, Name::ROOT.wire(), 0));
    assert!(!zones::below(
        Name::ROOT.wire(),
        0,
        name(&[b"com"]).wire(),
        0
    ));
}

//! Domain-name checks on ordinary names and on the costliest inputs: HTTP
//! Host fields, certificate identity matching, URI reg-names, SNI lists,
//! wire encoding, text syntax, label comparison and case-insensitive
//! equality. One call is one round of the checks its group names.

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_proto_domain_names::{
    Label, Presence, PresentedIdentifiers, ServerName, absolute_host_name, case_equal,
    common_name_match, dns_id_match, host_name, http_host, http_uri_host, name_valid,
    preferred_name, reg_name, same_name, same_reg_name, sni_host_name, sni_list_valid,
    uncompressed,
};
use std::hint::black_box;

fn main() {
    fictionet_bench_support::main();
}

/// The Host field and URI host checks.
#[divan::bench(args = ["normal", "literal", "groups", "future", "name"])]
fn host(bencher: Bencher<'_, '_>, case: &str) {
    let mut groups = [b':'; 4096];
    groups[0] = b'[';
    for position in (1..4094).step_by(2) {
        groups[position] = b'1';
    }
    groups[4095] = b']';
    let mut future = [b'a'; 4096];
    future[..4].copy_from_slice(b"[v1.");
    future[4095] = b']';
    let name = [b'a'; 4096];
    let bytes: &[u8] = match case {
        "normal" => b"www.example.org:8080",
        "literal" => b"[2001:db8::ffff:192.0.2.1]:443",
        "groups" => &groups,
        "future" => &future,
        _ => &name,
    };
    if case == "normal" || case == "literal" {
        assert!(http_host(bytes), "a valid Host field");
    }
    Bench::new(bencher)
        .steady_state()
        .case(case)
        .bytes(bytes.len())
        .run(|| (http_host(black_box(bytes)), http_uri_host(black_box(bytes))));
}

/// Certificate identity and common-name fallback matches.
#[divan::bench(args = ["normal", "maximal", "hostile", "oversized"])]
fn identity(bencher: Bencher<'_, '_>, case: &str) {
    let mut reference = [b'a'; 253];
    let mut presented = [b'A'; 253];
    for position in [63, 127, 191] {
        reference[position] = b'.';
        presented[position] = b'.';
    }
    presented[0] = b'*';
    presented[1] = b'.';
    reference[1] = b'.';
    presented[252] = b'B';
    let star = [b'*'; 4096];
    let (left, right): (&[u8], &[u8]) = match case {
        "normal" => (b"*.Example.Com", b"www.example.com"),
        "maximal" => (&presented[..252], &reference[..252]),
        "hostile" => (&presented, &reference),
        _ => (&star, &reference),
    };
    if case == "normal" {
        assert!(dns_id_match(left, right));
    }
    let absent = PresentedIdentifiers {
        dns_id: Presence::Absent,
        srv_id: Presence::Absent,
        uri_id: Presence::Absent,
        supported_application_id: Presence::Absent,
    };
    Bench::new(bencher)
        .steady_state()
        .case(case)
        .bytes(left.len() + right.len())
        .run(|| {
            (
                dns_id_match(black_box(left), black_box(right)),
                common_name_match(true, black_box(&absent), black_box(left), black_box(right)),
            )
        });
}

/// URI reg-name validation and comparison.
#[divan::bench(args = ["normal", "hostile"])]
fn reg(bencher: Bencher<'_, '_>, case: &str) {
    let mut hostile = [b'a'; 4096];
    hostile[4095] = b'%';
    let bytes: &[u8] = match case {
        "normal" => b"WWW.Example.Com%Af",
        _ => &hostile,
    };
    assert_eq!(reg_name(bytes), case == "normal");
    Bench::new(bencher)
        .steady_state()
        .case(case)
        .bytes(bytes.len())
        .run(|| {
            (
                reg_name(black_box(bytes)),
                same_reg_name(black_box(bytes), black_box(bytes)),
            )
        });
}

/// SNI list checks: one name, 256 entries, 257 entries.
#[divan::bench(args = ["normal", "maximal", "hostile"])]
fn sni(bencher: Bencher<'_, '_>, case: &str) {
    let normal = [ServerName {
        name_type: 0,
        payload: b"WWW.example.com",
    }];
    let hostile: [ServerName<'_>; 257] = core::array::from_fn(|index| ServerName {
        name_type: index.to_le_bytes()[0],
        payload: b"a",
    });
    let names: &[ServerName<'_>] = match case {
        "normal" => &normal,
        "maximal" => &hostile[..256],
        _ => &hostile,
    };
    if case == "normal" {
        assert!(sni_list_valid(names));
    }
    Bench::new(bencher)
        .steady_state()
        .case(case)
        .items(names.len())
        .run(|| sni_list_valid(black_box(names)));
}

/// Wire encoding of 3, 127 and 128 labels.
#[divan::bench(args = ["normal", "maximal", "hostile"])]
fn encode(bencher: Bencher<'_, '_>, case: &str) {
    let normal = [
        Label { octets: b"WWW" },
        Label { octets: b"Example" },
        Label { octets: b"Com" },
    ];
    let many: [Label<'_>; 128] = core::array::from_fn(|_| Label { octets: b"a" });
    let labels: &[Label<'_>] = match case {
        "normal" => &normal,
        "maximal" => &many[..127],
        _ => &many,
    };
    if case == "normal" {
        let (wire, length) = uncompressed(labels).expect("a valid name");
        assert_eq!(&wire[..length], b"\x03WWW\x07Example\x03Com\x00");
    }
    Bench::new(bencher)
        .steady_state()
        .case(case)
        .items(labels.len())
        .run(|| uncompressed(black_box(labels)));
}

/// Four text syntax checks of one name.
#[divan::bench(args = ["normal", "hostile", "address"])]
fn text(bencher: Bencher<'_, '_>, case: &str) {
    let mut hostile = [b'a'; 253];
    for position in [63, 127, 191] {
        hostile[position] = b'.';
    }
    hostile[252] = 255;
    let bytes: &[u8] = match case {
        "normal" => b"WWW.Example.Com",
        "hostile" => &hostile,
        _ => b"000000000000000000000000000000000000000000000000000000000000000.0.0.1",
    };
    if case == "normal" {
        assert!(host_name(bytes) && preferred_name(bytes) && sni_host_name(bytes));
    }
    Bench::new(bencher)
        .steady_state()
        .case(case)
        .bytes(bytes.len())
        .run(|| {
            (
                preferred_name(black_box(bytes)),
                host_name(black_box(bytes)),
                absolute_host_name(black_box(bytes)),
                sni_host_name(black_box(bytes)),
            )
        });
}

/// Label validation and comparison: two labels, or 128.
#[divan::bench(args = ["normal", "hostile"])]
fn name(bencher: Bencher<'_, '_>, case: &str) {
    let normal = [Label { octets: b"WWW" }, Label { octets: b"Example" }];
    let lower = [Label { octets: b"www" }, Label { octets: b"example" }];
    let hostile: [Label<'_>; 128] = core::array::from_fn(|_| Label { octets: b"a" });
    let (left, right): (&[Label<'_>], &[Label<'_>]) = match case {
        "normal" => (&normal, &lower),
        _ => (&hostile, &hostile),
    };
    if case == "normal" {
        assert!(name_valid(left) && same_name(left, right));
    }
    Bench::new(bencher)
        .steady_state()
        .case(case)
        .items(left.len())
        .run(|| {
            (
                name_valid(black_box(left)),
                same_name(black_box(left), black_box(right)),
            )
        });
}

/// Case-insensitive equality: a short name, 253 octets differing only in
/// the last, and 253 equal octets.
#[divan::bench(args = ["normal", "hostile", "equal"])]
fn equal(bencher: Bencher<'_, '_>, case: &str) {
    let mut left = [b'a'; 253];
    let mut right = [b'A'; 253];
    let (left, right): (&[u8], &[u8]) = match case {
        "normal" => (b"WWW.Example.Com", b"www.example.com"),
        "hostile" => {
            left[252] = 255;
            right[252] = 254;
            (&left, &right)
        }
        _ => (&left, &right),
    };
    assert_eq!(case_equal(left, right), case != "hostile");
    Bench::new(bencher)
        .steady_state()
        .case(case)
        .bytes(left.len())
        .run(|| case_equal(black_box(left), black_box(right)));
}

use fictionet_core::domain_names::{
    Label, PresentedIdentifiers, ServerName, absolute_host_name, case_equal, common_name_match,
    dns_id_match, host_name, http_host, http_uri_host, name_valid, preferred_name, reg_name,
    same_name, same_reg_name, sni_host_name, sni_list_valid, uncompressed,
};
use std::hint::black_box;

fn main() {
    let mode = std::env::args().nth(1).unwrap_or_default();
    if mode.starts_with("host-") {
        let mut groups = [b':'; 4096];
        groups[0] = b'[';
        for position in (1..4094).step_by(2) {
            groups[position] = b'1';
        }
        groups[4095] = b']';
        let mut future = [b'a'; 4096];
        future[0] = b'[';
        future[1] = b'v';
        future[2] = b'1';
        future[3] = b'.';
        future[4095] = b']';
        let name = [b'a'; 4096];
        let bytes: &[u8] = match mode.as_str() {
            "host-normal" => b"www.example.org:8080",
            "host-literal" => b"[2001:db8::ffff:192.0.2.1]:443",
            "host-groups" => &groups,
            "host-future" => &future,
            "host-name" => &name,
            _ => panic!("choose host-normal, host-literal, host-groups, host-future or host-name"),
        };
        for _ in 0..1_000_000 {
            black_box(http_host(black_box(bytes)));
            black_box(http_uri_host(black_box(bytes)));
        }
        println!(
            "1000000 Host field and URI host checks of {} octets",
            bytes.len()
        );
        return;
    }
    if mode.starts_with("match-") {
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
        let (left, right): (&[u8], &[u8]) = match mode.as_str() {
            "match-normal" => (b"*.Example.Com", b"www.example.com"),
            "match-maximal" => (&presented[..252], &reference[..252]),
            "match-hostile" => (&presented, &reference),
            "match-oversized" => (&star, &reference),
            _ => panic!("choose match-normal, match-maximal, match-hostile or match-oversized"),
        };
        let absent = PresentedIdentifiers {
            dns_id: false,
            srv_id: false,
            uri_id: false,
            supported_application_id: false,
        };
        for _ in 0..1_000_000 {
            black_box(dns_id_match(black_box(left), black_box(right)));
            black_box(common_name_match(
                true,
                black_box(&absent),
                black_box(left),
                black_box(right),
            ));
        }
        println!(
            "1000000 identity and fallback matches of {} against {} octets",
            left.len(),
            right.len()
        );
        return;
    }
    if mode.starts_with("reg-") {
        let mut hostile = [b'a'; 4096];
        hostile[4095] = b'%';
        let bytes: &[u8] = match mode.as_str() {
            "reg-normal" => b"WWW.Example.Com%Af",
            "reg-hostile" => &hostile,
            _ => panic!("choose reg-normal or reg-hostile"),
        };
        for _ in 0..1_000_000 {
            black_box(reg_name(black_box(bytes)));
            black_box(same_reg_name(black_box(bytes), black_box(bytes)));
        }
        println!(
            "1000000 validations and comparisons of {} octets",
            bytes.len()
        );
        return;
    }
    if mode.starts_with("sni-") {
        let normal = [ServerName {
            name_type: 0,
            payload: b"WWW.example.com",
        }];
        let hostile: [ServerName<'_>; 257] = core::array::from_fn(|index| ServerName {
            name_type: index as u8,
            payload: b"a",
        });
        let names: &[ServerName<'_>] = match mode.as_str() {
            "sni-normal" => &normal,
            "sni-maximal" => &hostile[..256],
            "sni-hostile" => &hostile,
            _ => panic!("choose sni-normal, sni-maximal or sni-hostile"),
        };
        for _ in 0..1_000_000 {
            black_box(sni_list_valid(black_box(names)));
        }
        println!("1000000 SNI list checks of {} entries", names.len());
        return;
    }
    if mode.starts_with("encode-") {
        let normal = [
            Label { octets: b"WWW" },
            Label { octets: b"Example" },
            Label { octets: b"Com" },
        ];
        let many: [Label<'_>; 128] = core::array::from_fn(|_| Label { octets: b"a" });
        let labels: &[Label<'_>] = match mode.as_str() {
            "encode-normal" => &normal,
            "encode-maximal" => &many[..127],
            "encode-hostile" => &many,
            _ => panic!("choose encode-normal, encode-maximal or encode-hostile"),
        };
        for _ in 0..1_000_000 {
            black_box(uncompressed(black_box(labels)));
        }
        println!("1000000 encodings of {} labels", labels.len());
        return;
    }
    if mode.starts_with("text-") {
        let mut hostile = [b'a'; 253];
        for position in [63, 127, 191] {
            hostile[position] = b'.';
        }
        hostile[252] = 255;
        let bytes: &[u8] = match mode.as_str() {
            "text-normal" => b"WWW.Example.Com",
            "text-hostile" => &hostile,
            "text-address" => {
                b"000000000000000000000000000000000000000000000000000000000000000.0.0.1"
            }
            _ => panic!("choose text-normal, text-hostile or text-address"),
        };
        for _ in 0..1_000_000 {
            black_box(preferred_name(black_box(bytes)));
            black_box(host_name(black_box(bytes)));
            black_box(absolute_host_name(black_box(bytes)));
            black_box(sni_host_name(black_box(bytes)));
        }
        println!(
            "1000000 sets of four syntax checks of {} octets",
            bytes.len()
        );
        return;
    }
    if mode.starts_with("name-") {
        let normal = [Label { octets: b"WWW" }, Label { octets: b"Example" }];
        let lower = [Label { octets: b"www" }, Label { octets: b"example" }];
        let hostile: [Label<'_>; 128] = core::array::from_fn(|_| Label { octets: b"a" });
        let (left, right): (&[Label<'_>], &[Label<'_>]) = match mode.as_str() {
            "name-normal" => (&normal, &lower),
            "name-hostile" => (&hostile, &hostile),
            _ => panic!("choose name-normal or name-hostile"),
        };
        for _ in 0..10_000_000 {
            black_box(name_valid(black_box(left)));
            black_box(same_name(black_box(left), black_box(right)));
        }
        println!(
            "10000000 validations and comparisons of {} labels",
            left.len()
        );
        return;
    }
    let mut left = [b'a'; 253];
    let mut right = [b'A'; 253];
    let (left, right): (&[u8], &[u8]) = match mode.as_str() {
        "" | "--bench" | "normal" => (b"WWW.Example.Com", b"www.example.com"),
        "hostile" => {
            left[252] = 255;
            right[252] = 254;
            (&left, &right)
        }
        "equal" => (&left, &right),
        _ => panic!("choose normal, hostile, or equal"),
    };
    for _ in 0..10_000_000 {
        black_box(case_equal(black_box(left), black_box(right)));
    }
    println!("10000000 comparisons of {} octets", left.len());
}

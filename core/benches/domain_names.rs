use fictionet_core::domain_names::{Label, case_equal, name_valid, same_name};
use std::hint::black_box;

fn main() {
    let mode = std::env::args().nth(1).unwrap_or_default();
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

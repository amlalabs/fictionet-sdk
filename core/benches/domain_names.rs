use fictionet_core::domain_names::case_equal;
use std::hint::black_box;

fn main() {
    let mode = std::env::args().nth(1).unwrap_or_default();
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

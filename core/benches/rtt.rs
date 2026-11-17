use fictionet_core::rtt::{Tcp, TcpConfig, TcpSample};
use std::hint::black_box;

fn main() {
    let mode = std::env::args().nth(1).unwrap_or_default();
    let hostile = match mode.as_str() {
        "" | "--bench" | "tcp-normal" => false,
        "tcp-hostile" => true,
        _ => panic!("choose tcp-normal or tcp-hostile"),
    };
    let cfg = TcpConfig::new(1, 1000, 1000, None).unwrap();
    let mut current = Tcp::new(&cfg);
    for position in 0..20_000_000u64 {
        let value = if hostile {
            if position & 1 == 0 { 0 } else { u64::MAX }
        } else {
            1000 + position % 21
        };
        let observation = TcpSample {
            sent_at: 0,
            acknowledged_at: value,
            retransmitted: false,
            timestamp_disambiguated: false,
        };
        current = Tcp::observe(black_box(&cfg), black_box(current), black_box(&observation));
    }
    black_box(current);
    println!("20000000 TCP observations, {mode}");
}

use fictionet_core::Table;
use fictionet_core::rtt::quic::{Ack, Choice, Config, Packet, Quic, Space};
use fictionet_core::rtt::{Tcp, TcpConfig, TcpSample};
use std::hint::black_box;

fn main() {
    let mode = std::env::args().nth(1).unwrap_or_default();
    if mode == "quic-normal" {
        quic_normal();
        return;
    }
    if mode == "quic-hostile" {
        quic_hostile();
        return;
    }
    let hostile = match mode.as_str() {
        "" | "--bench" | "tcp-normal" => false,
        "tcp-hostile" => true,
        _ => panic!("choose tcp-normal, tcp-hostile, quic-normal or quic-hostile"),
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

fn quic_normal() {
    let cfg = Config::default();
    let policies = Choice {
        ignore_initial_delay: false,
        skip_undercut: false,
    };
    let mut state = Quic::new(&cfg);
    for number in 0..10_000_000u64 {
        let sent_at = number * 10000;
        let mut numbers = Table::<u64, (), 1>::new();
        assert!(numbers.insert(number, ()).is_ok());
        let mut previous = Table::<u64, (), 1>::new();
        if number > 0 {
            assert!(previous.insert(number - 1, ()).is_ok());
        }
        let mut sent = Table::<u64, Packet, 1>::new();
        assert!(
            sent.insert(
                number,
                Packet {
                    path: 0,
                    sent_at,
                    eliciting: true
                }
            )
            .is_ok()
        );
        let received_at = sent_at + 1000 + number % 21;
        let ack = Ack {
            space: Space::Application,
            path: 0,
            largest: number,
            numbers: &numbers,
            previous: &previous,
            sent: &sent,
            received_at,
            processed_at: received_at,
            delayed_for_keys: false,
            confirmed: true,
            delay: 0,
            max_ack_delay: 25,
            client: false,
            peer_validated: true,
        };
        state = Quic::receive(black_box(state), black_box(&policies), black_box(&ack));
    }
    black_box(state);
    println!("10000000 QUIC observations including single-row record setup");
}

fn quic_hostile() {
    let cfg = Config::new(u64::MAX, u64::MAX).unwrap();
    let policies = Choice {
        ignore_initial_delay: false,
        skip_undercut: true,
    };
    let mut state = Quic::new(&cfg);
    for _ in 0..64 {
        state = Quic::expire(state);
    }
    let mut numbers = Table::<u64, (), 64>::new();
    let mut previous = Table::<u64, (), 64>::new();
    let mut sent = Table::<u64, Packet, 64>::new();
    for number in 0..64 {
        assert!(numbers.insert(number, ()).is_ok());
        assert!(previous.insert(number, ()).is_ok());
        assert!(
            sent.insert(
                number,
                Packet {
                    path: 0,
                    sent_at: 0,
                    eliciting: true
                }
            )
            .is_ok()
        );
    }
    let ack = Ack {
        space: Space::Application,
        path: 0,
        largest: 63,
        numbers: &numbers,
        previous: &previous,
        sent: &sent,
        received_at: u64::MAX,
        processed_at: u64::MAX,
        delayed_for_keys: false,
        confirmed: true,
        delay: u128::MAX,
        max_ack_delay: u64::MAX,
        client: false,
        peer_validated: true,
    };
    for _ in 0..200_000 {
        state = Quic::receive(black_box(state), black_box(&policies), black_box(&ack));
        black_box(state.pto(
            black_box(&cfg),
            Space::Application,
            true,
            u64::MAX,
            u64::MAX,
            u64::MAX - 1,
        ));
    }
    black_box(state);
    println!("200000 duplicate 64-row QUIC ACKs and saturated PTO queries");
}

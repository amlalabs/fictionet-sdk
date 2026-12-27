//! When an ACK goes that the layer below put off, by RFC 9293 section 3.8.6.3
//! and `LetGo` (`crates/layers/tcp/verification/acceptance/LayerTcpAcceptance/LetGo.lean`): less
//! than 500 ms after the arrival, or as soon as that layer lets go.

use super::call_answers::Tally;
use crate::common::two_hosts::{World, address};
use crate::common::{F_ACK, F_SYN, ack_of, flags_of, seq_of};
use fictionet_core::Address;
use fictionet_core::layer::Layer;
use fictionet_interface_streams::tcp::{
    TcpBound, TcpHostAnswer, TcpHostCall, TcpName, TcpSetting, TcpState,
};

/// The ACKs one host owes.
struct Owed {
    /// The time of each arrival that brought something, and the ACK it needs.
    acks: Vec<(u64, u32)>,
    /// The next octet the host expects.
    next: u32,
}

/// The octets and the FIN the place 0 holds unread.
fn holds(w: &World, h: usize) -> (usize, bool) {
    let b = w.seen(h);
    (b.unread[0], b.status[0].is_some_and(|s| s.closed_there))
}

fn deliver(w: &mut World, h: usize, owed: &mut Owed) {
    let Some(s) = w.wire[h].pop_front() else {
        return;
    };
    let (unread, closed) = holds(w, h);
    let _ = w.arrive(h, &s);
    let (now_unread, now_closed) = holds(w, h);
    if now_unread > unread || now_closed != closed {
        let brought = now_unread.saturating_sub(unread) as u32 + u32::from(now_closed && !closed);
        owed.next = owed.next.wrapping_add(brought);
        owed.acks.push((w.now, owed.next));
    }
}

/// The host sends all it has, and the ACKs it owed are gone with it.
fn send_all(w: &mut World, h: usize, owed: &mut Owed, tally: &mut Tally) {
    while let Some(s) = w.send_one(h) {
        if flags_of(&s) & F_ACK != 0 {
            let ack = ack_of(&s);
            let now = w.now;
            owed.acks.retain(|(t, need)| {
                let covered = ack.wrapping_sub(*need) < 1 << 31;
                if covered && now >= t + 500 {
                    *tally.entry("at 500 ms or later".to_owned()).or_default() += 1;
                } else if covered {
                    *tally.entry("in time".to_owned()).or_default() += 1;
                }
                !covered
            });
        }
        w.wire[1 - h].push_back(s);
    }
}

/// The layer below lets go: the host wakes in time, and once it has nothing
/// left to send it owes no ACK of 500 ms or more.
fn let_go(w: &mut World, h: usize, owed: &mut Owed, tally: &mut Tally) {
    let was = w.hosts[h].waits_below();
    Layer::unblocked(&mut w.hosts[h]);
    if w.hosts[h].row_state(0).is_none() {
        owed.acks.clear();
    }
    let wake = Layer::wake(&w.hosts[h]);
    for (t, need) in &owed.acks {
        assert!(
            wake <= w.now || wake < t + 500,
            "wakes at {wake} for {need} of {t}, now {}",
            w.now
        );
    }
    send_all(w, h, owed, tally);
    if w.hosts[h].row_state(0).is_none() {
        owed.acks.clear();
    }
    for (t, need) in &owed.acks {
        assert!(w.now < t + 500, "{need} of {t} is owed at {}", w.now);
        *tally.entry("may wait".to_owned()).or_default() += 1;
    }
    if was {
        *tally.entry("let go".to_owned()).or_default() += 1;
    }
}

/// The layer below answers "later" to all the host has to send.
fn put_off(w: &mut World, h: usize, tally: &mut Tally) {
    for _ in 0..8 {
        if Layer::prepare(&mut w.hosts[h], w.now).is_none() {
            break;
        }
        Layer::deferred(&mut w.hosts[h], w.now);
        *tally.entry("put off".to_owned()).or_default() += 1;
    }
}

fn opened(seed: u32, delay: u64) -> (World, [TcpName; 2], [Owed; 2]) {
    let mut w = World::new(seed);
    let calls = [
        TcpHostCall::OpenActive {
            row: 0,
            local_address: Address::v4(address(0)),
            local_port: 1000,
            remote_address: Address::v4(address(1)),
            remote_port: 80,
        },
        TcpHostCall::OpenPassive {
            row: 0,
            local_port: 80,
            bound: TcpBound::Any,
        },
    ];
    let names = [0, 1].map(|h| {
        let TcpHostAnswer::Named(name) = w.call(h, calls[h]) else {
            panic!("the OPEN is taken")
        };
        for setting in [TcpSetting::AckDelayMs(delay), TcpSetting::R2Ms(u64::MAX)] {
            let set = TcpHostCall::Set { name, setting };
            assert_eq!(w.call(h, set), TcpHostAnswer::Taken);
        }
        name
    });
    let mut next = [0; 2];
    for h in [0, 1, 0] {
        let s = w.send_one(h).expect("the handshake");
        if flags_of(&s) & F_SYN != 0 {
            next[1 - h] = seq_of(&s).wrapping_add(1);
        }
        let _ = w.arrive(1 - h, &s);
    }
    assert_eq!(w.hosts[1].row_state(0), Some(TcpState::Established));
    let owed = next.map(|next| Owed {
        acks: Vec::new(),
        next,
    });
    (w, names, owed)
}

#[test]
fn an_ack_put_off_goes_when_the_layer_below_lets_go() {
    let mut tally = Tally::new();
    for seed in 1..=600 {
        let delay = [0, 40, 200, 499][seed as usize % 4];
        let (mut w, names, mut owed) = opened(seed, delay);
        let mut holds = [false; 2];
        for _ in 0..400 {
            let h = w.below(2) as usize;
            match w.below(12) {
                0..=2 => {
                    let data = vec![7; 1 + w.below(90) as usize];
                    let _ = w.send(h, names[h], &data, false);
                }
                3 => {
                    let _ = w.receive(h, names[h], 512);
                }
                4..=6 => deliver(&mut w, h, &mut owed[h]),
                7 => holds[h] = !holds[h],
                8 if w.below(40) == 0 => {
                    let _ = w.call(h, TcpHostCall::Close { name: names[h] });
                }
                _ => w.now += [0, 1, 39, 100, 300, 499, 500, 2_500][w.below(8) as usize],
            }
            if holds[h] {
                put_off(&mut w, h, &mut tally);
            } else {
                let_go(&mut w, h, &mut owed[h], &mut tally);
            }
        }
    }
    println!("{tally:?}");
    for arm in ["in time", "at 500 ms or later", "may wait", "let go"] {
        assert!(tally.contains_key(arm), "no run reached {arm:?}");
    }
}

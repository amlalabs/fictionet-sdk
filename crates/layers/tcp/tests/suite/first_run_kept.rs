//! The ready octets lie in one or two runs (`Tcp::readable`). The first run a caller was
//! shown gets no shorter until a RECEIVE takes octets, whatever calls and segments come
//! between, so a caller may still take all of it. Two hosts are driven at random through
//! the calls a stack makes; what is checked comes from `readable` alone.

use crate::common::two_hosts::{BYTES, Did, PLACES, Seen, World, address};
use crate::common::{F_SYN, flags_of, on_device, prepare, text_len};
use fictionet_core::Address;
use fictionet_core::layer::Layer;
use fictionet_interface_streams::tcp::{
    TcpBound, TcpHostAnswer, TcpHostCall, TcpName, TcpSetting, TcpState,
};

/// What came between two looks at a first run.
const KINDS: [&str; 15] = [
    "a segment",
    "a segment of text",
    "early text joined",
    "a segment sent",
    "a SEND",
    "a CLOSE",
    "another call",
    "a settle",
    "a report",
    "a part of the run read",
    "a segment put off",
    "a new device MTU",
    "two runs before",
    "an ABORT or RELEASE, then an OPEN",
    "a SYN in TIME-WAIT",
];

/// The octets of the first run that each place of a host must still have, as far as it
/// holds that many.
type Shown = [usize; PLACES];

/// How often each of `KINDS` was met.
type Met = [u64; KINDS.len()];

fn latest(world: &World, h: usize, at: usize) -> Option<TcpName> {
    world.names[h].iter().rev().find(|n| n.row == at).copied()
}

fn runs(world: &World, h: usize, at: usize) -> (usize, usize) {
    latest(world, h, at).map_or((0, 0), |name| {
        let (first, second) = world.hosts[h].readable(name);
        (first.len(), second.len())
    })
}

/// One of the calls of a stack that `World::step` does not make.
fn other_call(world: &mut World, h: usize, shown: &mut Shown) -> Option<usize> {
    let at = world.below(PLACES as u64) as usize;
    let now = world.now;
    match world.below(12) {
        0..=3 => {
            let mut out = vec![0; world.below(200) as usize];
            if let Ok((count, _)) = world.hosts[h].read_recv_at(now, at, &mut out) {
                shown[at] = shown[at].saturating_sub(count);
                return (count > 0).then_some(9);
            }
            None
        }
        4 | 5 => {
            for _ in 0..3 {
                let _ = world.hosts[h].write_send_at(now, at, &[7; 90]);
                if let Some(segment) = world.send_one(h) {
                    world.wire[1 - h].push_back(segment);
                }
            }
            Some(4)
        }
        6 => {
            let _ = world.hosts[h].close_at(now, at);
            Some(5)
        }
        // The segments on the way change places.
        11 if world.wire[h].len() > 1 => {
            world.wire[h].rotate_left(1);
            None
        }
        7 if world.below(4) == 0 => {
            let _ = world.hosts[h].abort_at(now, at);
            Some(6)
        }
        8 => {
            let mtu = 300 + world.below(1_200) as u32;
            on_device(&mut world.hosts[h], mtu, |host| {
                let _ = prepare(host, now);
                Layer::deferred(host, now);
            });
            Some(11)
        }
        9 | 10 => {
            let _ = prepare(&mut world.hosts[h], now)?;
            Layer::deferred(&mut world.hosts[h], now);
            Some(10)
        }
        _ => None,
    }
}

/// A connection from the first place of host 0 to the first of host 1, that sends each
/// SEND at once.
fn dial(world: &mut World) {
    let listen = TcpHostCall::OpenPassive {
        row: 0,
        local_port: 80,
        bound: TcpBound::Any,
    };
    let _ = world.call(1, listen);
    let open = TcpHostCall::OpenActive {
        row: 0,
        local_address: Address::v4(address(0)),
        local_port: 1000,
        remote_address: Address::v4(address(1)),
        remote_port: 80,
    };
    let _ = world.call(0, open);
    for h in [0, 1, 0] {
        if let Some(segment) = world.send_one(h) {
            let _ = world.arrive(1 - h, &segment);
        }
    }
    for h in 0..2 {
        let name = latest(world, h, 0).expect("the name of the OPEN");
        let setting = TcpSetting::Nagle(false);
        let _ = world.call(h, TcpHostCall::Set { name, setting });
    }
}

/// The kinds of the step `did` at a host, and what it takes from or gives to the first runs.
fn kinds_of(did: &Did, shown: &mut Shown) -> Vec<usize> {
    match did {
        Did::Called(call, answer) => match (call, answer) {
            (TcpHostCall::ReceiveRead { name, .. }, TcpHostAnswer::Received(n)) => {
                shown[name.row] = shown[name.row].saturating_sub(*n);
                if *n > 0 { vec![9] } else { vec![] }
            }
            // A connection opened on a place starts with one whole run.
            (_, TcpHostAnswer::Named(name)) => {
                shown[name.row] = BYTES;
                vec![]
            }
            (TcpHostCall::SendWritten { .. }, _) => vec![4],
            (TcpHostCall::Close { .. }, _) => vec![5],
            _ => vec![6],
        },
        Did::Settled(..) => vec![7],
        Did::Pulled(_) => vec![8],
        Did::Sent(_) => vec![3],
        Did::Took(bytes) if text_len(bytes) > 0 => vec![0, 1],
        Did::Took(_) => vec![0],
        Did::Icmp | Did::Later => vec![],
    }
}

/// How often the step was the end of a connection and the next OPEN of its place, early text
/// joined, and a SYN for a connection in TIME-WAIT.
fn count_step(did: &Did, before: &Seen, after: &Seen, over: &mut [bool; PLACES], met: &mut Met) {
    match did {
        Did::Called(
            TcpHostCall::Abort { name } | TcpHostCall::Release { name },
            TcpHostAnswer::Taken,
        ) => over[name.row] = true,
        Did::Called(_, TcpHostAnswer::Named(name)) => {
            met[13] += u64::from(std::mem::take(&mut over[name.row]));
        }
        Did::Took(bytes) => {
            let text = text_len(bytes);
            let syn = flags_of(bytes) & F_SYN != 0 && after.states != before.states;
            for at in 0..PLACES {
                met[2] += u64::from(after.unread[at] > before.unread[at] + text);
                met[14] += u64::from(syn && before.states[at] == Some(TcpState::TimeWait));
            }
        }
        _ => {}
    }
}

/// The first run of each place has what was shown of it, as far as the place holds that many.
fn check(world: &World, h: usize, shown: &mut Shown, last: &[usize]) {
    for (at, shown) in shown.iter_mut().enumerate() {
        let (first, second) = runs(world, h, at);
        assert!(
            first >= (*shown).min(first + second),
            "{first} and {second} octets, {shown} were shown, after {:?}",
            last.iter().map(|kind| KINDS[*kind]).collect::<Vec<_>>()
        );
        *shown = first.max(*shown);
    }
}

#[test]
fn the_first_run_shown_gets_no_shorter_before_a_receive() {
    let mut met: Met = [0; KINDS.len()];
    for seed in 1..=4_000 {
        let mut world = World::new(seed);
        let mut shown = [[0; PLACES]; 2];
        let mut over = [[false; PLACES]; 2];
        dial(&mut world);
        for _ in 0..900 {
            let looked = [0, 1].map(|h| [0, 1, 2].map(|at| runs(&world, h, at)));
            let (h, kinds) = if world.below(3) == 0 {
                let h = world.below(2) as usize;
                let kind = other_call(&mut world, h, &mut shown[h]);
                (h, kind.into_iter().collect())
            } else {
                let (h, before, did) = world.step();
                count_step(&did, &before, &world.seen(h), &mut over[h], &mut met);
                (h, kinds_of(&did, &mut shown[h]))
            };
            for (h, shown) in shown.iter_mut().enumerate() {
                check(&world, h, shown, &kinds);
            }
            for (first, second) in looked[h] {
                if first > 0 {
                    for kind in &kinds {
                        met[*kind] += 1;
                    }
                    met[12] += u64::from(second > 0);
                }
            }
        }
    }
    for (kind, count) in KINDS.iter().zip(met) {
        println!("{kind}: {count}");
    }
    assert!(!met.contains(&0), "a kind never met");
}

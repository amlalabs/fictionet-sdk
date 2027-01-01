//! `Machines.Calls.NoHangs` (`crates/base/core/verification/proofs/LayerNoHangs.lean`)
//! against the IP layer, with the measures `ip_no_hangs` states
//! (`IpLayer/Top/NoHangs.lean`): the calls the statement counts at one time
//! (`prepare` then `emit`, `unsent` or `deferred`; `pull`; the rest poll),
//! driven at random until the layer rests.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_codec::checksum::internet;
use fictionet_core::Address;
use fictionet_core::layer::{Holds, Layer, Pulled, Takes};
use fictionet_interface_datagrams::{DfMode, IpSend, Leading, SendRefusal};
use fictionet_interface_packets::{IpInput, LinkCast, ToIp};
use fictionet_layer_ip::{
    Arenas, Cidr4, Cidr6, Config, FREE, Ip, Limits, Memory, Message, NO_CIDR4, NO_CIDR6,
    NO_MESSAGE, NO_ROUTE4, NO_ROUTE6, Phase, Route4, Route6, SLOTS, Slot, layout,
};

const ME: u32 = 0x0a00_0001;
const YOU: u32 = 0x0a00_0002;
const ME6: u128 = 0x2001_0db8_0000_0000_0000_0000_0000_0001;
const YOU6: u128 = 0x2001_0db8_0000_0000_0000_0000_0000_0002;
const OTHER6: u128 = 0x2001_0db8_0000_0000_0000_0000_0000_0009;

struct Heap;

impl Memory for Heap {
    type Addresses4 = Vec<Cidr4>;
    type Addresses6 = Vec<Cidr6>;
    type Routes4 = Vec<Route4>;
    type Routes6 = Vec<Route6>;
    type Slots = Vec<Slot>;
    type Reassembly = Vec<u8>;
    type Messages = Vec<Message>;
    type MessageBytes = Vec<u8>;
    type PathMtu4 = Vec<fictionet_layer_ip::PathMtu4>;
    type PathMtu6 = Vec<fictionet_layer_ip::Pmtu6>;
}

fn heap(limits: &Limits) -> Arenas<Heap> {
    let need = layout(limits);
    Arenas {
        addresses4: vec![NO_CIDR4; need.addresses4],
        addresses6: vec![NO_CIDR6; need.addresses6],
        routes4: vec![NO_ROUTE4; need.routes4],
        routes6: vec![NO_ROUTE6; need.routes6],
        slots: vec![FREE; need.slots],
        reassembly: vec![0; need.reassembly_bytes],
        messages: vec![NO_MESSAGE; need.messages],
        message_bytes: vec![0; need.messages_bytes],
        path_mtu4: vec![fictionet_layer_ip::NO_PMTU4; need.path_mtu_entries.0],
        path_mtu6: vec![fictionet_layer_ip::NO_PMTU6; need.path_mtu_entries.1],
    }
}

/// A layer `Ip::build` made (as the states `ip_meets_rfc` relates): this
/// host at `ME`/24 and `ME6`/64, `messages` ICMP messages owed at most.
fn built(messages: usize) -> Ip<Heap> {
    let limits = Limits {
        messages: messages + SLOTS,
        ..Limits::new(1504)
    };
    Ip::build(
        Config::new(1500),
        &limits,
        heap(&limits),
        &[Cidr4 {
            address: ME,
            prefix: 24,
        }],
        &[Cidr6 {
            address: ME6,
            prefix: 64,
        }],
        &[],
        &[],
    )
    .expect("the layout builds")
}

fn v4(protocol: u8, id: u16, offset: u16, more: bool, data: &[u8]) -> Vec<u8> {
    let mut p = vec![0u8; 20 + data.len()];
    p[0] = 0x45;
    p[2..4].copy_from_slice(&((20 + data.len()) as u16).to_be_bytes());
    p[4..6].copy_from_slice(&id.to_be_bytes());
    let flags = offset | if more { 0x2000 } else { 0 };
    p[6..8].copy_from_slice(&flags.to_be_bytes());
    p[8] = 64;
    p[9] = protocol;
    p[12..16].copy_from_slice(&YOU.to_be_bytes());
    p[16..20].copy_from_slice(&ME.to_be_bytes());
    let sum = internet(&p[..20]);
    p[10..12].copy_from_slice(&sum.to_be_bytes());
    p[20..].copy_from_slice(data);
    p
}

fn v6(next: u8, payload: &[u8]) -> Vec<u8> {
    let mut p = vec![0u8; 40 + payload.len()];
    p[0] = 0x60;
    p[4..6].copy_from_slice(&(payload.len() as u16).to_be_bytes());
    p[6] = next;
    p[7] = 64;
    p[8..24].copy_from_slice(&YOU6.to_be_bytes());
    p[24..40].copy_from_slice(&ME6.to_be_bytes());
    p[40..].copy_from_slice(payload);
    p
}

fn frag6(id: u32, offset: u16, more: bool, data: &[u8]) -> Vec<u8> {
    let mut payload = vec![17, 0];
    let word = (offset << 3) | u16::from(more);
    payload.extend_from_slice(&word.to_be_bytes());
    payload.extend_from_slice(&id.to_be_bytes());
    payload.extend_from_slice(data);
    v6(44, &payload)
}

fn echo4(data: &[u8]) -> Vec<u8> {
    let mut echo = vec![8, 0, 0, 0, 0x12, 0x34, 0, 1];
    echo.extend_from_slice(data);
    let sum = internet(&echo);
    echo[2..4].copy_from_slice(&sum.to_be_bytes());
    v4(1, 0, 0, false, &echo)
}

/// A send IP answers "later" for: from an IPv6 address the host does not
/// hold.
fn later6() -> IpSend<u32, Leading> {
    IpSend {
        source: Address::v6(OTHER6),
        destination: Address::v6(YOU6),
        protocol: 17,
        tos: 0,
        hop_limit: None,
        df_mode: DfMode::Dont,
        options: Leading::NONE,
        payload: 20,
        receiver_limit: None,
        initializing: false,
    }
}

/// The clock IP acts at in a call at `now`: the later of the call's
/// (`call_time`) and the host's.
fn eff(ip: &Ip<Heap>, now: u64) -> u64 {
    let now = if now < u64::MAX { now } else { u64::MAX - 1 };
    now.max(ip.host.now)
}

fn used(ip: &Ip<Heap>) -> u64 {
    ip.reasm
        .slots
        .iter()
        .filter(|s| matches!(s.phase, Phase::Gathering | Phase::Abandoned))
        .count() as u64
}

/// Slots whose reassembly has run out at `now`'s clock (`expiring`).
fn expiring(ip: &Ip<Heap>, now: u64) -> u64 {
    let e = eff(ip, now);
    (0..ip.reasm.count)
        .filter(|&at| ip.reasm.expired(at, e))
        .count() as u64
}

/// The measure every move at `now` lowers (`ip_no_hangs`'s `ends`):
/// `2 * (owed + expiring) + [deferred_at ≠ eff]`.
fn work(ip: &Ip<Heap>, now: u64) -> u64 {
    2 * (ip.host.icmp.len as u64 + expiring(ip, now)) + u64::from(ip.deferred_at != eff(ip, now))
}

/// The rank of `wakes`: `3 * used + want + [owed]`, `want` 2 for a want
/// wake of 0 (at once), 0 for none (`u64::MAX`), else 1.
fn rank(ip: &Ip<Heap>) -> u64 {
    let want = match ip.host.want_wake {
        0 => 2,
        u64::MAX => 0,
        _ => 1,
    };
    3 * used(ip) + want + u64::from(ip.host.icmp.len > 0)
}

/// The measures the Lean proof states (`ipBurst`, `ipRank`):
/// `2 * (2 * used + owed) + [deferred_at ≠ eff]` and
/// `2 * used + want + owed`.
fn work_lean(ip: &Ip<Heap>, now: u64) -> u64 {
    2 * (2 * used(ip) + ip.host.icmp.len as u64) + u64::from(ip.deferred_at != eff(ip, now))
}

/// The measure every silent move lowers (`IpLayerNoHangs.silentMeasure`):
/// `used + owed + [deferred_at ≠ eff]`, at most `slots + messages + 1`.
fn silent_lean(ip: &Ip<Heap>, now: u64) -> u64 {
    used(ip) + ip.host.icmp.len as u64 + u64::from(ip.deferred_at != eff(ip, now))
}

fn rank_lean(ip: &Ip<Heap>) -> u64 {
    let want = match ip.host.want_wake {
        0 => 2,
        u64::MAX => 0,
        _ => 1,
    };
    2 * used(ip) + want + ip.host.icmp.len as u64
}

/// What happened in a move.
#[derive(PartialEq, Eq, Clone, Copy)]
enum Move {
    Sent,
    Unsent,
    Deferred,
    Rested,
}

fn run(seed: u64, messages: usize) -> (u64, u64, u64) {
    let mut x: u64 = seed;
    let mut rnd = move |n: u64| {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        x % n
    };
    let mut ip = built(messages);
    let ticks = ip.host.icmp.count as u64 + ip.reasm.count as u64 + 1;
    let (mut worst, mut moves, mut wakes_checked) = (0u64, 0u64, 0u64);
    let mut now = 0u64;
    let mut id = 0u16;
    for _ in 0..3_000 {
        now = match rnd(5) {
            0 => now,
            1 => now + 1,
            2 => now + 1 + rnd(1000),
            3 => now + 30_000 + rnd(40_000),
            _ => now + rnd(200_000),
        };
        for _ in 0..rnd(4) {
            id = id.wrapping_add(1);
            let p = match rnd(5) {
                0 => echo4(&[1, 2, 3, 4]),
                1 => v4(17, id, 0, true, &[7; 16]),
                2 => v4(17, id, 2, false, &[7; 8]),
                3 => frag6(u32::from(id), 0, true, &[5; 16]),
                _ => frag6(u32::from(id), 2, false, &[5; 8]),
            };
            let bytes: &[u8] = &p;
            let input = if bytes[0] >> 4 == 4 {
                ToIp::Packet(IpInput::Ipv4 {
                    bytes,
                    link: LinkCast::Unicast,
                })
            } else {
                ToIp::Packet(IpInput::Ipv6 {
                    bytes,
                    multicast: false,
                })
            };
            let _ = ip.arrive(now, input);
            if ip.held().is_some() {
                ip.release(now, None);
            }
        }
        if rnd(6) == 0 {
            ip.want(now, &later6());
        }
        if rnd(8) == 0 {
            ip.unblocked();
        }
        // The state the current run of silent moves started from: due at
        // `now`, its rank, and whether every move since was a poll or a
        // pull that took (`Quiet`: the layer below neither refused nor
        // deferred).
        let mut due = ip.wake() <= now;
        let mut rank0 = rank(&ip);
        let mut rank0_l = rank_lean(&ip);
        let mut quiet_run = true;
        let mut silent = 0;
        loop {
            moves += 1;
            assert!(moves < 10_000_000, "no end at one time");
            let (before, rank_before) = (work(&ip, now), rank(&ip));
            let (before_l, rank_before_l) = (work_lean(&ip, now), rank_lean(&ip));
            let silent_before = silent_lean(&ip, now);
            let due_here = ip.wake() <= now;
            let m = if let Some(h) = ip.prepare(now) {
                match rnd(3) {
                    0 => {
                        let mut out = vec![0u8; h.len];
                        ip.emit(now, &mut out);
                        Move::Sent
                    }
                    1 => {
                        ip.unsent(now, SendRefusal::NoRoute);
                        Move::Unsent
                    }
                    _ => {
                        ip.deferred(now);
                        Move::Deferred
                    }
                }
            } else {
                match ip.pull(now) {
                    Pulled::Nothing => Move::Rested,
                    _ => panic!("IP's pull answers Nothing"),
                }
            };
            if m == Move::Rested {
                let w = ip.wake();
                assert!(w > now, "a poll that found nothing left wake {w} at {now}");
                if due && quiet_run && w != u64::MAX {
                    assert!(
                        rank(&ip) < rank0,
                        "due, quiet, rested at {w} with rank {} from {rank0}",
                        rank(&ip)
                    );
                    assert!(rank_lean(&ip) < rank0_l, "ipRank kept on a quiet due rest");
                    wakes_checked += 1;
                }
                if due_here {
                    assert!(rank_lean(&ip) <= rank_before_l, "a due rest raised ipRank");
                    assert!(rank(&ip) <= rank_before, "a due rest raised the rank");
                }
                break;
            }
            assert!(work(&ip, now) < before, "a move kept work at {now}");
            assert!(
                work_lean(&ip, now) < before_l,
                "a move kept 2 * ipBurst + [not deferred]"
            );
            if m != Move::Sent {
                assert!(
                    silent_lean(&ip, now) < silent_before,
                    "a silent move kept the silent measure"
                );
            }
            if m == Move::Sent {
                silent = 0;
                due = ip.wake() <= now;
                rank0 = rank(&ip);
                rank0_l = rank_lean(&ip);
                quiet_run = true;
            } else {
                silent += 1;
                quiet_run = false;
                if due_here {
                    assert!(
                        rank_lean(&ip) <= rank_before_l,
                        "a due silent move raised ipRank"
                    );
                    assert!(
                        rank(&ip) <= rank_before,
                        "a due silent move raised the rank"
                    );
                }
            }
            worst = worst.max(silent);
            assert!(
                silent <= ticks,
                "{silent} silent moves at {now} (bound {ticks})"
            );
        }
    }
    (worst, moves, wakes_checked)
}

#[test]
fn every_move_at_one_time_lowers_the_measures() {
    for (seed, messages) in [
        (0x9e37_79b9_7f4a_7c15, 2),
        (0x2545_f491_4f6c_dd1d, 2),
        (7, 1),
        (11, 4),
        (13, 8),
    ] {
        let (worst, moves, wakes) = run(seed, messages);
        println!(
            "messages {messages}: worst silent run {worst} over {moves} moves; {wakes} quiet due rests"
        );
    }
}

/// `NoHangs.wakes` as typed before (`Silent` runs, deferrals included) is
/// false for IP: a layer below that answers "later" at every time makes a
/// due IP send nothing and rest with the next time as its wake, for as
/// long as it defers, so no rank can fall each time.
#[test]
fn a_layer_below_that_defers_at_every_time_keeps_ip_waking() {
    let mut ip = built(2);
    let _ = ip.arrive(
        10,
        ToIp::Packet(IpInput::Ipv4 {
            bytes: &echo4(&[1, 2, 3, 4]),
            link: LinkCast::Unicast,
        }),
    );
    let mut now = 10u64;
    for round in 0..100_000u64 {
        assert!(ip.wake() <= now, "due at {now}");
        assert!(ip.prepare(now).is_some(), "the reply is offered");
        ip.deferred(now);
        assert!(ip.prepare(now).is_none(), "not again at {now}");
        assert!(matches!(ip.pull(now), Pulled::Nothing));
        let w = ip.wake();
        assert!(w > now && w != u64::MAX, "rests with a later wake {w}");
        assert_eq!(w, now + 1, "round {round}");
        now = w;
    }
}

/// IP's clock past `u64::MAX / 2` (a call at the clock's end came) while a
/// reassembly opened early is due before `u64::MAX / 2`, another opened at
/// the clock's end saturating its deadline: the poll at the due time frees
/// the due slot, lowers the rank, and every poll after leaves a wake past
/// the call.
#[test]
fn the_reassembly_rank_falls_when_ips_clock_is_past_half() {
    let mut ip = built(2);
    let first = v4(17, 1, 0, true, &[7; 16]);
    let _ = ip.arrive(
        10,
        ToIp::Packet(IpInput::Ipv4 {
            bytes: &first,
            link: LinkCast::Unicast,
        }),
    );
    let late = v4(17, 2, 0, true, &[7; 16]);
    let _ = ip.arrive(
        u64::MAX - 5,
        ToIp::Packet(IpInput::Ipv4 {
            bytes: &late,
            link: LinkCast::Unicast,
        }),
    );
    assert!(ip.host.now >= u64::MAX / 2, "IP's clock is past half");
    // The early slot, past its deadline, ended at the new datagram's
    // arrival with the Time Exceeded it owes; the saturated one is
    // kept.
    assert_eq!(used(&ip), 1);
    let now = 70_000;
    assert!(ip.wake() <= now, "due by the Time Exceeded owed");
    let r0 = rank(&ip);
    // The Time Exceeded is offered; the layer below takes it.
    let mut sent = 0;
    while let Some(h) = ip.prepare(now) {
        let mut out = vec![0u8; h.len];
        ip.emit(now, &mut out);
        sent += 1;
    }
    assert_eq!(sent, 1, "the early slot's Time Exceeded");
    assert!(matches!(ip.pull(now), Pulled::Nothing));
    assert_eq!(used(&ip), 1, "the saturated one kept");
    assert!(rank(&ip) < r0);
    for t in [now, now + 1, 1 << 40] {
        assert!(ip.prepare(t).is_none());
        let w = ip.wake();
        assert!(w > t, "wake {w} at {t}");
        assert!(w >= u64::MAX - 1, "only the clock's end is left: {w}");
    }
    // At the clock's end a want armed at once waits until u64::MAX - 1.
    ip.want(now, &later6());
    assert!(ip.prepare(now).is_none());
    assert!(ip.wake() > now);
}

/// The silent moves at `now` until IP sends or rests, the layer below
/// answering by `policy` (0: always "never", 1: always "later", 2: at
/// random, 3: "never" with one "later" at random). IP is moved on to its
/// rest either way.
fn silent_run(ip: &mut Ip<Heap>, now: u64, policy: u64, rnd: &mut impl FnMut(u64) -> u64) -> u64 {
    let (mut silent, mut worst) = (0u64, 0u64);
    for _ in 0..100_000 {
        if let Some(h) = ip.prepare(now) {
            let answer = match policy {
                0 => 0,
                1 => 1,
                2 => rnd(3),
                _ => u64::from(rnd(8) == 0),
            };
            match answer {
                0 => {
                    ip.unsent(now, SendRefusal::NoRoute);
                    silent += 1;
                }
                1 => {
                    ip.deferred(now);
                    silent += 1;
                }
                _ => {
                    let mut out = vec![0u8; h.len];
                    ip.emit(now, &mut out);
                    silent = 0;
                }
            }
            worst = worst.max(silent);
        } else {
            assert!(matches!(ip.pull(now), Pulled::Nothing));
            if ip.wake() <= now {
                silent += 1;
                worst = worst.max(silent);
                continue;
            }
            break;
        }
    }
    worst
}

/// The longest silent run at one time with every reassembly slot open
/// (first fragments, so each owes a Time Exceeded when it runs out), the
/// ICMP queue full of echo replies, and the layer below refusing or
/// deferring. Each message is refused in one move, so the bound is
/// `slots + messages + 1`.
#[test]
fn worst_silent_run_with_full_slots_and_queue() {
    for messages in [1usize, 2, 4, 8] {
        let mut worst = 0u64;
        let mut by_policy = [0u64; 4];
        for seed in 1..=400u64 {
            let mut x: u64 = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1;
            let mut rnd = move |n: u64| {
                x ^= x << 13;
                x ^= x >> 7;
                x ^= x << 17;
                x % n
            };
            let mut ip = built(messages);
            let ticks = ip.reasm.count as u64 + ip.host.icmp.count as u64 + 1;
            let mut now = rnd(1000);
            let mut id = 0u16;
            for _ in 0..40 {
                // Open more reassemblies than there are slots, v4 and v6,
                // and ask for more echo replies than the queue holds.
                for _ in 0..(2 * ip.reasm.count + rnd(3) as usize) {
                    id = id.wrapping_add(1);
                    let p = if rnd(2) == 0 {
                        v4(17, id, 0, true, &[7; 16])
                    } else {
                        frag6(u32::from(id), 0, true, &[5; 16])
                    };
                    let bytes: &[u8] = &p;
                    let input = if bytes[0] >> 4 == 4 {
                        ToIp::Packet(IpInput::Ipv4 {
                            bytes,
                            link: LinkCast::Unicast,
                        })
                    } else {
                        ToIp::Packet(IpInput::Ipv6 {
                            bytes,
                            multicast: false,
                        })
                    };
                    let _ = ip.arrive(now, input);
                    if ip.held().is_some() {
                        ip.release(now, None);
                    }
                }
                // The slots run out together.
                now += 60_000 + rnd(3);
                for _ in 0..(2 * ip.host.icmp.count + rnd(3) as usize) {
                    let _ = ip.arrive(
                        now,
                        ToIp::Packet(IpInput::Ipv4 {
                            bytes: &echo4(&[1, 2, 3, 4]),
                            link: LinkCast::Unicast,
                        }),
                    );
                    if ip.held().is_some() {
                        ip.release(now, None);
                    }
                }
                if rnd(3) == 0 {
                    ip.want(now, &later6());
                }
                if rnd(2) == 0 {
                    ip.unblocked();
                }
                let policy = rnd(4);
                let w = silent_run(&mut ip, now, policy, &mut rnd);
                assert!(w <= ticks, "{w} silent moves (bound {ticks})");
                by_policy[policy as usize] = by_policy[policy as usize].max(w);
                worst = worst.max(w);
                now += 1 + rnd(5);
            }
        }
        println!(
            "slots 4, messages {messages}: bound {}, worst silent run {worst} (never {}, later {}, random {}, never+one later {})",
            4 + messages + 1,
            by_policy[0],
            by_policy[1],
            by_policy[2],
            by_policy[3]
        );
    }
}

/// A message in fragments is refused once, as one that goes whole, so the
/// silent moves of a full queue are one for each message.
#[test]
fn a_message_in_fragments_is_refused_in_one_move() {
    let mut ip = built(4);
    ip.path_too_big(
        0,
        fictionet_interface_datagrams::TooBig {
            destination: Address::v4(YOU),
            mtu: 552,
            quoted: (1500, 20),
        },
    );
    for _ in 0..4 {
        let _ = ip.arrive(
            0,
            ToIp::Packet(IpInput::Ipv4 {
                bytes: &echo4(&[7; 1400]),
                link: LinkCast::Unicast,
            }),
        );
    }
    // 1408 octets go in three fragments of at most 528.
    assert_eq!(silent_run(&mut ip, 0, 0, &mut |_| 0), 4);
    assert!(ip.prepare(0).is_none(), "nothing is owed any more");
}

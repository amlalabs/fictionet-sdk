//! What `Tcp::settle` answers, by the rules of `SettleAnswers`
//! (`crates/layers/tcp/verification/acceptance/LayerTcpAcceptance/SettleAnswers.lean`): `true`
//! exactly when the place holds a row, every connection of it is CLOSED, no
//! report of it waits, and a reset it owes has room; `false` changes nothing;
//! and a settled name is a connection that does not exist.

use crate::common::two_hosts::{Did, PLACES, World};
use crate::common::{F_RST, flags_of};
use fictionet_interface_streams::tcp::{
    TcpError, TcpHostAnswer, TcpHostCall, TcpName, TcpSetting, TcpStatus,
};

#[derive(Default, Debug)]
struct Counts {
    settles: u64,
    yes: u64,
    no_row: u64,
    open: u64,
    report: u64,
    reset: u64,
    /// Of these, those where a connection had its turn before the reset.
    connection_first: u64,
}

fn check(w: &mut World, h: usize, at: usize, yes: bool, open: bool, n: &mut Counts) {
    n.settles += 1;
    if yes {
        n.yes += 1;
        assert!(at < PLACES, "a place without a row settled");
        assert!(!open, "an open connection settled");
        while let Some(r) = w.pull_report(h) {
            assert_ne!(r.name.row, at, "a report was lost: {r:?}");
        }
        let gone = TcpHostAnswer::Refused(TcpError::ConnectionDoesNotExist);
        let names: Vec<TcpName> = w.names[h].iter().copied().filter(|n| n.row == at).collect();
        for name in names.into_iter().rev().take(2) {
            for call in [
                TcpHostCall::SendWritten {
                    name,
                    count: 0,
                    urgent: false,
                },
                TcpHostCall::ReceiveRead { name, count: 1 },
                TcpHostCall::Status { name },
                TcpHostCall::Close { name },
                TcpHostCall::Abort { name },
                TcpHostCall::Release { name },
                TcpHostCall::Set {
                    name,
                    setting: TcpSetting::Nagle(true),
                },
            ] {
                assert_eq!(w.call(h, call), gone, "{call:?} after the place settled");
            }
        }
        return;
    }
    if at >= PLACES {
        n.no_row += 1;
        return;
    }
    if open {
        n.open += 1;
        return;
    }
    let mut waited = false;
    while let Some(r) = w.pull_report(h) {
        waited |= r.name.row == at;
    }
    if waited {
        n.report += 1;
        return;
    }
    // Only a reset without room is left: once one of the host's resets went,
    // the place settles, and its own reset still goes.
    n.reset += 1;
    // Resets and connections go in turn (`prepare_emit_reset_after_row_rfc`):
    // one segment of a connection goes before the reset, and only when the last
    // segment of the host was a reset.
    let is_reset = |s: &Vec<u8>| flags_of(s) & F_RST != 0;
    let reset_last = w.sent[h].as_ref().is_some_and(is_reset);
    let connections = w.seen(h).status;
    let mut first = w.send_one(h).expect("a full ring has a reset to send");
    if reset_last && !is_reset(&first) {
        n.connection_first += 1;
        let ports = |c: &TcpStatus| [c.local_port, c.remote_port].map(u16::to_be_bytes).concat();
        let its = connections.iter().flatten().any(|c| ports(c) == first[..4]);
        assert!(its, "a segment of no connection before the reset");
        first = w.send_one(h).expect("a full ring has a reset to send");
    }
    assert!(is_reset(&first), "the reset had its turn");
    assert!(w.hosts[h].settle(at), "refused without a cause");
    let mut resets = 0;
    while let Some(s) = w.send_one(h) {
        resets += u32::from(flags_of(&s) & F_RST != 0);
    }
    assert!(resets >= 4, "the place's reset was lost");
}

#[test]
fn settle_answers_true_exactly_when_the_place_is_over() {
    let mut n = Counts::default();
    for seed in 1..=1000 {
        let mut w = World::new(seed);
        for _ in 0..1500 {
            let (h, before, did) = w.step();
            if let Did::Settled(at, yes) = did {
                let open = at < PLACES && before.states[at].is_some();
                if !yes {
                    assert_eq!(w.seen(h), before, "a refused settlement changed the host");
                }
                check(&mut w, h, at, yes, open, &mut n);
            }
        }
    }
    println!("{n:?}");
    // Every arm is reached, so a settle that always answers `true` would be
    // wrong `no_row + open + report + reset` times, and one that always
    // answers `false` `yes` times.
    assert!(n.yes > 0 && n.no_row > 0 && n.open > 0 && n.report > 0 && n.reset > 0);
    assert!(n.connection_first > 0 && n.connection_first < n.reset);
}

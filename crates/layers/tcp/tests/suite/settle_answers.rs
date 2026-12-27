//! What `Tcp::settle` answers, by the rules of `SettleAnswers`
//! (`crates/layers/tcp/verification/acceptance/LayerTcpAcceptance/SettleAnswers.lean`): `true`
//! exactly when the place holds a row, every connection of it is CLOSED, no
//! report of it waits, and a reset it owes has room; `false` changes nothing;
//! and a settled name is a connection that does not exist.

use crate::common::two_hosts::{Did, PLACES, World};
use crate::common::{F_RST, flags_of};
use fictionet_interface_streams::tcp::{TcpError, TcpHostAnswer, TcpHostCall, TcpName, TcpSetting};

#[derive(Default, Debug)]
struct Counts {
    settles: u64,
    yes: u64,
    no_row: u64,
    open: u64,
    report: u64,
    reset: u64,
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
    let first = w.send_one(h).expect("a full ring has a reset to send");
    assert_ne!(flags_of(&first) & F_RST, 0);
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
}

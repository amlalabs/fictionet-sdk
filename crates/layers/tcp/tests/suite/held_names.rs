//! A RECEIVE on a name the application holds is answered by its connection:
//! "connection does not exist" is for the other names.

use super::call_answers::Tally;
use crate::common::two_hosts::{Did, PLACES, Seen, World};
use fictionet_interface_streams::tcp::{TcpError, TcpHostAnswer, TcpHostCall, TcpName};

/// What became of a name an OPEN returned.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Fate {
    Held,
    Aborted,
    Released,
    Settled,
    /// A later OPEN returned a name of the row.
    OpenedAgain,
}

type Fates = Vec<(TcpName, Fate)>;

/// What the step did to the names.
fn note(fates: &mut Fates, b: &Seen, did: &Did) {
    let mut give_up = |hit: &dyn Fn(TcpName) -> bool, to: Fate| {
        for (_, fate) in fates
            .iter_mut()
            .filter(|(n, f)| *f == Fate::Held && hit(*n))
        {
            *fate = to;
        }
    };
    match did {
        Did::Called(_, TcpHostAnswer::Named(name)) => {
            assert_eq!(b.states[name.row], None, "an OPEN took a live row");
            give_up(&|n| n.row == name.row, Fate::OpenedAgain);
            fates.push((*name, Fate::Held));
        }
        Did::Called(TcpHostCall::Abort { name }, TcpHostAnswer::Taken) => {
            give_up(&|n| n == *name, Fate::Aborted);
        }
        Did::Called(TcpHostCall::Release { name }, TcpHostAnswer::Taken) => {
            give_up(&|n| n == *name, Fate::Released);
        }
        Did::Settled(row, true) => give_up(&|n| n.row == *row, Fate::Settled),
        _ => {}
    }
}

/// A RECEIVE on `name`, and whether it may be denied.
fn ask(w: &mut World, h: usize, name: TcpName, fates: &Fates, tally: &mut Tally) {
    let b = w.seen(h);
    let denied = TcpHostAnswer::Refused(TcpError::ConnectionDoesNotExist);
    let (_, answer) = w.receive(h, name, 1);
    let fate = fates.iter().find(|(n, _)| *n == name).map(|(_, f)| *f);
    let arm = if fate == Some(Fate::Held) {
        // One that ended with nothing left to say does not exist.
        let (live, unread) = (b.states[name.row].is_some(), b.unread[name.row] > 0);
        assert!(answer != denied || !live && !unread, "{name:?} is held");
        format!(
            "Held, live {live}, unread {unread}: {}",
            if answer == denied {
                "denied"
            } else {
                "answered"
            }
        )
    } else {
        assert_eq!(answer, denied, "{name:?}, {fate:?}");
        fate.map_or_else(
            || "never returned: denied".to_owned(),
            |f| format!("{f:?}: denied"),
        )
    };
    *tally.entry(arm).or_default() += 1;
}

const ARMS: [&str; 9] = [
    "Aborted: denied",
    "Released: denied",
    "Settled: denied",
    "OpenedAgain: denied",
    "never returned: denied",
    "Held, live true, unread true: answered",
    "Held, live true, unread false: answered",
    "Held, live false, unread true: answered",
    "Held, live false, unread false: answered",
];

#[test]
fn a_held_name_is_not_denied() {
    let mut tally = Tally::new();
    for seed in 1..=500 {
        let mut w = World::new(seed);
        let mut fates = [Fates::new(), Fates::new()];
        for _ in 0..1500 {
            let (h, b, did) = w.step();
            note(&mut fates[h], &b, &did);
            if w.below(4) == 0 {
                let known = fates[h].len() as u64;
                let last = (w.below(8) as usize).min(fates[h].len());
                let name = if known == 0 || w.below(8) == 0 {
                    TcpName {
                        row: w.below(PLACES as u64 + 1) as usize,
                        generation: 1 << 40,
                    }
                } else {
                    fates[h][fates[h].len() - last.max(1)].0
                };
                ask(&mut w, h, name, &fates[h], &mut tally);
            }
        }
    }
    for (what, n) in &tally {
        println!("{n:>8} {what}");
    }
    for arm in ARMS {
        assert!(tally.contains_key(arm), "no run reached {arm:?}");
    }
}

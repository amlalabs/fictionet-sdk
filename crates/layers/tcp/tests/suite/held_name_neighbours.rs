//! A RECEIVE on a name next to one the application holds: the names of the same
//! row that no OPEN returned. Each is denied, and the held name still answers.

use crate::common::two_hosts::{Did, PLACES, World};
use fictionet_interface_streams::tcp::{TcpError, TcpHostAnswer, TcpHostCall, TcpName};

const DENIED: TcpHostAnswer = TcpHostAnswer::Refused(TcpError::ConnectionDoesNotExist);

/// What the step did to the names the application holds.
fn note(holds: &mut [Option<TcpName>; PLACES], did: &Did) {
    match did {
        Did::Called(_, TcpHostAnswer::Named(name)) => holds[name.row] = Some(*name),
        Did::Called(
            TcpHostCall::Abort { name } | TcpHostCall::Release { name },
            TcpHostAnswer::Taken,
        ) if holds[name.row] == Some(*name) => holds[name.row] = None,
        Did::Settled(row, true) => holds[*row] = None,
        _ => {}
    }
}

#[test]
fn a_name_no_open_returned_is_denied_and_the_held_one_answers() {
    // Asks on: the next name, name 0, the last name, and the held name after them.
    let (mut next, mut zero, mut last, mut held) = (0, 0, 0, 0);
    for seed in 1..=300 {
        let mut w = World::new(seed);
        // The name of each row the application holds: returned, and neither
        // aborted, released, settled nor followed by a later one.
        let mut holds = [[None::<TcpName>; PLACES]; 2];
        for _ in 0..1500 {
            let (h, _, did) = w.step();
            note(&mut holds[h], &did);
            for (row, held_name) in holds[h].iter().enumerate() {
                let b = w.seen(h);
                let (Some(name), Some(_)) = (*held_name, b.states[row]) else {
                    continue;
                };
                for (generation, count) in [
                    (name.generation + 1, &mut next),
                    (0, &mut zero),
                    (u64::MAX, &mut last),
                ] {
                    let asked = TcpName { row, generation };
                    assert_eq!(w.receive(h, asked, 1).1, DENIED, "{asked:?}, {name:?} held");
                    *count += 1;
                }
                assert_eq!(w.seen(h), b, "a denied call changed the host");
                assert_ne!(w.receive(h, name, 0).1, DENIED, "{name:?} is held");
                held += 1;
            }
        }
    }
    println!("{next} next, {zero} zero, {last} last, {held} held");
    assert!(held > 0);
}

//! A segment longer than the longest header (60 octets, RFC 9293 section 3.1)
//! carries octets that a user gave: the last name an OPEN gave its place took
//! a SEND of one octet or more on that connection, and no settlement of the
//! place answered yes since. The names are never given twice.

use std::collections::BTreeSet;

use super::call_answers::Tally;
use crate::common::two_hosts::{Did, PLACES, World};
use crate::common::{header_len, text_len};
use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall, TcpName};

/// What the calls say of the name a place holds.
#[derive(Clone, Copy)]
struct Held {
    name: TcpName,
    gave: bool,
    released: bool,
}

fn took(
    places: &mut [Option<Held>],
    given: &mut BTreeSet<(usize, u64)>,
    call: TcpHostCall,
    answer: TcpHostAnswer,
) {
    match (call, answer) {
        (_, TcpHostAnswer::Named(name)) => {
            assert!(
                given.insert((name.row, name.generation)),
                "{name:?} given twice"
            );
            places[name.row] = Some(Held {
                name,
                gave: false,
                released: false,
            });
        }
        (TcpHostCall::SendWritten { name, count, .. }, TcpHostAnswer::Taken) => {
            let held = places[name.row].as_mut().filter(|held| held.name == name);
            held.expect("a SEND taken on a name its place has not").gave |= count > 0;
        }
        (TcpHostCall::Release { name }, TcpHostAnswer::Taken) => {
            if let Some(held) = places[name.row].as_mut().filter(|held| held.name == name) {
                held.released = true;
            }
        }
        _ => {}
    }
}

#[test]
fn a_segment_longer_than_a_header_has_octets_of_a_send() {
    let mut tally = Tally::new();
    let mut note = |length: &str, whose: &str| {
        *tally.entry(format!("{length}, {whose}")).or_default() += 1;
    };
    for seed in 1..400 {
        let mut w = World::new(seed);
        let mut places = [[None; PLACES]; 2];
        let mut given = [BTreeSet::new(), BTreeSet::new()];
        for _ in 0..900 {
            let (h, _, did) = w.step();
            match did {
                Did::Called(call, answer) => took(&mut places[h], &mut given[h], call, answer),
                Did::Settled(at, true) => places[h][at] = None,
                Did::Sent(s) => {
                    assert!(header_len(&s) <= 60);
                    let ports = |at: usize| u16::from_be_bytes([s[at], s[at + 1]]);
                    // The place whose connection has the ports of the segment, or, as STATUS
                    // says nothing of a released name, the released ones.
                    let held = places[h].iter().flatten();
                    let named = held.clone().find(|held| {
                        w.hosts[h].status(held.name).is_some_and(|status| {
                            (status.local_port, status.remote_port) == (ports(0), ports(2))
                        })
                    });
                    let gave = named.map_or_else(
                        || held.clone().any(|held| held.released && held.gave),
                        |held| held.gave,
                    );
                    let length = match (s.len() > 60, text_len(&s) > 0) {
                        (true, _) => "longer than a header",
                        (false, true) => "text, no longer than a header",
                        (false, false) => "no text",
                    };
                    let whose = if named.is_some() {
                        "named"
                    } else {
                        "released or none"
                    };
                    assert!(
                        gave || length == "no text",
                        "seed {seed}: {length} and no SEND"
                    );
                    note(length, whose);
                }
                _ => {}
            }
        }
    }
    println!("{tally:?}");
    for length in [
        "longer than a header",
        "text, no longer than a header",
        "no text",
    ] {
        for whose in ["named", "released or none"] {
            assert!(
                tally.contains_key(&format!("{length}, {whose}")),
                "no run reached: {length}, {whose}"
            );
        }
    }
}

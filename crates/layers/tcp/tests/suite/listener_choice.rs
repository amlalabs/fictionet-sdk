//! Which of two listeners on one port takes a SYN: the one bound to the
//! address the SYN names, whatever place it has, as in Linux
//! (`__inet_lookup_listener`, net/ipv4/inet_hashtables.c); RFC 9293 leaves it
//! open.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common;

use common::*;
use fictionet_layer_tcp::{Bound, Ends, State, Syns};

fn chosen(first: Bound, second: Bound) -> (State, State) {
    let mut b = made_rows(2, 4096, 77);
    b.listen(0, 80, first).unwrap();
    b.listen(1, 80, second).unwrap();
    let mut a = made(4096, 78);
    let ends = Ends {
        network: A_TO_B,
        local_port: 10000,
        remote_port: 80,
    };
    a.connect(0, ends, 1).unwrap();
    let syn = drain(&mut a, 1);
    let _ = b.take(&A_TO_B, &syn[0], Syns::Taken, 0, 1, 0);
    (b.rows[0].incarnation.state, b.rows[1].incarnation.state)
}

#[test]
fn a_listener_bound_to_the_address_is_chosen_over_an_earlier_wildcard() {
    let states = chosen(Bound::Any, Bound::V4(B));
    assert_eq!(states, (State::Listen, State::SynReceived));
}

#[test]
fn a_listener_bound_to_the_address_is_chosen_over_a_later_wildcard() {
    let states = chosen(Bound::V4(B), Bound::Any);
    assert_eq!(states, (State::SynReceived, State::Listen));
}

#[test]
fn a_wildcard_takes_what_a_listener_on_another_address_does_not() {
    let states = chosen(Bound::V4(B + 1), Bound::Any);
    assert_eq!(states, (State::Listen, State::SynReceived));
}

#[test]
fn of_two_wildcards_the_first_is_chosen() {
    let states = chosen(Bound::Any, Bound::Any);
    assert_eq!(states, (State::SynReceived, State::Listen));
}

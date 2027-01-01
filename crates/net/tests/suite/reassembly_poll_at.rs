//! A network that holds part of a datagram asks for a poll no later than the
//! deadline of the reassembly, also when the program asks after it has passed.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::Time;
use fictionet_net::phy::Medium;

use super::clone::{Port, fragment, host, udp};

#[test]
fn poll_at_comes_by_the_deadline_of_a_reassembly() {
    let mut port = Port::new(Medium::Ip);
    let mut net = host(&mut port, 2);
    let came = 100_000;
    net.poll(Time::from_millis(came), &mut port);
    assert_eq!(
        net.poll_at(Time::from_millis(came)),
        None,
        "no other work is due"
    );

    port.rx
        .push_back(fragment(Medium::Ip, &udp(&[9; 1000]), 0, 512));
    net.poll(Time::from_millis(came), &mut port);
    let deadline = came + net.reassembly_timeout().as_millis() as u64;
    for asked in [came, came + 1, deadline - 1, deadline] {
        let due = net.poll_at(Time::from_millis(asked));
        assert!(
            due.is_some_and(|at| at <= Time::from_millis(deadline)),
            "asked at {asked}, due by {deadline}: {due:?}"
        );
    }
    for asked in [deadline + 1, deadline + 60_000] {
        let now = Time::from_millis(asked);
        assert_eq!(net.poll_at(now), Some(now), "past the deadline {deadline}");
    }
}

//! The random runs ask that a socket is told of its own datagrams only.

use fictionet_difftest::dst::withdrawn_route::{Visitor, WithdrawnRoute, judge};
use fictionet_difftest::ours;
use fictionet_difftest::scenarios::subject_host;

use super::planted::{Fault, Planted, Sound};

/// Tells no socket anything.
struct Silent;

impl Fault for Silent {
    fn blames(&mut self, _: usize, _: Option<u64>) -> Option<u64> {
        Some(0)
    }
}

/// Tells the next socket what one was to hear.
struct Astray(Option<usize>);

impl Fault for Astray {
    fn blames(&mut self, socket: usize, errors: Option<u64>) -> Option<u64> {
        if errors? > 0 {
            self.0 = Some(socket);
        }
        Some(self.0.take_if(|whose| *whose != socket).map_or(0, |_| 1))
    }
}

/// Tells the first error only.
struct Once(bool);

impl Fault for Once {
    fn blames(&mut self, _: usize, errors: Option<u64>) -> Option<u64> {
        let errors = errors?;
        let is_later = errors > 0 && std::mem::replace(&mut self.0, true);
        Some(if is_later { 0 } else { errors })
    }
}

/// Sends by a route that went.
struct Stubborn;

impl Fault for Stubborn {
    fn gives_up_routes(&self) -> bool {
        false
    }
}

/// One datagram, and a socket that stays.
const ONE: Visitor = Visitor {
    from: 1,
    stays: None,
    datagrams: 1,
};

/// The rule that Fictionet with `fault` breaks, for each family. The route
/// goes after `sender` queued a datagram, is back for its third, and goes
/// again. The device has room. The other sockets are a second visitor that
/// sends nothing and `busy` that send to neighbors.
fn found<F: Fault>(
    busy: u8,
    sender: Visitor,
    asks_late: bool,
    fault: impl Fn() -> F,
) -> [Option<&'static str>; 2] {
    [false, true].map(|v6| {
        let other = Visitor {
            datagrams: 0,
            ..ONE
        };
        let route = WithdrawnRoute {
            v6,
            known: 2,
            busy,
            asks: None,
            room: 100,
            gap_us: 1000,
            answer_us: 100,
            asks_late,
            visitors: vec![sender, other],
            turns: vec![1, 2, 3],
        };
        let mut host = Planted {
            stack: Box::new(ours::Host::new(&subject_host(1), 0)),
            fault: fault(),
        };
        judge(&route, &mut host).map(|found| found.rule)
    })
}

#[test]
fn an_error_that_its_socket_does_not_hear_or_another_does_is_found() {
    let silent = found(0, ONE, false, || Silent);
    assert_eq!(silent, [Some("send-error-untold"); 2]);
    for busy in [0, 1] {
        let astray = found(busy, ONE, false, || Astray(None));
        assert_eq!(astray, [Some("send-error-astray"); 2]);
        let sound = found(busy, ONE, false, || Sound);
        assert_eq!(sound, [None; 2], "control: no fault");
    }
}

#[test]
fn a_datagram_that_goes_by_a_withdrawn_route_is_found() {
    for late in [false, true] {
        let found = found(0, ONE, late, || Stubborn);
        assert_eq!(found, [Some("withdrawn-route-used"); 2]);
    }
}

#[test]
fn a_later_error_is_told_too() {
    // The one before poll 2, without a route, is refused at the call.
    let two = Visitor {
        datagrams: 3,
        ..ONE
    };
    // Asked only at the end, one error stands for both.
    for (late, expected) in [(false, Some("send-error-untold")), (true, None)] {
        assert_eq!(found(0, two, late, || Once(false)), [expected; 2]);
        assert_eq!(found(0, two, late, || Sound), [None; 2], "control");
    }
}

#[test]
fn a_socket_that_closes_is_told_before() {
    let leaves = Visitor {
        stays: Some(2),
        ..ONE
    };
    for late in [false, true] {
        let silent = found(0, leaves, late, || Silent);
        assert_eq!(silent, [Some("send-error-untold"); 2]);
        assert_eq!(found(0, leaves, late, || Sound), [None; 2], "control");
    }
}

/// 300065002806: a neighbor that answers late, while the host polls often.
#[test]
fn a_datagram_waits_for_a_late_answer() {
    for v6 in [false, true] {
        let route = WithdrawnRoute {
            v6,
            known: 2,
            busy: 0,
            asks: Some(0),
            room: 1,
            gap_us: 100,
            answer_us: 45_000,
            asks_late: false,
            visitors: vec![Visitor {
                stays: Some(2),
                ..ONE
            }],
            turns: vec![],
        };
        let mut host = ours::Host::new(&subject_host(1), 0);
        assert_eq!(judge(&route, &mut host).map(|found| found.rule), None);
    }
}

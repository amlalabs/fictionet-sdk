//! The end of a connection is told once: of the reports a name gets, one at
//! most says how its connection ended. Two hosts are driven through the calls
//! a stack makes, and what `pull` hands up is counted.

use std::collections::BTreeMap;

use crate::common::two_hosts::{Did, World, address};
use crate::common::{B_TO_A, F_ACK, F_RST, seq_of, text_at, with_flags};
use fictionet_core::Address;
use fictionet_interface_streams::tcp::{
    TcpBound, TcpHostAnswer, TcpHostCall, TcpName, TcpReport, TcpRowReport, TcpSetting, TcpState,
};

type Tally = BTreeMap<String, u64>;

const fn says_end(r: TcpReport) -> bool {
    match r {
        TcpReport::ClosedNormally
        | TcpReport::Aborted
        | TcpReport::Refused
        | TcpReport::Closing
        | TcpReport::UserTimeout => true,
        TcpReport::Icmp { .. }
        | TcpReport::ExcessiveRetransmission
        | TcpReport::Urgent { .. }
        | TcpReport::Abandoned { .. } => false,
    }
}

/// The names of a host whose end was told.
#[derive(Default)]
struct Told(Vec<TcpName>);

impl Told {
    fn hear(&mut self, r: TcpRowReport, tally: &mut Tally) {
        let kind = format!("{:?}", r.report);
        let kind = kind.split([' ', '{']).next().unwrap_or_default();
        *tally.entry(kind.to_owned()).or_default() += 1;
        if says_end(r.report) {
            assert!(!self.0.contains(&r.name), "{r:?}: a second end");
            if self.0.iter().any(|n| n.row == r.name.row) {
                *tally
                    .entry("the end of a place used again".to_owned())
                    .or_default() += 1;
            }
            self.0.push(r.name);
        }
    }
}

/// Both hosts send until neither has anything to say.
fn talk(w: &mut World) {
    let mut said = true;
    while said {
        said = false;
        for h in 0..2 {
            while let Some(s) = w.send_one(h) {
                said = true;
                w.arrive(1 - h, &s);
            }
        }
    }
}

const PORTS: [u16; 2] = [1000, 80];

fn open(h: usize) -> TcpHostCall {
    TcpHostCall::OpenActive {
        row: 0,
        local_address: Address::v4(address(h)),
        local_port: PORTS[h],
        remote_address: Address::v4(address(1 - h)),
        remote_port: PORTS[1 - h],
    }
}

const fn listen(row: usize, local_port: u16) -> TcpHostCall {
    TcpHostCall::OpenPassive {
        row,
        local_port,
        bound: TcpBound::Any,
    }
}

fn named(answer: TcpHostAnswer) -> TcpName {
    match answer {
        TcpHostAnswer::Named(name) => name,
        other => panic!("an OPEN: {other:?}"),
    }
}

/// Host 0 closed a connection to host 1 first and is in TIME-WAIT. Gives its name there.
fn in_time_wait() -> (World, TcpName) {
    let mut w = World::new(1);
    let there = named(w.call(1, listen(0, PORTS[1])));
    let here = named(w.call(0, open(0)));
    talk(&mut w);
    for (h, name) in [(0, here), (1, there)] {
        assert_eq!(w.call(h, TcpHostCall::Close { name }), TcpHostAnswer::Taken);
        talk(&mut w);
    }
    assert_eq!(w.hosts[0].row_state(0), Some(TcpState::TimeWait));
    (w, here)
}

/// RFC 9293 section 3.6, MUST-12: the user is told whether the connection "closed normally or was aborted". In
/// TIME-WAIT both FINs are acknowledged, so a reset ends it as the 2 MSL timeout does.
#[test]
fn a_reset_in_time_wait_tells_of_a_normal_close() {
    let (mut w, name) = in_time_wait();
    let fin = w.sent[1].clone().unwrap();
    let after_fin = text_at(&B_TO_A, &fin, seq_of(&fin) + 1, b"");
    w.arrive(0, &with_flags(&B_TO_A, &after_fin, F_RST, F_ACK));
    assert_eq!(w.hosts[0].row_state(0), None);
    let report = TcpReport::ClosedNormally;
    assert_eq!(w.pull_report(0), Some(TcpRowReport { name, report }));
    assert_eq!(w.pull_report(0), None);
}

/// The host 0 is in TIME-WAIT, and its peer opens the same connection from
/// the other side: a listener takes it, and each name tells its own end.
fn time_wait_handed_off(tally: &mut Tally) {
    let (mut w, here) = in_time_wait();
    let next = named(w.call(0, listen(1, PORTS[0])));
    w.now += 1_000;
    assert!(w.pull_report(1).is_some_and(|r| says_end(r.report)));
    assert!(w.hosts[1].settle(0));
    let there = named(w.call(1, open(1)));
    talk(&mut w);
    assert_eq!(w.hosts[0].row_state(0), None);
    assert_eq!(w.hosts[0].row_state(1), Some(TcpState::Established));
    assert_eq!(
        w.call(1, TcpHostCall::Abort { name: there }),
        TcpHostAnswer::Taken
    );
    talk(&mut w);
    let mut told = Told::default();
    while let Some(r) = w.pull_report(0) {
        told.hear(r, tally);
    }
    told.0.sort_by_key(|n| n.row);
    assert_eq!(told.0, [here, next]);
    *tally
        .entry("TIME-WAIT handed to a listener".to_owned())
        .or_default() += 1;
}

const ARMS: [&str; 11] = [
    "ClosedNormally",
    "Aborted",
    "Refused",
    "Closing",
    "UserTimeout",
    "Icmp",
    "ExcessiveRetransmission",
    "Urgent",
    "Abandoned",
    "the end of a place used again",
    "TIME-WAIT handed to a listener",
];

#[test]
fn an_end_is_told_once() {
    let mut tally = Tally::new();
    for seed in 1..=1500 {
        let mut w = World::new(seed);
        let mut told = [Told::default(), Told::default()];
        for _ in 0..1500 {
            let (h, _, did) = w.step();
            match did {
                Did::Pulled(Some(r)) => told[h].hear(r, &mut tally),
                Did::Called(TcpHostCall::OpenActive { .. }, TcpHostAnswer::Named(name))
                    if w.below(3) == 0 =>
                {
                    let setting = TcpSetting::UserTimeoutMs(2_000);
                    let _ = w.call(h, TcpHostCall::Set { name, setting });
                }
                _ => {}
            }
            // Asked more than once, a host that owes nothing says nothing.
            if w.below(16) == 0 {
                while let Some(r) = w.pull_report(h) {
                    told[h].hear(r, &mut tally);
                }
                assert_eq!(w.pull_report(h), None);
            }
        }
    }
    time_wait_handed_off(&mut tally);
    for (what, n) in &tally {
        println!("{n:>8} {what}");
    }
    for arm in ARMS {
        assert!(tally.contains_key(arm), "no run reached {arm:?}");
    }
}

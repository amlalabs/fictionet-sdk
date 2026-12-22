//! The end of a connection is told once: of the reports a name gets, one at
//! most says how its connection ended. Two hosts are driven through the calls
//! a stack makes, and what `pull` hands up is counted.

use std::collections::BTreeMap;

use crate::common::two_hosts::{Did, World, address};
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

/// The host 0 is in TIME-WAIT, and its peer opens the same connection from
/// the other side: a listener takes it, and each name tells its own end.
fn time_wait_handed_off(tally: &mut Tally) {
    let mut w = World::new(1);
    let ports = [1000, 80];
    let open = |h: usize| TcpHostCall::OpenActive {
        row: 0,
        local_address: Address::v4(address(h)),
        local_port: ports[h],
        remote_address: Address::v4(address(1 - h)),
        remote_port: ports[1 - h],
    };
    let named = |answer| match answer {
        TcpHostAnswer::Named(name) => name,
        other => panic!("an OPEN: {other:?}"),
    };
    let listen = |row: usize, local_port: u16| TcpHostCall::OpenPassive {
        row,
        local_port,
        bound: TcpBound::Any,
    };
    let there = named(w.call(1, listen(0, ports[1])));
    let here = named(w.call(0, open(0)));
    talk(&mut w);
    assert_eq!(
        w.call(0, TcpHostCall::Close { name: here }),
        TcpHostAnswer::Taken
    );
    talk(&mut w);
    assert_eq!(
        w.call(1, TcpHostCall::Close { name: there }),
        TcpHostAnswer::Taken
    );
    talk(&mut w);
    assert_eq!(w.hosts[0].row_state(0), Some(TcpState::TimeWait));
    let next = named(w.call(0, listen(1, ports[0])));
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

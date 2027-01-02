//! A host that treats the other stations on its link wrongly is found.

use std::collections::{BTreeMap, BTreeSet};

use fictionet_difftest::ours;
use fictionet_difftest::stack::HostConfig;
use fictionet_difftest::stations::run_one;

use super::planted::{Fault, Planted, Sound};

const UDP: u8 = 17;
const ICMP6: u8 = 58;
const SOLICITATION: u8 = 135;
const ADVERTISEMENT: u8 = 136;

/// Whether `frame` has an IPv6 packet of `protocol`, and the type of its message.
fn v6(frame: &[u8], protocol: u8) -> Option<u8> {
    (frame[12..14] == [0x86, 0xdd] && frame[20] == protocol).then(|| frame[54])
}

/// Drops what it sends of this kind.
struct Silent(fn(&[u8]) -> bool);

impl Fault for Silent {
    fn says(&mut self, sent: &mut Vec<Vec<u8>>) {
        sent.retain(|frame| !self.0(frame));
    }
}

/// Does not hear messages of this kind.
struct Deaf(fn(&[u8]) -> bool);

impl Fault for Deaf {
    fn hears(&mut self, frame: &mut Vec<u8>) {
        if self.0(frame) {
            frame.truncate(14);
        }
    }
}

/// Asks twice for each address.
struct Impatient;

impl Fault for Impatient {
    fn says(&mut self, sent: &mut Vec<Vec<u8>>) {
        let asks = |f: &&Vec<u8>| f[12..14] == [8, 6] || v6(f, ICMP6) == Some(SOLICITATION);
        let again: Vec<_> = sent.iter().filter(asks).cloned().collect();
        sent.extend(again);
    }
}

/// Does not see that a router marked a fragment.
struct Blind;

impl Fault for Blind {
    fn hears(&mut self, frame: &mut Vec<u8>) {
        if frame[12..14] == [0x86, 0xdd] {
            frame[15] &= 0xcf;
        }
    }
}

/// Tells its program no error.
struct Discreet;

impl Fault for Discreet {
    fn blames(&mut self, _: usize, _: Option<u64>) -> Option<u64> {
        Some(0)
    }
}

/// Waits for the fragments of an IPv6 packet for ever.
#[derive(Default)]
struct Patient(BTreeMap<Vec<u8>, BTreeMap<u16, Vec<u8>>>);

impl Fault for Patient {
    fn hears(&mut self, frame: &mut Vec<u8>) {
        if frame[12..14] != [0x86, 0xdd] || frame[20] != 44 {
            return;
        }
        let field = u16::from_be_bytes([frame[56], frame[57]]);
        let pieces = self.0.entry(frame[58..62].to_vec()).or_default();
        pieces.insert(field, frame.split_off(62));
        let whole: Vec<u8> = pieces.values().flatten().copied().collect();
        // The last one has no other after it, and begins where the others end.
        let last = (pieces.iter().next_back()).filter(|(field, _)| *field & 1 == 0);
        if last.is_none_or(|(at, piece)| usize::from(*at) + piece.len() != whole.len()) {
            frame.truncate(14);
            return;
        }
        frame[20] = frame[54];
        frame[18..20].copy_from_slice(&(whole.len() as u16).to_be_bytes());
        frame.truncate(54);
        frame.extend(whole);
    }
}

/// Begins to look for an address one request late.
#[derive(Default)]
struct Late(BTreeSet<Vec<u8>>);

impl Fault for Late {
    fn says(&mut self, sent: &mut Vec<Vec<u8>>) {
        sent.retain(|f| v6(f, ICMP6) != Some(SOLICITATION) || !self.0.insert(f[62..78].to_vec()));
    }
}

/// The rules broken in the run of `seed`, and those of its notes, each by its
/// name.
fn found<F: Fault + 'static>(seed: u64, fault: F) -> [BTreeSet<String>; 2] {
    let fault = std::cell::Cell::new(Some(fault));
    let make = |host: &HostConfig| -> Box<dyn fictionet_difftest::stack::Stack> {
        let stack = Box::new(ours::Host::new(host, 0));
        let fault = fault.take().expect("one host");
        Box::new(Planted { stack, fault })
    };
    let (_, judged) = run_one(seed, &make);
    let name = |line: &String| line.split(':').next().unwrap_or_default().to_owned();
    [&judged.broken, &judged.noted].map(|lines| lines.iter().map(name).collect())
}

/// Some run has `rule` broken only with `fault`, or has it in its notes where no
/// `must` says it.
fn check<F: Fault + 'static>(must: bool, rule: &str, fault: impl Fn() -> F) {
    let has =
        |[broken, noted]: [BTreeSet<String>; 2]| if must { broken } else { noted }.contains(rule);
    let is_found = (1..=60).any(|seed| !has(found(seed, Sound)) && has(found(seed, fault())));
    assert!(is_found, "{rule}");
}

#[test]
fn what_no_must_forbids_is_noted() {
    let must = false;
    check(must, "address-never-assigned", || {
        Silent(|f| v6(f, ICMP6) == Some(ADVERTISEMENT))
    });
    check(must, "waits-for-others", Late::default);
    check(must, "asks-too-often", || Impatient);
    check(must, "datagram-never-sent", || {
        Silent(|f| f[12..14] == [8, 0] && f[23] == UDP)
    });
    check(must, "no-echo-reply", || {
        Silent(|f| f[12..14] == [8, 0] && f[23] == 1 && f[34] == 0)
    });
}

#[test]
fn each_fault_is_found_by_its_rule() {
    let must = true;
    // It says that it has the address, and answers no Echo Request.
    check(must, "address-never-assigned", || {
        Silent(|f| v6(f, ICMP6) == Some(129))
    });
    check(must, "duplicate-assigned", || {
        Deaf(|f| v6(f, ICMP6) == Some(ADVERTISEMENT) && f[..2] == [0x33, 0x33])
    });
    check(must, "asks-too-often", || Impatient);
    check(must, "marks-of-a-mix", || Blind);
    check(must, "no-echo-reply", || {
        Silent(|f| v6(f, ICMP6) == Some(129) && f[53] != 9)
    });
    check(must, "datagram-never-sent", || {
        Silent(|f| v6(f, UDP).is_some())
    });
    check(must, "no-answer-untold", || Discreet);
    check(must, "kept-too-long", Patient::default);
    check(must, "no-time-exceeded", || {
        Silent(|f| f[12..14] == [8, 0] && f[23] == 1 && f[34] == 11)
    });
}

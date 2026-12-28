//! The receiving end of a closed window: it answers each probe with its
//! window, and an answer asks for none in return.

use fictionet_core::Address;
use fictionet_interface_streams::tcp::{TcpSetting, TcpState};
use fictionet_layer_tcp::{Memory, Tcp};

use crate::end::{End, Sent, Way, carry, carry_all, fixed};
use crate::heap::{Heap, made};

/// Octets of the reader's receive buffer.
const FULL: usize = 2048;

/// A sender on the heap and `reader`, connected at 1 without the Nagle
/// algorithm.
fn joined<M: Memory>(bytes: usize, reader: Tcp<M>, timestamps: bool) -> (End<Heap>, End<M>) {
    let mut b = End::listens(reader, 1);
    let (local, peer) = (Address::V4([10, 0, 0, 1]), Address::V4([10, 0, 0, 2]));
    let mut a = End::connects(made(bytes, 77), 1, local, peer);
    a.set(1, TcpSetting::Timestamps(timestamps));
    b.set(1, TcpSetting::Timestamps(timestamps));
    a.set(1, TcpSetting::Nagle(false));
    carry_all(&mut a, &mut b, 1);
    (a, b)
}

/// Carries segments each millisecond from 2 on until `full`. The time after.
fn fill<M: Memory>(
    a: &mut End<Heap>,
    b: &mut End<M>,
    full: fn(&End<Heap>, &End<M>) -> bool,
) -> u64 {
    let mut now = 2;
    while !full(a, b) {
        carry_all(a, b, now);
        now += 1;
        assert!(now < 60_000, "the reader's buffer never fills");
    }
    now
}

/// The reader in ESTABLISHED, FIN-WAIT-1 (its FIN lost) or FIN-WAIT-2, its
/// receive buffer full, answers each probe with its window: closed until its
/// user reads. The window update of that read is lost, and the answer to the
/// next probe opens the window: all text and the FIN arrive.
fn answers<M: Memory>(reader: Tcp<M>, timestamps: bool, state: TcpState) {
    let (mut a, mut b) = joined(8192, reader, timestamps);
    let text: Vec<u8> = (0..FULL + 700).map(|i| i as u8).collect();
    a.send(&text);
    let mut now = fill(&mut a, &mut b, |_, b| b.unread() == FULL);
    a.close(now);
    now += 300;
    if state != TcpState::Established {
        b.close(now);
    }
    let lost = |s: &Sent| state == TcpState::FinWait1 && s.is_fin();
    carry(&mut a, &mut b, now, &mut |way, s| {
        way == Way::ToA && lost(s)
    });
    assert_eq!(b.state(), Some(state));
    let mut una = None;
    let mut read = Vec::new();
    for k in 0..4 {
        now = a.wake();
        let probe = a.sends(now);
        assert_eq!(probe.len(), 1, "probe {k}");
        // The reader's own timers first: only a FIN sent again, lost too.
        assert!(b.sends(now).iter().all(lost));
        b.takes(now, &probe[0]);
        let answers = b.sends(now);
        let answer = answers.last().expect("an answer");
        assert_eq!(*una.get_or_insert(answer.ack), answer.ack);
        assert!(probe[0].is_probe(answer.ack), "{:?}", probe[0]);
        assert_eq!(answer.window == 0, k < 3, "{state:?} {timestamps}");
        for s in &answers {
            a.takes(now, s);
        }
        if k < 3 {
            assert!(a.sends(now).is_empty(), "the window is closed");
        }
        if k == 2 {
            read.extend(b.read());
            assert_eq!(read.len(), FULL);
            assert!(!b.sends(now + 1).is_empty(), "the window update, lost");
        }
    }
    let mut end = 0;
    carry(&mut a, &mut b, now, &mut |way, s| {
        if way == Way::ToA {
            end = s.ack;
        }
        false
    });
    read.extend(b.read());
    assert_eq!(read, text, "{state:?} {timestamps}");
    let una = una.expect("four answers");
    assert_eq!(end.wrapping_sub(una), 701, "the text and the FIN");
}

#[test]
fn a_full_receiver_answers_each_probe_with_its_window() {
    for timestamps in [false, true] {
        for state in [
            TcpState::Established,
            TcpState::FinWait1,
            TcpState::FinWait2,
        ] {
            answers(made(FULL, 78), timestamps, state);
            answers(fixed::<FULL, 8>(9), timestamps, state);
        }
    }
}

/// Both windows closed with text waiting on both sides: each end's probes
/// are answered, and an answer asks for none in return. The window updates
/// of both reads are lost, and the next probes find the windows open.
#[test]
fn two_full_ends_probe_each_other() {
    let (mut a, mut b) = joined(FULL, made(FULL, 78), false);
    b.set(1, TcpSetting::Nagle(false));
    for h in [&mut a, &mut b] {
        h.send(&[7; FULL]);
    }
    let mut now = fill(&mut a, &mut b, |a, b| {
        a.unread() == FULL && b.unread() == FULL
    });
    for h in [&mut a, &mut b] {
        h.send(&[8; 500]);
    }
    now += 300;
    carry_all(&mut a, &mut b, now);
    // Ten minutes: every segment is a probe or its one answer.
    let (mut probes, mut answers) = (0, 0);
    while now < 600_000 {
        now = a.wake().min(b.wake());
        for count in [&mut probes, &mut answers] {
            let (to_b, to_a) = (a.sends(now), b.sends(now));
            *count += to_b.len() + to_a.len();
            for s in &to_b {
                b.takes(now, s);
            }
            for s in &to_a {
                a.takes(now, s);
            }
        }
        assert!(a.sends(now).is_empty() && b.sends(now).is_empty());
    }
    assert_eq!(probes, answers);
    assert!((20..=40).contains(&probes), "{probes} in ten minutes");
    for h in [&mut a, &mut b] {
        assert_eq!(h.read().len(), FULL);
        assert!(!h.sends(now + 1).is_empty(), "the window update, lost");
    }
    now = a.wake().min(b.wake());
    carry_all(&mut a, &mut b, now);
    now = a.wake().max(b.wake()).min(now + 400);
    carry_all(&mut a, &mut b, now);
    for h in [&a, &b] {
        assert_eq!(h.unread(), 500);
        assert_eq!(h.state(), Some(TcpState::Established));
    }
}

/// The reader answers at most one empty segment before its window each half
/// second. A probe that comes too soon after another gets no answer; the
/// next probe gets one.
#[test]
fn a_probe_without_an_answer_for_pacing_is_followed_by_one_with() {
    let (mut a, mut b) = joined(8192, made(FULL, 78), false);
    a.send(&[7; FULL + 500]);
    let _ = fill(&mut a, &mut b, |_, b| b.unread() == FULL);
    let mut now = 0;
    let mut last: Option<Sent> = None;
    for answered in [true, false, true] {
        now = a.wake();
        let probe = a.sends(now);
        assert_eq!(probe.len(), 1);
        if !answered {
            // The last probe again, late, and its answer lost.
            b.takes(now - 1, last.as_ref().expect("a probe before"));
            assert_eq!(b.sends(now - 1).len(), 1);
        }
        b.takes(now, &probe[0]);
        let answers = b.sends(now);
        assert_eq!(answers.len(), usize::from(answered), "at {now}");
        for s in &answers {
            a.takes(now, s);
        }
        if last.is_none() {
            assert!(a.sends(now).is_empty(), "the window is closed");
        }
        if !answered {
            assert_eq!(b.read().len(), FULL);
            assert_eq!(b.sends(now + 1).len(), 1, "the update, lost");
        }
        last = probe.into_iter().next();
    }
    carry_all(&mut a, &mut b, now);
    carry_all(&mut a, &mut b, now + 400);
    assert_eq!(b.unread(), 500);
}

/// The reader never reads: the sender probes for hours, the second wait at
/// least twice the first (SHLD-30), and the connection stays open while its
/// probes are answered (MUST-37).
#[test]
fn a_reader_that_never_reads_keeps_the_connection() {
    let (mut a, mut b) = joined(8192, made(FULL, 78), false);
    a.send(&[1; 8192]);
    let mut now = fill(&mut a, &mut b, |_, b| b.unread() == FULL);
    let mut probes = Vec::new();
    while now < 4 * 3_600_000 {
        carry(&mut a, &mut b, now, &mut |way, _| {
            if way == Way::ToB {
                probes.push(now);
            }
            false
        });
        let next = a.wake().min(b.wake());
        assert!(next > now, "asks to be called at {now} again");
        now = next;
    }
    assert_eq!(a.state(), Some(TcpState::Established));
    assert!(probes.len() > 10);
    let first = [probes[1] - probes[0], probes[2] - probes[1]];
    assert!(first[1] >= 2 * first[0], "{probes:?}");
}

/// The reader's own text and its acknowledgment go while its window is
/// closed and probed.
#[test]
fn text_of_a_full_reader_is_acknowledged() {
    let (mut a, mut b) = joined(8192, made(FULL, 78), false);
    a.send(&[1; FULL + 100]);
    let _ = fill(&mut a, &mut b, |_, b| b.unread() == FULL);
    let mut now = 0;
    for _ in 0..3 {
        now = a.wake();
        carry_all(&mut a, &mut b, now);
    }
    b.send(&[3; 100]);
    carry_all(&mut a, &mut b, now + 1);
    carry_all(&mut a, &mut b, now + 300);
    assert_eq!(a.unread(), 100);
    assert_eq!(b.queued(), 0);
}

//! Text or a FIN waits behind the closed window of a slow reader: when the
//! reader reads, all of it goes at once, however long the window was closed.
//! Linux clears the probe's backoff when the window opens (`tcp_ack_probe`).

use fictionet_core::Address;
use fictionet_interface_streams::tcp::TcpState;
use fictionet_layer_tcp::{Memory, Tcp, runs_for};

use crate::end::{End, Way, carry, carry_all, fixed};
use crate::heap::made;

const BYTES: usize = 8192;
const RUNS: usize = runs_for(BYTES);

/// What waits behind the closed window, and for how long.
#[derive(Clone, Copy, Debug)]
struct Case {
    v6: bool,
    /// Octets of text.
    left: usize,
    /// Whether a FIN waits behind the text.
    close: bool,
    /// How long the window stays closed.
    wait: u64,
    /// How many of the sender's first segments are lost after it opens.
    lost: usize,
}

/// A sender and its slow reader.
struct Pair<M: Memory> {
    sender: End<M>,
    reader: End<M>,
    now: u64,
}

impl<M: Memory> Pair<M> {
    /// The reader's buffer is full and `case` waits at the sender.
    fn full(sender: Tcp<M>, reader: Tcp<M>, case: Case) -> Self {
        let address = |last| {
            if case.v6 {
                Address::V6([0xfd, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, last])
            } else {
                Address::V4([10, 0, 0, last])
            }
        };
        let mut p = Self {
            reader: End::listens(reader, 1),
            sender: End::connects(sender, 1, address(1), address(2)),
            now: 1,
        };
        carry_all(&mut p.sender, &mut p.reader, 1);
        assert_eq!(p.sender.state(), Some(TcpState::Established));
        p.sender.send(&[1; BYTES]);
        while p.reader.unread() < BYTES {
            p.until(p.now + 300);
        }
        p.sender.send(&vec![2; case.left]);
        if case.close {
            p.sender.close(p.now);
        }
        carry_all(&mut p.sender, &mut p.reader, p.now);
        p
    }

    fn until(&mut self, end: u64) {
        while self.now < end {
            carry_all(&mut self.sender, &mut self.reader, self.now);
            let next = self.sender.wake().min(self.reader.wake());
            self.now = next.max(self.now + 1).min(end);
        }
        carry_all(&mut self.sender, &mut self.reader, self.now);
    }

    /// The reader takes everything. How long until the peer has acknowledged
    /// the text and the FIN, and the octets of text sent for it.
    fn read(&mut self, case: Case) -> (u64, usize) {
        let from = self.now;
        let (mut lost, mut text) = (case.lost, 0);
        assert_eq!(self.reader.read().len(), BYTES);
        loop {
            carry(
                &mut self.sender,
                &mut self.reader,
                self.now,
                &mut |way, s| {
                    if way == Way::ToA {
                        return false;
                    }
                    text += s.text;
                    let gone = lost > 0;
                    lost = lost.saturating_sub(1);
                    gone
                },
            );
            let fin = !case.close || self.sender.state() == Some(TcpState::FinWait2);
            if self.sender.queued() == 0 && fin {
                return (self.now - from, text);
            }
            let next = self.sender.wake().min(self.reader.wake());
            assert_ne!(next, u64::MAX, "nothing wakes the pair");
            self.now = next.max(self.now + 1);
        }
    }
}

/// How long `case` took on the heap and in fixed memory, and the octets of
/// text sent.
fn run(case: Case) -> [(u64, usize); 2] {
    fn one<M: Memory>(sender: Tcp<M>, reader: Tcp<M>, case: Case) -> (u64, usize) {
        let mut p = Pair::full(sender, reader, case);
        p.until(p.now + case.wait);
        p.read(case)
    }
    [
        one(made(BYTES, 3), made(BYTES, 4), case),
        one(fixed::<BYTES, RUNS>(3), fixed::<BYTES, RUNS>(4), case),
    ]
}

/// Each case over both families, with a short, a middling and long waits.
fn each(left: &[usize], close: bool, lost: usize, check: fn(Case, u64, usize)) {
    for v6 in [false, true] {
        for &left in left {
            for wait in [500, 5_000, 60_000, 400_000] {
                let case = Case {
                    v6,
                    left,
                    close,
                    wait,
                    lost,
                };
                for (waited, text) in run(case) {
                    check(case, waited, text);
                }
            }
        }
    }
}

#[test]
fn text_goes_at_once_and_once_when_the_window_opens_after_a_probe() {
    each(
        &[1, 101, 1_000, 2_000, 6_000],
        false,
        0,
        |case, waited, text| {
            assert_eq!((waited, text), (0, case.left), "{case:?}");
        },
    );
}

#[test]
fn a_fin_behind_a_closed_window_goes_at_once_when_it_opens() {
    each(&[0, 101], true, 0, |case, waited, text| {
        assert_eq!((waited, text), (0, case.left), "{case:?}");
    });
}

/// The window update arrives in the millisecond of the next probe, before
/// the host is asked for it: the text goes, and the host does not ask to be
/// called at that millisecond again.
#[test]
fn a_window_that_opens_as_the_probe_is_due_leaves_no_timer_behind() {
    let case = Case {
        v6: false,
        left: 6_000,
        close: false,
        wait: 600_000,
        lost: 0,
    };
    let mut p = Pair::full(made(BYTES, 3), made(BYTES, 4), case);
    p.until(case.wait);
    let now = p.sender.wake();
    assert_eq!(p.reader.read().len(), BYTES);
    for update in p.reader.sends(now) {
        p.sender.takes(now, &update);
    }
    carry_all(&mut p.sender, &mut p.reader, now);
    assert_eq!(p.reader.unread(), case.left);
    assert!(p.sender.wake() > now);
}

#[test]
fn a_loss_as_the_window_opens_waits_one_rto_without_the_probes_backoff() {
    each(&[101, 1_000, 6_000], false, 1, |case, waited, _| {
        assert!(waited <= 1_000, "{case:?}: {waited} ms");
    });
}

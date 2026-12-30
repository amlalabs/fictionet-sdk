//! A closed window after a millisecond in which as much text went as its
//! timestamps allow (RFC 7323 section 5.4). More text waits for the next
//! millisecond, but the first probe of a closed window waits one
//! retransmission timeout (RFC 9293 section 3.8.6.1, SHLD-29).

use fictionet_interface_streams::tcp::TcpSetting;
use fictionet_proto_tcp::tcp::flags::ACK;

use crate::peer::{Open, Peer, Says};

/// How many octets of text may go in one millisecond.
const BUDGET: usize = (1 << 31) - 1;
/// The millisecond in which they go.
const NOW: u64 = 10;

/// All of the budget but `left` octets went and was acknowledged. The host
/// and SND.UNA.
fn spent_but(left: usize) -> (Peer, u32) {
    let bytes = 1 << 22;
    let (mut p, mut una) = Peer::open(Open {
        bytes,
        timestamps: true,
        mss: 1460,
        scale: Some(14),
        ..Open::default()
    });
    p.tells(NOW, una, 1024);
    p.hears_nothing(NOW);
    let text = vec![7; bytes];
    let mut rest = BUDGET - left;
    while rest > 0 {
        let size = rest.min(bytes);
        p.end.send(&text[..size]);
        while p.end.queued() > 0 {
            una = p.hears(NOW).last().expect("text").end();
            p.tells(NOW, una, 1024);
        }
        rest -= size;
    }
    (p, una)
}

/// The probes of a window that closed at [`NOW`] go one RTO later and on.
fn is_probed_one_rto_later(p: &mut Peer, una: u32) {
    p.hears_nothing(NOW);
    let expected = [1000, 2000, 4000].map(|wait| NOW + wait);
    assert_eq!(p.times(una, 3, true), (expected.to_vec(), None));
}

/// Text waits for the acknowledgment of a short segment (Nagle) and for the
/// next millisecond. The window closes, and then the short segment is
/// acknowledged.
#[test]
fn a_flight_that_ends_in_a_closed_window_is_probed_one_rto_later() {
    let (mut p, una) = spent_but(1000);
    p.end.send(&[7; 500]);
    assert_eq!(p.hears_one(NOW).text, 500);
    p.end.set(NOW, TcpSetting::Nagle(true));
    p.end.send(&[7; 50]);
    p.hears_nothing(NOW);
    p.tells(NOW, una, 0);
    p.hears_nothing(NOW);
    let una = una.wrapping_add(500);
    p.tells(NOW, una, 0);
    is_probed_one_rto_later(&mut p, una);
}

/// Text is written into a closed window in the millisecond that has no
/// budget left.
#[test]
fn text_written_into_a_closed_window_is_probed_one_rto_later() {
    let (mut p, una) = spent_but(0);
    p.tells(NOW, una, 0);
    p.end.send(&[7; 50]);
    is_probed_one_rto_later(&mut p, una);
}

/// The octets of a window that fills the peer's window field with one.
const ONE: usize = 1 << 14;

/// A segment older than the last window update acknowledges all, in the
/// millisecond that has no budget left. SND.WND stays as it was (RFC 9293
/// section 3.10.7.4) and lets `waits` more octets go, one window at most, which
/// wait for the next millisecond. The host and SND.UNA.
fn left_room(waits: usize) -> (Peer, u32) {
    let (mut p, una) = spent_but(ONE);
    let newer = Says {
        ahead: 10,
        flags: ACK,
        ack: una,
        window: 1,
        text: &[1],
    };
    p.says(NOW, newer);
    assert_eq!(p.hears_one(NOW).text, 0);
    p.end.send(&[7; ONE]);
    let una = p.hears(NOW).last().expect("text").end();
    p.tells(NOW, una, 1);
    p.end.send(&vec![7; waits]);
    p.hears_nothing(NOW);
    (p, una)
}

/// A segment newer than any before acknowledges all and closes the window.
fn closes(p: &mut Peer, now: u64, una: u32) {
    let newest = Says {
        ahead: 11,
        flags: ACK,
        ack: una,
        window: 0,
        text: &[1],
    };
    p.says(now, newest);
    let answer = p.hears_one(now);
    assert_eq!((answer.seq, answer.text), (una, 0));
}

#[test]
fn text_that_an_older_segment_leaves_room_for_goes_in_the_next_millisecond() {
    let (mut p, una) = left_room(1000);
    let sent = p.hears_one(NOW + 1);
    assert_eq!((sent.seq, sent.text), (una, 1000));
}

/// The peer takes that room back before the text went. The probes count from
/// the time the window closed, not from the millisecond the text waited for.
#[test]
fn room_that_is_taken_back_is_probed_one_rto_after_the_window_closed() {
    let (mut p, una) = left_room(1000);
    closes(&mut p, NOW + 80, una);
    let (at, _) = p.times(una, 3, false);
    assert_eq!(at, [1000, 2000, 4000].map(|wait| NOW + wait));
}

/// That text is put off below and goes later. The next closed window is probed
/// one retransmission timeout after it closed: the wait for a millisecond left
/// no probe owed.
#[test]
fn text_that_went_leaves_no_probe_owed() {
    let (mut p, una) = left_room(1000);
    p.end.puts_off(NOW + 68);
    p.end.unblocks();
    let went = NOW + 69;
    let sent = p.hears_one(went);
    assert_eq!((sent.seq, sent.text), (una, 1000));
    p.end.send(&vec![7; 2 * ONE]);
    let una = p.hears(went).last().expect("text").end();
    closes(&mut p, went + 5, una);
    let (at, _) = p.times(una, 1, false);
    assert_eq!(at, [went + 5 + 1000]);
}

/// Text waits for the next millisecond, and the acknowledgment that goes
/// without it is put off below. In that millisecond the device takes nothing:
/// the text has waited to go since then, and so its retransmission timer runs
/// from there (RFC 6298 section 5.1).
#[test]
fn text_beside_an_ack_put_off_is_timed_from_the_next_millisecond() {
    let (mut p, una) = spent_but(0);
    p.end.send(&[7; 50]);
    let text = Says {
        ahead: 0,
        flags: ACK,
        ack: una,
        window: 1024,
        text: &[1],
    };
    p.says(NOW, text);
    p.end.puts_off(NOW);
    p.end.finds_no_room(NOW + 1);
    p.end.puts_off(NOW + 100);
    assert_eq!(p.end.wake(), NOW + 1 + 1000);
}

/// Text waited for the next millisecond, and in that one and those after it the
/// layer below puts it off. The host does not ask to be called in every one of
/// them: the retransmission timer runs for the text, from the first time it was
/// put off (RFC 6298 section 5.1).
#[test]
fn text_put_off_after_its_wait_asks_for_the_retransmission_timer() {
    let (mut p, _) = spent_but(0);
    p.end.send(&[7; 50]);
    p.hears_nothing(NOW);
    for late in 1..5 {
        p.end.puts_off(NOW + late);
        assert_eq!(p.end.wake(), NOW + 1 + 1000, "put off {late} ms later");
    }
    p.end.unblocks();
    assert_eq!(p.hears_one(NOW + 5).text, 50);
}

/// Text waits for the next millisecond, and STATUS comes at a later one. The
/// device then takes nothing, and the time given is an earlier one. The host's
/// clock doesn't go back: the text may go, and its retransmission timer runs
/// from the host's time (RFC 6298 section 5.1). It runs out a second later,
/// and the next wait is twice as long.
#[test]
fn text_is_timed_from_the_hosts_time_when_an_earlier_one_is_given() {
    let (mut p, _) = spent_but(0);
    p.end.send(&[7; 50]);
    p.hears_nothing(NOW);
    p.end.is_asked_for_status(NOW + 5);
    p.end.finds_no_room(NOW);
    let timeout = NOW + 5 + 1000;
    p.end.finds_no_room(timeout);
    assert_eq!(p.hears_one(timeout).text, 50);
    assert_eq!(p.end.wake(), timeout + 2000);
}

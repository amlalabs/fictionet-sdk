//! An older segment acknowledges all that is outstanding: the window it
//! leaves is closed, while SND.WND stays as it was (RFC 9293 section
//! 3.10.7.4), so text still goes up to the highest right edge the peer
//! offered. The user timeout of that text runs from the time it went,
//! whatever the empty probes before it met.

use fictionet_interface_streams::tcp::{TcpReport, TcpSetting};
use fictionet_proto_tcp::tcp::flags::ACK;

use crate::peer::{Open, Peer, Says};

/// The peer took 100 octets. Its window of 100 octets came first, in a later
/// segment, and leaves room for no more than `room` octets.
fn acknowledged_by_an_older_segment(room: u16) -> (Peer, u32) {
    let (mut p, first) = Peer::open(Open {
        window: 100,
        ..Open::default()
    });
    p.end.send(&[7; 100]);
    assert_eq!(p.hears_one(10).text, 100);
    let una = first.wrapping_add(100);
    for (ahead, ack, window) in [(10, first, 100), (0, una, room)] {
        let says = Says {
            ahead,
            flags: ACK,
            ack,
            window,
            text: &[1],
        };
        p.says(20, says);
        assert_eq!(p.hears_one(20).text, 0);
    }
    (p, una)
}

/// A probe is answered by a segment that offers room for the text. The text
/// goes, and nothing answers it.
#[test]
fn the_answer_to_a_probe_does_not_answer_the_text_after_it() {
    let (mut p, una) = acknowledged_by_an_older_segment(0);
    p.end.send(&[8; 10]);
    assert_eq!(p.times(una, 1, false), (vec![1020], None));
    let offers = Says {
        ahead: 1,
        flags: ACK,
        ack: una,
        window: 100,
        text: &[],
    };
    p.says(1030, offers);
    assert_eq!(p.hears_one(1030).text, 10);
    p.end.set(1030, TcpSetting::UserTimeoutMs(500));
    assert_eq!(p.times(una, 100, false), (vec![], Some(1530)));
}

/// The peer answers text that went again into its closed window, and then
/// acknowledges it. Nothing answers the text that goes after it.
#[test]
fn the_answer_to_older_text_does_not_answer_the_text_after_it() {
    let (mut p, first) = Peer::open(Open::default());
    p.end.send(&[7; 300]);
    assert_eq!(p.hears_one(10).text, 300);
    let mut now = 20;
    for (ahead, taken, window) in [
        (30, 0, 200),
        (20, 200, 5000),
        (10, 200, 5000),
        (0, 300, 5000),
    ] {
        if ahead == 10 {
            now = p.end.wake();
            assert_eq!(p.hears_one(now).text, 1);
        }
        let says = Says {
            ahead,
            flags: ACK,
            ack: first.wrapping_add(taken),
            window,
            text: &[1],
        };
        p.says(now, says);
        assert!(p.hears(now).iter().all(|sent| sent.text == 0));
    }
    let una = first.wrapping_add(300);
    p.end.send(&[8; 10]);
    let sent = p.hears_one(now);
    assert_eq!((sent.seq, sent.text), (una, 10));
    p.end.set(now, TcpSetting::UserTimeoutMs(500));
    assert_eq!(p.times(una, 100, false), (vec![], Some(now + 500)));
}

/// A probe has no answer. The next one is too large for the layer below, and
/// the smaller segments that follow from it may go at once.
#[test]
fn the_text_after_a_probe_starts_its_own_wait() {
    let (mut p, una) = acknowledged_by_an_older_segment(5000);
    p.end.send(&[8; 1000]);
    assert_eq!(p.times(una, 1, false), (vec![1020], None));
    p.end.is_too_large(2020, 100);
    let text = p.hears(2020);
    assert_eq!((text[0].seq, text[0].text), (una, 80));
    p.end.set(2020, TcpSetting::UserTimeoutMs(1500));
    let (_, ended) = p.times(una, 100, false);
    assert_eq!(ended, Some(3520));
}

/// The peer answers a probe with its window still closed, or not at all. The
/// next segment is too large for the layer below, which then has no route for
/// the smaller one. R2 ends the connection (section 3.8.3): it counts from the
/// text that waits for a route, or from the probe without an answer.
#[test]
fn text_without_a_route_after_a_probe_ends_at_r2() {
    for (answered, ends) in [(true, 17_020), (false, 11_020)] {
        let (mut p, una) = acknowledged_by_an_older_segment(5000);
        p.end.send(&[8; 1000]);
        assert_eq!(p.times(una, 1, false), (vec![1020], None));
        if answered {
            let closed = Says {
                ahead: 1,
                flags: ACK,
                ack: una,
                window: 0,
                text: &[],
            };
            p.says(1030, closed);
            p.hears_nothing(1030);
        }
        let mut now = p.end.wake();
        p.end.is_too_large(now, 100);
        p.end.set(now, TcpSetting::R2Ms(10_000));
        while p.end.has_no_route(now) {
            now = p.end.wake();
            assert!(now < 100_000, "R2 is long over");
            p.end.unblocks();
        }
        assert_eq!((now, p.end.state()), (ends, None));
        let told = p.end.reports(now);
        assert_eq!(
            told,
            [TcpReport::ExcessiveRetransmission, TcpReport::Aborted]
        );
    }
}

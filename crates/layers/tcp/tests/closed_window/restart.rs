//! The probes of a closed window and the congestion window.

use fictionet_interface_streams::tcp::TcpSetting;

use crate::peer::{MSS, Open, Peer};

/// A host whose congestion window has grown past eight segments, all of its
/// text acknowledged; SND.UNA and the time.
fn grown() -> (Peer, u32, u64) {
    let (mut p, mut una) = Peer::open(Open::default());
    p.end.set(1, TcpSetting::Cubic(false));
    let mut now = 10;
    p.end.send(&[7; 30 * MSS as usize]);
    while p.end.queued() > 0 {
        let sent = p.hears(now);
        now += 10;
        for s in sent {
            una = s.end();
            p.tells(now, una, 32_768);
        }
    }
    p.hears_nothing(now);
    (p, una, now)
}

/// How many segments go at once when a window closed for `probes` probes
/// opens, and how many once those are acknowledged.
fn bursts(probes: usize) -> [usize; 2] {
    let (mut p, una, mut now) = grown();
    p.tells(now, una, 0);
    p.end.send(&[7; 20 * MSS as usize]);
    p.hears_nothing(now);
    if probes > 0 {
        let (at, _) = p.times(una, probes, false);
        now = at[probes - 1];
    }
    p.tells(now + 1, una, 32_768);
    let first = p.hears(now + 1);
    for s in &first {
        p.tells(now + 11, s.end(), 32_768);
    }
    [first.len(), p.hears(now + 11).len()]
}

/// A probe is empty, so it neither restarts nor cuts the congestion window,
/// and it is no send of data: the window opens more than an RTO after the
/// last text, though right after a probe, and the text goes in the restart
/// window of four segments (RFC 5681 section 4.1). Nothing was lost, so the
/// slow start threshold stays where it was and the window doubles again.
#[test]
fn text_after_probes_goes_in_the_restart_window() {
    assert!(bursts(0)[0] > 8);
    assert_eq!(bursts(2), [4, 8]);
}

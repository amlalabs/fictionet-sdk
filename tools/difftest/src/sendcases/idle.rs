//! A connection that is idle for longer than its timestamps can count.

use super::{Case, OPEN, OnLinux, Open, RECEIVE, Remote, SEND, Script, Send, Tcp, bulk, fill_to};

/// 25 days (µs): a clock of 1 ms is past 2^31 by then, so the peer's next
/// timestamp looks older than its last.
const IDLE_US: i64 = 25 * 24 * 3600 * 1_000_000;

/// Lets the idle time pass; gives the harness's time after it, in its timestamps' ms.
fn idle(r: &mut Remote<'_>) -> u32 {
    let over = r.now() + IDLE_US;
    while r.now() < over {
        r.wait(over - r.now());
    }
    (over / 1000) as u32
}

/// `segment` echoes a timestamp of the minute after `over`: "the sender MUST echo a
/// recently received `TSval`" (RFC 7323 3.2), and one from before the idle days is not
/// recent. RFC 7323 5.5 says how a host comes to keep the new one.
fn echoes(segment: Option<&Tcp>, over: u32) -> Result<(), String> {
    match segment.and_then(|t| t.options.timestamps) {
        Some((_, echo)) if echo.wrapping_sub(over) < 60_000 => Ok(()),
        other => Err(format!("{other:?}, and no echo of the minute after {over}")),
    }
}

/// One octet, 25 idle days, one more octet, and its ACK.
///
/// RFC 7323 5.5 requires "a mechanism to "invalidate" the TS.Recent value
/// when a connection is idle for more than 24 days". A host without it drops
/// every ACK and the peer's FIN, and the connection does not end.
fn octet_after_idle(r: &mut Remote<'_>) -> Result<(), String> {
    fill_to(r, 1, u64::from(RECEIVE.window), 1_000);
    let over = idle(r);
    // Time for one resend: the host may have to ask for the peer's Ethernet
    // address again.
    bulk(r, &RECEIVE, 10_000)?;
    echoes(r.log.last().map(|(_, t)| t), over)
}

/// Three octets, 25 idle days before the second and the third, from a peer that pads
/// its timestamps at their end. The ACK of the second comes while the host has nothing
/// to send, and the third echoes that ACK's timestamp. Receivers "MUST be prepared to
/// process options even if they do not begin on a word boundary" (RFC 9293 3.2,
/// MUST-64).
fn padded_last(r: &mut Remote<'_>) -> Result<(), String> {
    r.pads_before = 0;
    fill_to(r, 1, u64::from(RECEIVE.window), 1_000);
    let over = idle(r);
    // The host asks for the peer's Ethernet address first.
    r.wait(100_000);
    r.ack(RECEIVE.window);
    idle(r);
    bulk(r, &RECEIVE, 10_000)?;
    let third = r
        .log
        .iter()
        .find(|(_, t)| !t.payload.is_empty() && r.off(t.seq) == 2);
    echoes(third.map(|(_, t)| t), over)
}

pub(super) fn cases(case: impl Fn(&'static str, Script) -> Case) -> Vec<Case> {
    let idle = |name, total, script| Case {
        open: Open { ts: true, ..OPEN },
        send: Send {
            total,
            chunk: 1,
            every_us: IDLE_US,
            ..SEND
        },
        // Its clock is the real one.
        linux: OnLinux::Never,
        ..case(name, script)
    };
    vec![
        idle("snd-idle-25-days-ts", 2, octet_after_idle),
        idle("snd-idle-25-days-ts-padded-last", 3, padded_last),
    ]
}

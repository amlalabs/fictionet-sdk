//! A connection that is idle for longer than its timestamps can count.

use super::{Case, OPEN, OnLinux, Open, RECEIVE, Remote, SEND, Script, Send, bulk, fill_to};

/// 25 days (µs): a clock of 1 ms is past 2^31 by then, so the peer's next
/// timestamp looks older than its last.
const IDLE_US: i64 = 25 * 24 * 3600 * 1_000_000;

/// One octet, 25 idle days, one more octet, and its ACK.
///
/// RFC 7323 5.5 requires "a mechanism to "invalidate" the TS.Recent value
/// when a connection is idle for more than 24 days". A host without it drops
/// every ACK and the peer's FIN, and the connection does not end.
fn octet_after_idle(r: &mut Remote<'_>) -> Result<(), String> {
    fill_to(r, 1, u64::from(RECEIVE.window), 1_000);
    let over = r.now() + IDLE_US;
    while r.now() < over {
        r.wait(over - r.now());
    }
    // Time for one resend: the host may have to ask for the peer's Ethernet
    // address again.
    bulk(r, &RECEIVE, 10_000)
}

pub(super) fn cases(case: impl Fn(&'static str, Script) -> Case) -> Vec<Case> {
    vec![Case {
        open: Open { ts: true, ..OPEN },
        send: Send {
            total: 2,
            chunk: 1,
            every_us: IDLE_US,
            ..SEND
        },
        // Its clock is the real one.
        linux: OnLinux::Never,
        ..case("snd-idle-25-days-ts", octet_after_idle)
    }]
}

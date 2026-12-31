//! Each channel's own window (RFC 4254 sections 5 and 5.2).

use crate::support::*;

/// The window of the harness's servers.
const WINDOW: usize = 64;

fn data(e: &mut Engine, id: u32, octets: &[u8]) {
    process(
        e,
        Msg::ChannelData {
            recipient: id,
            data: b(octets),
        },
    );
}

/// RFC 4254 section 5: "Channels are flow-controlled." A client fills the
/// window of a channel that isn't read, one octet in each packet; another
/// channel goes on.
#[test]
fn a_channel_that_is_not_read_holds_up_no_other() {
    let mut e = connected();
    let unread = channel(&mut e, 17, 64, 32);
    let other = channel(&mut e, 18, 64, 32);
    for _ in 0..WINDOW {
        data(&mut e, unread, b"x");
    }
    request(&mut e, other, true, ChanReq::Shell);
    let asked = |n: &Notice<Buf>| matches!(n, Notice::Request { id, .. } if *id == other);
    assert!(notices(&mut e).iter().any(asked));
}

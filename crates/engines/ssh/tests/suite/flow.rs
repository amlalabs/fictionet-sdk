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

/// The window that the packets in `out` give the client on channel 17.
fn given(out: &[Msg<Buf, u64>]) -> Vec<u32> {
    let bytes = |m: &Msg<Buf, u64>| match m {
        Msg::ChannelWindowAdjust {
            recipient: 17,
            bytes,
        } => Some(*bytes),
        _ => None,
    };
    out.iter().filter_map(bytes).collect()
}

/// The client gets back what was read, once that is half of the window.
#[test]
fn reading_gives_the_window_back() {
    let mut e = connected();
    let id = channel(&mut e, 17, 64, 32);
    data(&mut e, id, &[1; 32]);
    data(&mut e, id, &[2; 32]);
    assert!(given(&messages(&mut e)).is_empty());
    assert_eq!(e.recv(id, &mut [0; 31]), Ok(31));
    assert!(given(&messages(&mut e)).is_empty());
    assert_eq!(e.recv(id, &mut [0; 1]), Ok(1));
    assert_eq!(given(&messages(&mut e)), [32]);
    data(&mut e, id, &[3; 32]);
    assert_eq!(read(&mut e, id), [[2; 32], [3; 32]].concat());
    assert_eq!(given(&messages(&mut e)), [64]);
}

/// A large window comes back after four of the largest packets, long before
/// half of it is used.
#[test]
fn a_large_window_comes_back_in_small_parts() {
    let mut s = server();
    s.set = |b| b.window_bytes(4096);
    let mut e = s.connected();
    let id = channel(&mut e, 17, 64, 32);
    for part in 1..=4 {
        data(&mut e, id, &[0; 32]);
        read(&mut e, id);
        let expected: &[u32] = if part == 4 { &[128] } else { &[] };
        assert_eq!(given(&messages(&mut e)), expected);
    }
}

#[test]
fn a_window_of_one_octet_carries_data() {
    let mut s = server();
    s.set = |b| b.window_bytes(1);
    let mut e = s.connected();
    let id = channel(&mut e, 17, 64, 32);
    for octet in 0..5 {
        data(&mut e, id, &[octet]);
        assert_eq!(read(&mut e, id), [octet]);
        assert_eq!(given(&messages(&mut e)), [1]);
    }
}

/// RFC 4254 section 5.3: after EOF the client sends no data, so it gets no
/// window.
#[test]
fn a_client_that_ended_its_data_gets_no_window() {
    let mut e = connected();
    let id = channel(&mut e, 17, 64, 32);
    data(&mut e, id, &[1; 32]);
    process(&mut e, Msg::ChannelEof { recipient: id });
    assert_eq!(read(&mut e, id), [1; 32]);
    assert!(given(&messages(&mut e)).is_empty());
}

/// RFC 4254 section 5.2: extended data uses the same window. The program never
/// sees a client's, and the client gets its window back.
#[test]
fn extended_data_is_dropped_and_its_window_given_back() {
    let mut e = connected();
    let id = channel(&mut e, 17, 64, 32);
    process(
        &mut e,
        Msg::ChannelExtendedData {
            recipient: id,
            code: 1,
            data: b(&[1; 32]),
        },
    );
    assert_eq!(given(&messages(&mut e)), [32]);
    assert!(notices(&mut e).is_empty());
    data(&mut e, id, b"data");
    assert_eq!(read(&mut e, id), b"data");
}

/// One notice for each time that a channel has something to read again, and one
/// for its end.
#[test]
fn a_notice_tells_when_there_is_something_to_read() {
    let mut e = connected();
    let id = channel(&mut e, 17, 64, 32);
    let told = |e: &mut Engine| {
        let notices = notices(e);
        let ours =
            |n: &Notice<Buf>| matches!(n, Notice::Readable { id: channel } if *channel == id);
        assert!(notices.iter().all(ours));
        notices.len()
    };
    assert_eq!(e.recv(id, &mut [0; 8]), Ok(0));
    data(&mut e, id, b"");
    assert_eq!(told(&mut e), 0);
    data(&mut e, id, b"ab");
    data(&mut e, id, b"cd");
    assert_eq!(told(&mut e), 1);
    data(&mut e, id, b"ef");
    assert_eq!(told(&mut e), 0);
    assert_eq!(read(&mut e, id), b"abcdef");
    // Read before its notice was taken: that one stays the only one.
    data(&mut e, id, b"gh");
    assert_eq!(read(&mut e, id), b"gh");
    data(&mut e, id, b"ij");
    process(&mut e, Msg::ChannelEof { recipient: id });
    assert_eq!(told(&mut e), 1);
    assert_eq!(read(&mut e, id), b"ij");
    assert_eq!(e.recv(id, &mut [0; 8]), Err(RecvError::Finished));
    process(&mut e, Msg::ChannelClose { recipient: id });
    assert_eq!(told(&mut e), 1);
}

/// What came before the end can still be read, and the number is free only then.
#[test]
fn unread_data_outlives_the_channel() {
    let mut e = connected();
    let id = channel(&mut e, 17, 64, 32);
    data(&mut e, id, b"last");
    process(&mut e, Msg::ChannelClose { recipient: id });
    messages(&mut e);
    assert_eq!(
        state(&e, id),
        ChannelState {
            unread: 4,
            send_room: 0,
            started: false,
            client_ended: false,
            client_closed: true,
            closed: true,
        }
    );
    let retire = |e: &mut Engine| e.take_above(e.now(), Command::Retire { id });
    assert!(matches!(retire(&mut e), Err(TakeError::Disabled)));
    assert_eq!(read(&mut e, id), b"last");
    assert!(retire(&mut e).is_ok());
    assert_eq!(e.recv(id, &mut [0; 8]), Err(RecvError::UnknownChannel));
}

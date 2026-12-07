//! A SEND that takes no octets leaves the connection as it was: it owes no
//! segment it did not owe before, so the host's wake does not move. An
//! application that calls SEND on every wake while its send buffer is full
//! must not make the host ask to run again at once.

use fictionet_interface_streams::tcp::{TcpError, TcpHostAnswer, TcpHostCall, TcpName};

use crate::common::{Host, Opts, drain, pair, row_send};

fn name(h: &Host) -> TcpName {
    TcpName {
        row: 0,
        generation: h.rows[0].generation,
    }
}

/// Fills `h`'s send buffer and pulls what may go now; the peer never
/// answers, so the text stays in the buffer until acknowledged.
fn filled(h: &mut Host, now: u64) {
    let room = h.rows[0].send_buffer.room();
    assert_eq!(row_send(h, 0, &vec![7; room]), Ok(room));
    let sent = drain(h, now);
    assert!(!sent.is_empty(), "the first flight goes");
    assert_eq!(h.rows[0].send_buffer.room(), 0, "the buffer is full");
    assert!(!h.rows[0].owes, "the pull left nothing owed");
}

#[test]
fn a_send_into_a_full_buffer_owes_nothing() {
    let (mut a, _b) = pair(Opts::PLAIN, 31);
    filled(&mut a, 2);
    let wake = a.earliest();
    assert!(wake > 2, "the host rests until a timer");
    for _ in 0..3 {
        assert_eq!(row_send(&mut a, 0, b"more"), Ok(0));
        assert!(!a.rows[0].owes);
        assert_eq!(a.earliest(), wake);
        assert_eq!(drain(&mut a, 2), Vec::<Vec<u8>>::new());
    }
}

#[test]
fn an_empty_send_and_a_send_past_room_owe_nothing() {
    let (mut a, _b) = pair(Opts::PLAIN, 32);
    let n = name(&a);
    let wake = a.earliest();
    assert_eq!(row_send(&mut a, 0, &[]), Ok(0));
    assert!(!a.rows[0].owes);
    assert_eq!(
        a.host_call(
            2,
            TcpHostCall::SendWritten {
                name: n,
                count: 0,
                urgent: false,
            },
        ),
        TcpHostAnswer::Taken
    );
    assert!(!a.rows[0].owes);
    assert_eq!(a.earliest(), wake);
    filled(&mut a, 2);
    let wake = a.earliest();
    assert_eq!(
        a.host_call(
            2,
            TcpHostCall::SendWritten {
                name: n,
                count: 5,
                urgent: false,
            },
        ),
        TcpHostAnswer::Refused(TcpError::InsufficientResources)
    );
    assert!(!a.rows[0].owes, "a send past the room holds nothing");
    assert_eq!(a.earliest(), wake);
}

#[test]
fn a_host_send_of_no_octets_owes_nothing() {
    let (mut a, _b) = pair(Opts::PLAIN, 33);
    let n = name(&a);
    let wake = a.earliest();
    let send = TcpHostCall::SendWritten {
        name: n,
        count: 0,
        urgent: false,
    };
    assert_eq!(a.host_call(2, send), TcpHostAnswer::Taken);
    assert!(!a.rows[0].owes);
    assert_eq!(a.earliest(), wake);
    filled(&mut a, 2);
    let wake = a.earliest();
    for _ in 0..3 {
        assert_eq!(a.host_call(2, send), TcpHostAnswer::Taken);
        assert!(!a.rows[0].owes);
        assert_eq!(a.earliest(), wake);
    }
}

#[test]
fn an_urgent_send_of_no_octets_owes_only_when_it_moves_the_mark() {
    let (mut a, _b) = pair(Opts::PLAIN, 34);
    let n = name(&a);
    let room = a.rows[0].send_buffer.room();
    assert_eq!(row_send(&mut a, 0, &vec![7; room]), Ok(room));
    let urgent = TcpHostCall::SendWritten {
        name: n,
        count: 0,
        urgent: true,
    };
    // The mark moves to the end of the held text: a segment is owed.
    assert_eq!(a.host_call(2, urgent), TcpHostAnswer::Taken);
    assert!(a.rows[0].owes);
    assert!(a.rows[0].incarnation.send_cold.urgent_active);
    let mark = a.rows[0].incarnation.send_cold.urgent;
    assert_ne!(drain(&mut a, 2), Vec::<Vec<u8>>::new());
    assert!(!a.rows[0].owes);
    let wake = a.earliest();
    // The same call again leaves the mark where it is: nothing new.
    for _ in 0..3 {
        assert_eq!(a.host_call(2, urgent), TcpHostAnswer::Taken);
        assert!(!a.rows[0].owes);
        assert_eq!(a.rows[0].incarnation.send_cold.urgent, mark);
        assert_eq!(a.earliest(), wake);
    }
}

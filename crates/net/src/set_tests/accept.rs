//! The stack's accept on a listener's row whose connection ended before the
//! accept: a row with octets still to read is handed over, and a row that
//! timed out with nothing to read listens again.

use fictionet_stack::sockets::{AcceptError, Listening, RecvError, TcpHandle};

use super::rows::{Port, net, settle};
use crate::OwnedNet;
use crate::socket::tcp::{State, TcpOptions};
use crate::socket::{Endpoint, LocalPort};
use crate::time::{Duration, Instant};
use fictionet_core::Address;

#[test]
fn a_closed_row_with_unread_octets_is_handed_over() {
    let (mut pa, mut pb) = (Port::default(), Port::default());
    let mut na = net(&mut pa, 1, [1; 32], 1, 0);
    let mut nb = net(&mut pb, 2, [2; 32], 2, 0);
    let (_, sb) = nb.split();
    let row = sb.add_tcp().unwrap();
    let options = sb.tcp().options(row).unwrap();
    let local = 80.into();
    sb.tcp_mut().listen(row, local).unwrap();
    let mut listener = Listening {
        row: Some(row),
        local,
        options,
    };
    let remote = Endpoint::new(Address::V4([10, 0, 0, 2]), 80);
    let client = na.connect(remote, LocalPort::Any).unwrap();
    settle((&mut na, &mut pa), (&mut nb, &mut pb), 1);
    assert_eq!(na.tcp_mut(&client).send(b"hello"), Ok(5));
    settle((&mut na, &mut pa), (&mut nb, &mut pb), 2);
    na.abort(client).unwrap();
    settle((&mut na, &mut pa), (&mut nb, &mut pb), 3);

    let (_, sb) = nb.split();
    assert_eq!(sb.tcp().status(row).unwrap().state, State::Closed);
    assert_eq!(sb.accept(&mut listener), Ok(Some(row)), "handed over");
    assert_eq!(sb.tcp().peek(row, 8), Ok(&b"hello"[..]));
    let fresh = listener.row.expect("listening on the second row");
    assert_ne!(fresh, row);
    assert_eq!(sb.tcp().status(fresh).unwrap().state, State::Listen);
}

#[test]
fn a_row_whose_idle_connection_timed_out_with_nothing_unread_listens_again() {
    let (mut pa, mut pb) = (Port::default(), Port::default());
    let mut na = net(&mut pa, 1, [1; 32], 1, 0);
    let mut nb = net(&mut pb, 2, [2; 32], 2, 0);
    let (_, sb) = nb.split();
    let row = sb.add_tcp().unwrap();
    let options = TcpOptions::new().keep_alive(Some(Duration::from_millis(1000)));
    sb.tcp_mut().set_options(row, &options).unwrap();
    let local = 80.into();
    sb.tcp_mut().listen(row, local).unwrap();
    let mut listener = Listening {
        row: Some(row),
        local,
        options,
    };
    let remote = Endpoint::new(Address::V4([10, 0, 0, 2]), 80);
    let _client = na.connect(remote, LocalPort::Any).unwrap();
    settle((&mut na, &mut pa), (&mut nb, &mut pb), 1);
    // The link goes down: no keep-alive is answered.
    let mut ms = 1;
    loop {
        ms += 250;
        nb.poll(Instant::from_millis(ms), &mut pb);
        pb.tx.clear();
        let (_, sb) = nb.split();
        let state = sb.tcp().status(row).unwrap().state;
        if state == State::Closed {
            break;
        }
        assert!(ms < 600_000, "never timed out: {state:?}");
    }

    let (_, sb) = nb.split();
    assert_eq!(sb.tcp().peek(row, 1), Err(RecvError::TimedOut));
    assert_eq!(sb.accept(&mut listener), Ok(None), "nothing handed over");
    assert_eq!(listener.row, Some(row), "the same row");
    assert_eq!(sb.tcp().status(row).unwrap().state, State::Listen);
}

/// What each read of the stack's socket `row` answers: `recv_slice`,
/// `peek_slice`, `peek` (how many octets) and `readable`.
fn reads(n: &mut OwnedNet, row: TcpHandle) -> [Result<usize, RecvError>; 4] {
    let (_, set) = n.split();
    let mut tcp = set.tcp_mut();
    [
        tcp.by_ref().recv_slice(row, &mut [0; 4]),
        tcp.by_ref().peek_slice(row, &mut [0; 4]),
        tcp.peek(row, 4).map(<[u8]>::len),
        tcp.readable(row).map(<[u8]>::len),
    ]
}

#[test]
fn a_listeners_row_reads_once_a_handshake_began() {
    let (mut pa, mut pb) = (Port::default(), Port::default());
    let mut na = net(&mut pa, 1, [1; 32], 1, 0);
    let mut nb = net(&mut pb, 2, [2; 32], 1, 0);
    let (_, sb) = nb.split();
    let row = sb.add_tcp().unwrap();
    sb.tcp_mut().listen(row, 80.into()).unwrap();
    assert_eq!(sb.tcp().status(row).unwrap().state, State::Listen);
    assert_eq!(reads(&mut nb, row), [Err(RecvError::InvalidState); 4]);

    let remote = Endpoint::new(Address::V4([10, 0, 0, 2]), 80);
    let _client = na.connect(remote, LocalPort::Any).unwrap();
    na.poll(Instant::from_millis(1), &mut pa);
    pb.rx.append(&mut pa.tx);
    nb.poll(Instant::from_millis(1), &mut pb);
    let (_, sb) = nb.split();
    assert_eq!(sb.tcp().status(row).unwrap().state, State::SynReceived);
    // RFC 9293 section 3.10.3: "Queue for processing after entering
    // ESTABLISHED state."
    let waits = [Ok(0), Ok(0), Ok(0), Err(RecvError::WouldBlock)];
    assert_eq!(reads(&mut nb, row), waits);
}

/// Two rows, the first with the connection of a client.
fn connected(pb: &mut Port) -> (OwnedNet, Listening, TcpHandle) {
    let mut pa = Port::default();
    let mut na = net(&mut pa, 1, [1; 32], 1, 0);
    let mut nb = net(pb, 2, [2; 32], 2, 0);
    let (_, sb) = nb.split();
    let row = sb.add_tcp().unwrap();
    let options = sb.tcp().options(row).unwrap();
    let local = 80.into();
    sb.tcp_mut().listen(row, local).unwrap();
    let remote = Endpoint::new(Address::V4([10, 0, 0, 2]), 80);
    let _client = na.connect(remote, LocalPort::Any).unwrap();
    settle((&mut na, &mut pa), (&mut nb, pb), 1);
    let listener = Listening {
        row: Some(row),
        local,
        options,
    };
    (nb, listener, row)
}

#[test]
fn accept_refuses_port_zero_and_keeps_the_stream() {
    let mut pb = Port::default();
    let (mut nb, mut listener, row) = connected(&mut pb);
    let (_, sb) = nb.split();
    listener.local.port = 0;
    assert_eq!(sb.accept(&mut listener), Err(AcceptError::Unaddressable));
    assert_eq!(listener.row, Some(row));
    listener.local.port = 80;
    assert_eq!(sb.accept(&mut listener), Ok(Some(row)), "still there");
}

#[test]
fn accept_refuses_hop_limit_zero_and_keeps_the_stream() {
    let mut pb = Port::default();
    let (mut nb, mut listener, row) = connected(&mut pb);
    let (_, sb) = nb.split();
    listener.options = listener.options.hop_limit(Some(0));
    assert_eq!(sb.accept(&mut listener), Err(AcceptError::InvalidOption));
    assert_eq!(listener.row, Some(row));
}

#[test]
fn a_refused_accept_takes_no_socket() {
    let row_after = |refused: bool| {
        let mut port = Port::default();
        let mut n = net(&mut port, 2, [2; 32], 2, 0);
        let (_, set) = n.split();
        let first = set.add_tcp().unwrap();
        let mut listener = Listening {
            row: None,
            local: 0.into(),
            options: set.tcp().options(first).unwrap(),
        };
        if refused {
            assert_eq!(set.accept(&mut listener), Err(AcceptError::Unaddressable));
        }
        set.add_tcp().unwrap()
    };
    assert_eq!(row_after(true), row_after(false));
}

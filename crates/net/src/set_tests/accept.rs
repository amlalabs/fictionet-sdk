//! The stack's accept on a listener's row whose connection ended before the
//! accept: a row with octets still to read is handed over, and a row that
//! timed out with nothing to read listens again.

use fictionet_stack::sockets::{OpenError, RecvError, TcpHandle};

use super::rows::{FixedNet, Port, TCP, net, settle};
use crate::socket::LocalPort;
use crate::socket::tcp::{State, TcpOptions};
use crate::time::{Duration, Instant};
use fictionet_core::{Address, Endpoint};

#[test]
fn a_closed_row_with_unread_octets_is_handed_over() {
    let (mut pa, mut pb) = (Port::default(), Port::default());
    let mut na = net(&mut pa, 1, [1; 32], 1, 0);
    let mut nb = net(&mut pb, 2, [2; 32], 2, 0);
    let (_, sb) = nb.split();
    let mut listener = sb.listen(80.into(), 1, &TCP, &TcpOptions::new()).unwrap();
    let row = sb.tcp_at(0).unwrap();
    let remote = Endpoint::new(Address::V4([10, 0, 0, 2]), 80);
    let client = na
        .connect(remote, LocalPort::Any, TCP, TcpOptions::new())
        .unwrap();
    settle((&mut na, &mut pa), (&mut nb, &mut pb), 1);
    assert_eq!(na.tcp_mut(&client).send(b"hello"), Ok(5));
    settle((&mut na, &mut pa), (&mut nb, &mut pb), 2);
    na.abort(client).unwrap();
    settle((&mut na, &mut pa), (&mut nb, &mut pb), 3);

    let (_, sb) = nb.split();
    assert_eq!(sb.tcp().status(row).unwrap().state, State::Closed);
    assert_eq!(sb.accept(&mut listener), Ok(Some(row)), "handed over");
    assert_eq!(sb.tcp().peek(row, 8), Ok(&b"hello"[..]));
    let fresh = sb.tcp_at(1).expect("listening on the second row");
    assert_eq!(sb.tcp().status(fresh).unwrap().state, State::Listen);
}

#[test]
fn a_row_whose_idle_connection_timed_out_with_nothing_unread_listens_again() {
    let (mut pa, mut pb) = (Port::default(), Port::default());
    let mut na = net(&mut pa, 1, [1; 32], 1, 0);
    let mut nb = net(&mut pb, 2, [2; 32], 2, 0);
    let (_, sb) = nb.split();
    let options = TcpOptions::new().keep_alive(Some(Duration::from_millis(1000)));
    let mut listener = sb.listen(80.into(), 1, &TCP, &options).unwrap();
    let row = sb.tcp_at(0).unwrap();
    let remote = Endpoint::new(Address::V4([10, 0, 0, 2]), 80);
    let _client = na
        .connect(remote, LocalPort::Any, TCP, TcpOptions::new())
        .unwrap();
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
    assert_eq!(sb.tcp_at(1), None, "on the same row");
    assert_eq!(sb.tcp().status(row).unwrap().state, State::Listen);
}

/// What each read of the stack's socket `row` answers: `recv_slice`,
/// `peek_slice` and `peek` (how many octets).
fn reads(n: &mut FixedNet, row: TcpHandle) -> [Result<usize, RecvError>; 3] {
    let (_, set) = n.split();
    let mut tcp = set.tcp_mut();
    [
        tcp.by_ref().recv_slice(row, &mut [0; 4]),
        tcp.by_ref().peek_slice(row, &mut [0; 4]),
        tcp.peek(row, 4).map(<[u8]>::len),
    ]
}

#[test]
fn a_listeners_row_reads_once_a_handshake_began() {
    let (mut pa, mut pb) = (Port::default(), Port::default());
    let mut na = net(&mut pa, 1, [1; 32], 1, 0);
    let mut nb = net(&mut pb, 2, [2; 32], 1, 0);
    let (_, sb) = nb.split();
    let row = sb.add_tcp(&TCP).unwrap();
    sb.tcp_mut().listen(row, 80.into()).unwrap();
    assert_eq!(sb.tcp().status(row).unwrap().state, State::Listen);
    assert_eq!(reads(&mut nb, row), [Err(RecvError::InvalidState); 3]);

    let remote = Endpoint::new(Address::V4([10, 0, 0, 2]), 80);
    let _client = na
        .connect(remote, LocalPort::Any, TCP, TcpOptions::new())
        .unwrap();
    na.poll(Instant::from_millis(1), &mut pa);
    pb.rx.append(&mut pa.tx);
    nb.poll(Instant::from_millis(1), &mut pb);
    let (_, sb) = nb.split();
    assert_eq!(sb.tcp().status(row).unwrap().state, State::SynReceived);
    // RFC 9293 section 3.10.3: "Queue for processing after entering
    // ESTABLISHED state."
    assert_eq!(reads(&mut nb, row), [Err(RecvError::WouldBlock); 3]);
}

#[test]
fn a_refused_listen_takes_no_socket() {
    let mut port = Port::default();
    let mut n = net(&mut port, 2, [2; 32], 2, 0);
    let (_, set) = n.split();
    let large = TCP.send_bytes(usize::MAX);
    let (plain, zero) = (TcpOptions::new(), TcpOptions::new().hop_limit(Some(0)));
    for (port, backlog, buffers, options, why) in [
        (0, 1, TCP, plain, OpenError::Unaddressable),
        (80, 0, TCP, plain, OpenError::InvalidOption),
        (80, 1, large, plain, OpenError::InvalidOption),
        (80, 1, TCP, zero, OpenError::InvalidOption),
        (80, 3, TCP, plain, OpenError::Full),
    ] {
        let refused = set.listen(port.into(), backlog, &buffers, &options);
        assert_eq!(refused.err(), Some(why));
        assert_eq!([0, 1].map(|at| set.tcp_at(at)), [None, None]);
    }
    assert!(set.listen(80.into(), 2, &TCP, &plain).is_ok());
}

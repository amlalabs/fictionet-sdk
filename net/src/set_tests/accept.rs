//! The stack's accept on a listener's row whose connection ended before the
//! accept: a row with octets still to read is handed over, and a row that
//! timed out with nothing to read listens again.

use fictionet_stack::sockets::{Listening, TcpHandle};

use super::rows::{Port, net, settle};
use crate::OwnedNet;
use crate::socket::tcp::{RecvError, State};
use crate::time::{Duration, Instant};
use crate::wire::{IpAddress, IpEndpoint};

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
    let remote = IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), 80);
    let client = na.connect(remote, 0).unwrap();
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
    let mut options = sb.tcp().options(row).unwrap();
    options.keep_alive = Some(Duration::from_millis(1000));
    sb.tcp_mut().set_options(row, &options).unwrap();
    let local = 80.into();
    sb.tcp_mut().listen(row, local).unwrap();
    let mut listener = Listening {
        row: Some(row),
        local,
        options,
    };
    let remote = IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), 80);
    let _client = na.connect(remote, 0).unwrap();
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
    let tcp = set.tcp_mut();
    [
        tcp.recv_slice(row, &mut [0; 4]),
        tcp.peek_slice(row, &mut [0; 4]),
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

    let remote = IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), 80);
    let _client = na.connect(remote, 0).unwrap();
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

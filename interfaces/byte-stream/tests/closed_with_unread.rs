//! A byte stream over a TCP socket that is CLOSED with received octets
//! still unread, as net's socket is after both FINs: the octets and then a
//! normal end reach the stream's user (RFC 9293 section 3.10.4: a closed
//! connection's data already received is still delivered).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::collections::VecDeque;

use fictionet_interface_byte_stream::socket::{
    MakeBuffer, RecvOutcome, SendOutcome, SocketStream, TcpSocketFacade,
};
use fictionet_interface_byte_stream::{Control, Event, ReceiveEnd};

/// The socket: `rx` holds the octets the peer sent before its FIN. Our
/// FIN is acknowledged at once, so the state is CLOSED from `close` on
/// when `closes` is set; the octets stay readable, then the end.
struct Sock {
    rx: VecDeque<u8>,
    closes: bool,
    closed: bool,
}

impl TcpSocketFacade for Sock {
    fn recv_ready(&self) -> usize {
        self.rx.len()
    }
    fn recv_data(&mut self, buf: &mut [u8]) -> RecvOutcome {
        if self.rx.is_empty() {
            return RecvOutcome::Finished;
        }
        let n = buf.len().min(self.rx.len());
        if n == 0 {
            return RecvOutcome::Empty;
        }
        for slot in &mut buf[..n] {
            *slot = self.rx.pop_front().unwrap_or(0);
        }
        RecvOutcome::Data(n)
    }
    fn send_data(&mut self, _data: &[u8]) -> SendOutcome {
        SendOutcome::Closed
    }
    fn close(&mut self) {
        self.closed = self.closes;
    }
    fn abort(&mut self) {
        self.closed = true;
    }
    fn is_closed(&self) -> bool {
        self.closed
    }
}

struct Alloc;
impl MakeBuffer<Vec<u8>> for Alloc {
    fn alloc(&mut self, len: usize) -> Option<Vec<u8>> {
        Some(vec![0; len])
    }
}

/// What the stream's user saw.
#[derive(Debug, Default, PartialEq, Eq)]
struct Seen {
    data: Vec<u8>,
    ended: bool,
    failed: Option<u64>,
    write_finished: bool,
}

fn run(closes: bool) -> Seen {
    let mut stream: SocketStream<Vec<u8>, 1> = SocketStream::new(4, 4, 4).expect("limits");
    let mut sock = Sock {
        rx: (1..=12u8).collect(),
        closes,
        closed: false,
    };
    stream.control(Control::FinishWrite);
    let mut seen = Seen::default();
    for _ in 0..32 {
        stream.drive(&mut sock, &mut Alloc);
        while let Some(event) = stream.give() {
            match event {
                Event::Data { span } => seen.data.extend_from_slice(span.bytes()),
                Event::Ended(ReceiveEnd::Normal) => seen.ended = true,
                Event::Failed(f) => seen.failed = Some(f.code),
                Event::WriteFinished => seen.write_finished = true,
                _ => {}
            }
        }
    }
    seen
}

fn all() -> Seen {
    Seen {
        data: (1..=12u8).collect(),
        ended: true,
        failed: None,
        write_finished: true,
    }
}

/// Control: the socket stays out of CLOSED (TIME-WAIT, say).
#[test]
fn unread_octets_arrive_while_the_socket_is_not_closed() {
    assert_eq!(run(false), all());
}

/// The socket is CLOSED after a clean close in both directions, with 12
/// received octets unread; the stream takes 4 a drive.
#[test]
fn unread_octets_arrive_after_the_socket_closed_cleanly() {
    assert_eq!(run(true), all());
}

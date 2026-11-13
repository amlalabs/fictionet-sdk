use alloc::vec;

use super::*;
use crate::client::UnbufferedClientConnection;
use crate::conn::SideData;
use crate::server::{Accepted, AcceptedAlert, Acceptor, UnbufferedServerConnection};
use crate::unbuffered::{ConnectionState, UnbufferedStatus};
use alloc::boxed::Box;

#[derive(Fork)]
enum Server {
    Accepting(Box<Acceptor>),
    Accepted(Box<Accepted>),
    Connected(Box<UnbufferedServerConnection>),
}

#[derive(Fork)]
struct Run {
    client: UnbufferedClientConnection,
    server: Server,
    #[fork(share)]
    config: Arc<ServerConfig>,
    shared: RunState,
    to_client: Vec<u8>,
    to_server: Vec<u8>,
    client_out: Vec<u8>,
    server_out: Vec<u8>,
    client_sent: bool,
    server_sent: bool,
    client_closed: bool,
    server_closed: bool,
    turn: usize,
    finished: bool,
}

#[derive(Debug, PartialEq)]
enum Event {
    Encoded(Vec<u8>),
    Transmitted,
    Read(Vec<u8>),
    Wrote,
    Closed,
    PeerClosed,
    Finished,
    Blocked,
    HalfHello,
    Accepted,
    Answered,
}

fn step<Data: SideData>(
    status: UnbufferedStatus<'_, '_, Data>,
    output: &mut Vec<u8>,
    peer: &mut Vec<u8>,
    sent: &mut bool,
    closed: &mut bool,
) -> (Event, usize) {
    let UnbufferedStatus { discard, state } = status;
    let mut extra = 0;
    let event = match state.unwrap() {
        ConnectionState::EncodeTlsData(mut encode) => {
            let mut bytes = vec![0; encode.len()];
            encode.encode(&mut bytes).unwrap();
            output.extend_from_slice(&bytes);
            Event::Encoded(bytes)
        }
        ConnectionState::TransmitTlsData(transmit) => {
            peer.append(output);
            transmit.done();
            Event::Transmitted
        }
        ConnectionState::ReadTraffic(mut traffic) => {
            let record = traffic.next_record().unwrap().unwrap();
            extra = record.discard;
            Event::Read(traffic.payload(&record).to_vec())
        }
        ConnectionState::WriteTraffic(mut traffic) if !*sent => {
            let mut bytes = vec![0; traffic.encrypted_len(11)];
            let n = traffic.encrypt(b"hello world", &mut bytes).unwrap();
            peer.extend_from_slice(&bytes[..n]);
            *sent = true;
            Event::Wrote
        }
        ConnectionState::WriteTraffic(mut traffic) if !*closed => {
            let mut bytes = vec![0; traffic.close_notify_len()];
            let n = traffic.queue_close_notify(&mut bytes).unwrap();
            peer.extend_from_slice(&bytes[..n]);
            *closed = true;
            Event::Closed
        }
        ConnectionState::PeerClosed => Event::PeerClosed,
        ConnectionState::Closed => Event::Finished,
        ConnectionState::BlockedHandshake | ConnectionState::WriteTraffic(_) => Event::Blocked,
        state => panic!("unexpected state: {state:?}"),
    };
    (event, discard + extra)
}

impl Run {
    fn new(version: &'static SupportedProtocolVersion) -> Self {
        let (client, config) = configs(version);
        let mut shared = run_state(Sessions::Stored);
        Self {
            client: UnbufferedClientConnection::new(
                client,
                ServerName::try_from("testserver.com").unwrap(),
                &mut shared,
            )
            .unwrap(),
            server: Server::Accepting(Box::default()),
            config,
            shared,
            to_client: Vec::new(),
            to_server: Vec::new(),
            client_out: Vec::new(),
            server_out: Vec::new(),
            client_sent: false,
            server_sent: false,
            client_closed: false,
            server_closed: false,
            turn: 0,
            finished: false,
        }
    }

    fn step(&mut self) -> Event {
        let event = self.advance();
        self.finished = event == Event::Finished;
        event
    }

    fn advance(&mut self) -> Event {
        self.turn += 1;
        if self.turn % 2 == 1 {
            let (event, discard) = step(
                self.client
                    .process_tls_records(&mut self.to_client, &mut self.shared),
                &mut self.client_out,
                &mut self.to_server,
                &mut self.client_sent,
                &mut self.client_closed,
            );
            self.to_client.drain(..discard);
            return event;
        }
        match &mut self.server {
            Server::Accepting(_) if self.to_server.is_empty() => Event::Blocked,
            Server::Accepting(acceptor) => {
                let n = if self.turn == 4 {
                    self.to_server.len() / 2
                } else {
                    self.to_server.len()
                };
                let read = acceptor.read_tls(&mut &self.to_server[..n]).unwrap();
                self.to_server.drain(..read);
                match acceptor.accept(&mut self.shared).unwrap() {
                    Some(accepted) => {
                        self.server = Server::Accepted(Box::new(accepted));
                        Event::Accepted
                    }
                    None => Event::HalfHello,
                }
            }
            Server::Accepted(accepted) => {
                self.server = Server::Connected(Box::new(
                    accepted
                        .into_unbuffered(self.config.clone(), &mut self.shared)
                        .unwrap(),
                ));
                Event::Answered
            }
            Server::Connected(server) => {
                let (event, discard) = step(
                    server.process_tls_records(&mut self.to_server, &mut self.shared),
                    &mut self.server_out,
                    &mut self.to_client,
                    &mut self.server_sent,
                    &mut self.server_closed,
                );
                self.to_server.drain(..discard);
                event
            }
        }
    }

    fn finish(&mut self) -> Vec<Event> {
        let mut events = Vec::new();
        while self.turn < 200 {
            let previously_finished = self.finished;
            events.push(self.step());
            if previously_finished && self.finished {
                return events;
            }
        }
        panic!("conversation did not close: {events:?}");
    }
}

#[test]
fn acceptor_and_unbuffered_connections_fork_at_every_step() {
    for version in [&TLS12, &TLS13] {
        let mut run = Run::new(version);
        let straight = run.finish();
        assert!(straight.contains(&Event::HalfHello));
        assert!(straight.contains(&Event::Accepted));
        assert_eq!(
            straight
                .iter()
                .filter(|event| **event == Event::Read(b"hello world".to_vec()))
                .count(),
            2
        );
        for at in 0..straight.len() {
            let mut run = Run::new(version);
            for expected in &straight[..at] {
                assert_eq!(&run.step(), expected);
            }
            let mut fork = run.fork();
            assert_eq!(run.finish(), straight[at..]);
            assert_eq!(fork.finish(), straight[at..]);
        }
    }
}

#[test]
fn accepted_alert_forks_with_its_remaining_output() {
    let mut acceptor = Acceptor::default();
    // The record frames a ClientHello whose one-byte body cannot parse.
    let hello = [0x16, 0x03, 0x03, 0x00, 0x05, 0x01, 0x00, 0x00, 0x01, 0x00];
    assert_eq!(acceptor.read_tls(&mut &hello[..]).unwrap(), hello.len());
    assert!(acceptor.accept(&mut run_state(Sessions::Stored)).is_err());
    let mut alert: AcceptedAlert = acceptor.take_alert().unwrap();
    let mut first = [0; 1];
    assert_eq!(alert.write(&mut &mut first[..]).unwrap(), 1);
    let mut fork = alert.fork();
    let mut original = Vec::new();
    alert.write_all(&mut original).unwrap();
    assert!(alert.is_empty());
    assert!(!fork.is_empty());
    let mut copied = Vec::new();
    fork.write_all(&mut copied).unwrap();
    assert!(fork.is_empty());
    assert!(!original.is_empty());
    assert_eq!(original, copied);
}

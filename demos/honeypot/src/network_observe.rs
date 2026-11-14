//! Passive transport facts: what each packet's TCP header says, the DNS
//! questions clients ask, and the ClientHello that opens a TLS connection.
//! These describe wire behavior, not identity.
//!
//! The TCP streams come from the SDK's passive observer
//! ([`fictionet::stdlib::network::observer`]), which puts each incoming
//! direction back in order and offers it as one child. A connection to port
//! 53 gets a [`DnsOverTcp`] child; every other connection gets a
//! [`ClientHello`] child, which lets go at once of a stream that does not
//! start with a TLS handshake record.

use crate::observe::{Direction, Hex, Observation};
use fictionet::stdlib::layer::{
    self, Admit, Chain, Children, CommandOf, Driver, Env, EventOf, Layer, ObservedEvent,
    ObservedStream, PacketEvent, ScopeSource, Side, Termination, Top,
};
use fictionet::stdlib::network::ip::{self, protocol};
use fictionet::stdlib::network::observer;
use fictionet::stdlib::network::packet::{Ingress, ObservedIpPacket, Scope, Scopes};
use fictionet::stdlib::network::transport::ObservedConnection;
use fictionet::stdlib::protocols::dns;
use fictionet::time::Instant;
use fictionet::{Budget, Seed};
use serde::{Deserialize, Serialize};
use std::convert::Infallible;
use std::sync::Arc;

/// Facts retained independently of successful application requests.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Fact {
    /// Every valid TCP segment, including pure ACKs during held requests.
    Tcp {
        seq: u32,
        ack: u32,
        flags: u8,
        window: u16,
        payload_bytes: usize,
    },
    /// A decoded DNS question. Responses and malformed messages stay in capture.
    Dns {
        id: u16,
        name: String,
        query_type: u16,
        query_class: u16,
        tcp: bool,
    },
    /// Exact ClientHello handshake bytes, including ordered extensions and GREASE.
    /// Includes the four byte handshake header; may span TLS records and TCP packets.
    TlsClientHello { handshake: Hex },
    /// A stream that was being read could no longer be read without guessing.
    StreamIncomplete { reason: Incomplete },
}

/// Why a stream stopped being read; raw packets are still retained.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Incomplete {
    /// Bytes are missing from the capture, and the observer gave up on them.
    Gap,
    /// The message is larger than a first flight is read for.
    Limit,
    /// The client closed or reset the connection, or started it again,
    /// before the message was whole.
    Closed,
    /// The observer let the connection go to stay within its bounds.
    Evicted,
}

/// Connections followed at once. Past this, the one seen longest ago is
/// let go ([`Incomplete::Evicted`]).
const CONNECTIONS: usize = 128;
/// The most a child holds of a message it has not finished reading.
const BYTE_LIMIT: usize = 65536;

/// The observer's stack: the SDK's TCP observer with one child per
/// connection.
type Streams = Chain<observer::Observer, Children<Child, Top, ObservedConnection>>;
type Child = Side<ClientHello, DnsOverTcp>;

/// What a child saw, and on which connection.
#[derive(Debug)]
pub struct Seen {
    connection: ObservedConnection,
    fact: Fact,
}

/// Reads every whole packet a relay passes on, and the streams of the
/// incoming ones.
pub(crate) struct Observer {
    world: fictionet::stdlib::layer::LayerWorld,
    streams: Driver<Streams>,
    scopes: Scopes,
    /// Each attachment's scope, so the same endpoints on two attachments
    /// are two connections.
    attachments: Vec<(Arc<str>, Scope)>,
}

impl Observer {
    /// An observer whose connection children take their scopes from
    /// `child_scopes`, the run's.
    pub(crate) fn new(child_scopes: &ScopeSource) -> Observer {
        let tcp = observer::Observer::new(
            child_scopes,
            observer::Limits {
                buffered: 4 << 20,
                segments: 256,
                connections: CONNECTIONS,
                waiting: 4 << 20,
            },
        );
        // An evicted connection's child closes after its successor opens.
        let children = Children::new(
            2 * CONNECTIONS,
            BYTE_LIMIT as u64,
            |_, connection: ObservedConnection, _| {
                Some(if connection.second.port() == 53 {
                    Side::Upper(DnsOverTcp::new(connection))
                } else {
                    Side::Lower(ClientHello::new(connection))
                })
            },
        )
        .close_finished();
        Observer {
            world: fictionet::stdlib::layer::LayerWorld::new(16 << 20),
            streams: Driver::new(
                Chain::new(tcp, children),
                fictionet::Stream::new(Seed::from_u64(0)),
                Budget::new(16 << 20),
                Instant::ZERO,
            ),
            scopes: Scopes::default(),
            attachments: Vec::new(),
        }
    }
}

impl Observer {
    /// The facts `packet`, which crossed `attachment` at `now`, shows.
    pub(crate) fn packet(
        &mut self,
        attachment: &Arc<str>,
        direction: Direction,
        packet: &[u8],
        now: Instant,
        at_us: u64,
    ) -> Vec<Observation> {
        let network = |src, dst, fact| Observation::Network {
            at_us,
            attachment: attachment.clone(),
            direction,
            src,
            dst,
            fact,
        };
        let Some(segment) = Segment::read(packet) else {
            return Vec::new();
        };
        let mut out = Vec::new();
        match segment {
            Segment::Udp { src, dst, payload } => {
                if direction == Direction::In && dst.port() == 53 {
                    out.extend(
                        questions(payload, false)
                            .into_iter()
                            .map(|fact| network(src, dst, fact)),
                    );
                }
            }
            Segment::Tcp { src, dst, fact } => {
                out.push(network(src, dst, fact));
                if direction == Direction::In {
                    for seen in self.stream(attachment, packet, now) {
                        out.push(network(
                            seen.connection.first,
                            seen.connection.second,
                            seen.fact,
                        ));
                    }
                }
            }
        }
        out
    }

    /// Hands an incoming TCP packet to the stream observer, and takes what
    /// its children saw.
    fn stream(&mut self, attachment: &Arc<str>, packet: &[u8], now: Instant) -> Vec<Seen> {
        let scope = match self.attachments.iter().find(|(name, _)| name == attachment) {
            Some((_, scope)) => *scope,
            None => {
                let scope = self.scopes.tunnel();
                self.attachments.push((attachment.clone(), scope));
                scope
            }
        };
        let packet = ObservedIpPacket::observed(
            layer::Chunk::unpaid(packet.to_vec()),
            Ingress {
                scope,
                link: 0,
                capture: None,
            },
        );
        self.streams.set_now(now);
        if self
            .world
            .enter(self.streams.now(), |room| {
                self.streams.deliver(room, PacketEvent::Packet(packet))
            })
            .is_ok()
        {
            while self
                .world
                .enter(self.streams.now(), |room| self.streams.run(room))
                .is_ok()
                && self.streams.exhausted()
            {}
        }
        self.streams
            .observations()
            .drain()
            .filter_map(|report| match report {
                Side::Upper(layer::ChildReport::Event(
                    _,
                    Side::Lower(seen) | Side::Upper(seen),
                )) => Some(seen),
                _ => None,
            })
            .collect()
    }
}

/// What a valid packet carries, for the facts read from it alone.
enum Segment<'a> {
    Udp {
        src: std::net::SocketAddr,
        dst: std::net::SocketAddr,
        payload: &'a [u8],
    },
    Tcp {
        src: std::net::SocketAddr,
        dst: std::net::SocketAddr,
        fact: Fact,
    },
}

impl Segment<'_> {
    /// A whole, unfragmented TCP or UDP packet whose checksums hold, as a
    /// host takes it in. Anything else shows nothing here.
    fn read(packet: &[u8]) -> Option<Segment<'_>> {
        let header = ip::Header::parse_whole(packet)?;
        if header.fragment.is_some_and(|f| !f.is_atomic())
            || (header.src.is_ipv4() && ip::checksum(&packet[..header.payload.start]) != 0)
        {
            return None;
        }
        let t = header.payload(packet);
        if t.len() < 8 {
            return None;
        }
        let src = std::net::SocketAddr::new(header.src, u16::from_be_bytes([t[0], t[1]]));
        let dst = std::net::SocketAddr::new(header.dst, u16::from_be_bytes([t[2], t[3]]));
        match header.protocol {
            protocol::UDP => {
                let len = usize::from(u16::from_be_bytes([t[4], t[5]]));
                let checksum = u16::from_be_bytes([t[6], t[7]]);
                let valid = len == t.len()
                    && !(checksum == 0 && header.src.is_ipv6())
                    && (checksum == 0
                        || ip::transport_checksum(header.src, header.dst, protocol::UDP, t) == 0);
                valid.then_some(Segment::Udp {
                    src,
                    dst,
                    payload: &t[8..],
                })
            }
            protocol::TCP => {
                if t.len() < 20
                    || ip::transport_checksum(header.src, header.dst, protocol::TCP, t) != 0
                {
                    return None;
                }
                let offset = usize::from(t[12] >> 4) * 4;
                (20..=t.len()).contains(&offset).then(|| Segment::Tcp {
                    src,
                    dst,
                    fact: Fact::Tcp {
                        seq: u32::from_be_bytes([t[4], t[5], t[6], t[7]]),
                        ack: u32::from_be_bytes([t[8], t[9], t[10], t[11]]),
                        flags: t[13],
                        window: u16::from_be_bytes([t[14], t[15]]),
                        payload_bytes: t.len() - offset,
                    },
                })
            }
            _ => None,
        }
    }
}

/// The questions of the DNS query in `bytes`.
fn questions(bytes: &[u8], tcp: bool) -> Vec<Fact> {
    let Ok(message) = dns::read_message(bytes) else {
        return Vec::new();
    };
    if message.message_type != dns::op::MessageType::Query {
        return Vec::new();
    }
    message
        .queries
        .iter()
        .map(|q| Fact::Dns {
            id: message.id,
            name: q.name().to_string(),
            query_type: q.query_type().into(),
            query_class: q.query_class().into(),
            tcp,
        })
        .collect()
}

/// Why a stream that was being read ended before its message was whole.
fn ended(cause: Termination) -> Incomplete {
    match cause {
        Termination::Evicted => Incomplete::Evicted,
        Termination::Truncated => Incomplete::Gap,
        Termination::Fin | Termination::Reset | Termination::Replaced | Termination::Finalized => {
            Incomplete::Closed
        }
    }
}

/// The client's first flight on a connection, read for its TLS
/// ClientHello: TLS handshake records, put together into the handshake
/// message, which may span records and packets. A stream that does not
/// start with a handshake record is let go at once.
pub struct ClientHello {
    connection: ObservedConnection,
    /// Record bytes not yet read.
    records: Vec<u8>,
    /// The handshake message so far.
    handshake: Vec<u8>,
    done: bool,
}

impl ClientHello {
    fn new(connection: ObservedConnection) -> ClientHello {
        ClientHello {
            connection,
            records: Vec::new(),
            handshake: Vec::new(),
            done: false,
        }
    }

    /// Reads what whole records hold. Returns the fact that ends the
    /// stream, if one does, or `None` with `done` set for a stream that is
    /// not a ClientHello.
    fn read(&mut self) -> Option<Fact> {
        while self.records.len() >= 5 {
            if self.records[0] != 22 || self.records[1] != 3 {
                self.done = true;
                return None;
            }
            let n = usize::from(u16::from_be_bytes([self.records[3], self.records[4]]));
            if self.records.len() < n + 5 {
                break;
            }
            self.handshake.extend_from_slice(&self.records[5..n + 5]);
            self.records.drain(..n + 5);
            if self.handshake.len() < 4 {
                continue;
            }
            if self.handshake[0] != 1 {
                self.done = true;
                return None;
            }
            let n = (usize::from(self.handshake[1]) << 16)
                | (usize::from(self.handshake[2]) << 8)
                | usize::from(self.handshake[3]);
            self.done = n + 4 > BYTE_LIMIT || self.handshake.len() >= n + 4;
            if n + 4 > BYTE_LIMIT {
                return Some(Fact::StreamIncomplete {
                    reason: Incomplete::Limit,
                });
            }
            if self.done {
                return Some(Fact::TlsClientHello {
                    handshake: Hex(self.handshake[..n + 4].to_vec()),
                });
            }
        }
        None
    }

    fn started(&self) -> bool {
        !self.records.is_empty() || !self.handshake.is_empty()
    }
}

impl Layer for ClientHello {
    type Lower = ObservedStream;
    type Upper = Top;
    type Report = Seen;
    type Timer = ();
    type Work = ();
    type Done = ();
    type Error = Infallible;

    fn report_bytes(seen: &Seen) -> Option<usize> {
        Some(fact_bytes(&seen.fact))
    }

    fn on_event(
        &mut self,
        env: &mut Env<'_, Seen>,
        event: ObservedEvent,
    ) -> Result<Admit<ObservedEvent>, Infallible> {
        if self.done {
            return Ok(Admit::Taken);
        }
        let fact = match event {
            ObservedEvent::Data { bytes, .. } => {
                if !self.started() && bytes.first() != Some(&22) {
                    self.done = true;
                    return Ok(Admit::Taken);
                }
                if self.records.len() + self.handshake.len() + bytes.len() > BYTE_LIMIT {
                    self.done = true;
                    Some(Fact::StreamIncomplete {
                        reason: Incomplete::Limit,
                    })
                } else {
                    self.records.extend_from_slice(&bytes);
                    self.read()
                }
            }
            ObservedEvent::Gap { .. } => {
                self.done = true;
                self.started().then_some(Fact::StreamIncomplete {
                    reason: Incomplete::Gap,
                })
            }
            ObservedEvent::End { cause, .. } => {
                self.done = true;
                self.started().then(|| Fact::StreamIncomplete {
                    reason: ended(cause),
                })
            }
        };
        if let Some(fact) = fact {
            env.report(Seen {
                connection: self.connection,
                fact,
            });
        }
        Ok(Admit::Taken)
    }

    fn on_command(
        &mut self,
        _: &mut Env<'_, Seen>,
        command: CommandOf<Top>,
    ) -> Result<Admit<CommandOf<Top>>, Infallible> {
        match command {}
    }

    fn take_command(&mut self, _: &mut Env<'_, Seen>) -> Option<CommandOf<ObservedStream>> {
        None
    }

    fn take_event(
        &mut self,
        _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<EventOf<Top>> {
        None
    }

    fn is_terminal(&self) -> bool {
        self.done
    }
}

/// DNS over TCP to port 53: each length-prefixed message, read for its
/// questions.
pub struct DnsOverTcp {
    connection: ObservedConnection,
    /// Bytes of the message not yet whole.
    pending: Vec<u8>,
    done: bool,
}

impl DnsOverTcp {
    fn new(connection: ObservedConnection) -> DnsOverTcp {
        DnsOverTcp {
            connection,
            pending: Vec::new(),
            done: false,
        }
    }
}

impl Layer for DnsOverTcp {
    type Lower = ObservedStream;
    type Upper = Top;
    type Report = Seen;
    type Timer = ();
    type Work = ();
    type Done = ();
    type Error = Infallible;

    fn report_bytes(seen: &Seen) -> Option<usize> {
        Some(fact_bytes(&seen.fact))
    }

    fn on_event(
        &mut self,
        env: &mut Env<'_, Seen>,
        event: ObservedEvent,
    ) -> Result<Admit<ObservedEvent>, Infallible> {
        if self.done {
            return Ok(Admit::Taken);
        }
        let mut facts = Vec::new();
        match event {
            ObservedEvent::Data { bytes, .. } => {
                self.pending.extend_from_slice(&bytes);
                while let [high, low, rest @ ..] = &self.pending[..] {
                    let n = usize::from(u16::from_be_bytes([*high, *low]));
                    if rest.len() < n {
                        break;
                    }
                    facts.extend(questions(&rest[..n], true));
                    self.pending.drain(..n + 2);
                }
                if self.pending.len() > BYTE_LIMIT {
                    self.done = true;
                    facts.push(Fact::StreamIncomplete {
                        reason: Incomplete::Limit,
                    });
                }
            }
            ObservedEvent::Gap { .. } => {
                self.done = true;
                facts.push(Fact::StreamIncomplete {
                    reason: Incomplete::Gap,
                });
            }
            ObservedEvent::End { cause, .. } => {
                self.done = true;
                if !self.pending.is_empty() {
                    facts.push(Fact::StreamIncomplete {
                        reason: ended(cause),
                    });
                }
            }
        }
        for fact in facts {
            env.report(Seen {
                connection: self.connection,
                fact,
            });
        }
        Ok(Admit::Taken)
    }

    fn on_command(
        &mut self,
        _: &mut Env<'_, Seen>,
        command: CommandOf<Top>,
    ) -> Result<Admit<CommandOf<Top>>, Infallible> {
        match command {}
    }

    fn take_command(&mut self, _: &mut Env<'_, Seen>) -> Option<CommandOf<ObservedStream>> {
        None
    }

    fn take_event(
        &mut self,
        _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<EventOf<Top>> {
        None
    }

    fn is_terminal(&self) -> bool {
        self.done
    }
}

/// The heap bytes `fact` holds.
fn fact_bytes(fact: &Fact) -> usize {
    match fact {
        Fact::Dns { name, .. } => name.capacity(),
        Fact::TlsClientHello { handshake } => handshake.0.capacity(),
        Fact::Tcp { .. } | Fact::StreamIncomplete { .. } => 0,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    const CLIENT: &str = "192.0.2.1";

    fn packet_from(from: &str, port: u16, seq: u32, flags: u8, payload: &[u8]) -> Vec<u8> {
        let from = from.parse().unwrap();
        let to = "192.0.2.2".parse().unwrap();
        let mut t = vec![0; 20];
        t[..2].copy_from_slice(&12345u16.to_be_bytes());
        t[2..4].copy_from_slice(&port.to_be_bytes());
        t[4..8].copy_from_slice(&seq.to_be_bytes());
        t[12] = 5 << 4;
        t[13] = flags;
        t[14..16].copy_from_slice(&8192u16.to_be_bytes());
        t.extend_from_slice(payload);
        let sum = ip::transport_checksum(from, to, protocol::TCP, &t);
        t[16..18].copy_from_slice(&sum.to_be_bytes());
        ip::packet(from, to, protocol::TCP, &t).into_vec()
    }

    fn packet(seq: u32, flags: u8, payload: &[u8]) -> Vec<u8> {
        packet_from(CLIENT, 443, seq, flags, payload)
    }

    fn observe(observer: &mut Observer, packet: &[u8]) -> Vec<Fact> {
        observer
            .packet(
                &Arc::from("internet"),
                Direction::In,
                packet,
                Instant::ZERO + Duration::from_millis(1),
                0,
            )
            .into_iter()
            .filter_map(|o| match o {
                Observation::Network { fact, .. } => Some(fact),
                _ => None,
            })
            .collect()
    }

    /// The facts other than each packet's own TCP fact.
    fn streamed(observer: &mut Observer, packet: &[u8]) -> Vec<Fact> {
        observe(observer, packet)
            .into_iter()
            .filter(|fact| !matches!(fact, Fact::Tcp { .. }))
            .collect()
    }

    /// A ClientHello in two records, and the bytes it is carried in.
    fn hello() -> (Vec<u8>, Vec<u8>) {
        let hello = vec![1, 0, 0, 6, 3, 3, 1, 2, 3, 4];
        let mut bytes = vec![22, 3, 1, 0, 3];
        bytes.extend_from_slice(&hello[..3]);
        bytes.extend_from_slice(&[22, 3, 1, 0, 7]);
        bytes.extend_from_slice(&hello[3..]);
        (hello, bytes)
    }

    #[test]
    fn hello_spans_records_segments_and_retransmitted_prefixes() {
        let (hello, bytes) = hello();
        let mut observer = Observer::new(&ScopeSource::default());
        assert!(streamed(&mut observer, &packet(99, 2, &[])).is_empty());
        assert!(streamed(&mut observer, &packet(100, 16, &bytes[..1])).is_empty());
        assert!(streamed(&mut observer, &packet(100, 16, &bytes[..9])).is_empty());
        assert_eq!(
            streamed(&mut observer, &packet(109, 16, &bytes[9..])),
            [Fact::TlsClientHello {
                handshake: Hex(hello)
            }]
        );
        assert!(streamed(&mut observer, &packet(100, 16, &bytes)).is_empty());
    }

    #[test]
    fn reordered_segments_are_read_in_order() {
        let (hello, bytes) = hello();
        let mut observer = Observer::new(&ScopeSource::default());
        observe(&mut observer, &packet(99, 2, &[]));
        assert!(streamed(&mut observer, &packet(109, 16, &bytes[9..])).is_empty());
        assert_eq!(
            streamed(&mut observer, &packet(100, 16, &bytes[..9])),
            [Fact::TlsClientHello {
                handshake: Hex(hello)
            }]
        );
    }

    #[test]
    fn a_hello_cut_off_by_the_client_says_so() {
        let (_, bytes) = hello();
        let mut observer = Observer::new(&ScopeSource::default());
        observe(&mut observer, &packet(99, 2, &[]));
        observe(&mut observer, &packet(100, 16, &bytes[..9]));
        assert_eq!(
            streamed(&mut observer, &packet(109, 4, &[])),
            [Fact::StreamIncomplete {
                reason: Incomplete::Closed
            }]
        );
    }

    #[test]
    fn streams_that_are_not_tls_show_only_their_segments() {
        let mut observer = Observer::new(&ScopeSource::default());
        observe(&mut observer, &packet(99, 2, &[]));
        assert!(streamed(&mut observer, &packet(100, 16, b"GET / HTTP/1.1\r\n")).is_empty());
        assert!(streamed(&mut observer, &packet(116, 17, &[])).is_empty());
    }

    #[test]
    fn ack_and_peer_close_are_visible_without_application_bytes() {
        let mut observer = Observer::new(&ScopeSource::default());
        let out = observer.packet(
            &Arc::from("internet"),
            Direction::In,
            &packet(200, 17, &[]),
            Instant::ZERO,
            123,
        );
        assert!(matches!(
            &out[0],
            Observation::Network {
                at_us: 123,
                fact: Fact::Tcp {
                    seq: 200,
                    flags: 17,
                    window: 8192,
                    payload_bytes: 0,
                    ..
                },
                ..
            }
        ));
    }

    #[test]
    fn dns_queries_are_decoded_after_tcp_framing() {
        let query = [
            0x12, 0x34, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, b'w', b'w', b'w', 0, 0, 1, 0, 1,
        ];
        let mut framed = (query.len() as u16).to_be_bytes().to_vec();
        framed.extend(query);
        let mut observer = Observer::new(&ScopeSource::default());
        observe(&mut observer, &packet_from(CLIENT, 53, 0, 2, &[]));
        // The message comes in two segments.
        assert!(streamed(&mut observer, &packet_from(CLIENT, 53, 1, 16, &framed[..5])).is_empty());
        let out = streamed(&mut observer, &packet_from(CLIENT, 53, 6, 16, &framed[5..]));
        assert!(
            matches!(&out[..], [Fact::Dns { id: 0x1234, query_type: 1, tcp: true, name, .. }] if name == "www.")
        );
    }

    #[test]
    fn truncated_or_corrupt_packets_do_not_create_transport_facts() {
        let mut observer = Observer::new(&ScopeSource::default());
        let mut bytes = packet(1, 16, &[22, 3, 1]);
        for n in 0..bytes.len() {
            assert!(observe(&mut observer, &bytes[..n]).is_empty());
        }
        bytes[40] ^= 1;
        assert!(observe(&mut observer, &bytes).is_empty());
        assert_eq!(observer.streams.layer().lower().connections(), 0);
    }

    #[test]
    fn the_connection_seen_longest_ago_is_let_go_past_the_bound() {
        let mut observer = Observer::new(&ScopeSource::default());
        let address = |n: usize| format!("198.51.{}.{}", n / 250, n % 250 + 1);
        for n in 0..CONNECTIONS {
            observe(&mut observer, &packet_from(&address(n), 443, 0, 2, &[]));
            observe(&mut observer, &packet_from(&address(n), 443, 1, 16, &[22]));
        }
        let out = streamed(
            &mut observer,
            &packet_from(&address(CONNECTIONS), 443, 0, 2, &[]),
        );
        assert_eq!(
            out,
            [Fact::StreamIncomplete {
                reason: Incomplete::Evicted
            }]
        );
        assert_eq!(observer.streams.layer().lower().connections(), CONNECTIONS);
    }
}

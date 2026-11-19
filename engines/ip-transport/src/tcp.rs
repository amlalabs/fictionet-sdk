//! The TCP face: the TCP host's inputs from IP's outputs, and IP's sends
//! from the host's requests (the seam spec's `segmentOf`, `errorOf`,
//! `pathFan` and `FromTcp`).

use fictionet_core::byte_stream::octets::Octets;
use fictionet_core::endpoints::Ip;
use fictionet_core::net::Address;
use fictionet_engine_ip as ip;
use fictionet_engine_ip::Buffer;
use fictionet_engine_tcp::host::{Incoming, IpInput, IpOutput, Socket, SocketPair};
use fictionet_engine_tcp::{Arrival, IpOutput as Request, Outgoing, Payload, Segment};

use crate::{DropReason, IpTransport, core_address, ip_address, wire};

/// What an unused place of `Pairs` holds; it is never read as a pair.
const UNUSED: SocketPair = SocketPair {
    local: Socket {
        address: Address::V4(0),
        port: 0,
    },
    remote: Socket {
        address: Address::V4(0),
        port: 0,
    },
};

/// The connections that have sent through the seam, oldest first: the
/// last `P`, each once (the spec's `pairs`).
pub struct Pairs<const P: usize> {
    slots: [SocketPair; P],
    /// How many places hold a pair.
    len: usize,
    /// The place the next new pair takes: the oldest's once all hold one.
    next: usize,
}

impl<const P: usize> Pairs<P> {
    pub const fn new() -> Self {
        Self {
            slots: [UNUSED; P],
            len: 0,
            next: 0,
        }
    }

    /// Whether `pair` is held.
    const fn has(&self, pair: &SocketPair) -> bool {
        let mut found = false;
        let mut i = 0usize;
        while i < self.len {
            if i < P {
                if self.slots[i].same(pair) {
                    found = true;
                }
            }
            i += 1;
        }
        found
    }

    /// Adds `pair` after the others, when it is not held. With all `P`
    /// places used it takes the oldest's.
    const fn note(&mut self, pair: SocketPair) {
        if self.has(&pair) {
            return;
        }
        if self.next < P {
            self.slots[self.next] = pair;
            self.next += 1;
            if self.next >= P {
                self.next = 0;
            }
            if self.len < P {
                self.len += 1;
            }
        }
    }

    /// The pair `i` places after the oldest, while `i` is below `len`.
    const fn at(&self, i: usize) -> Option<SocketPair> {
        if i >= self.len {
            return None;
        }
        let start = if self.len < P { 0 } else { self.next };
        let mut slot = start + i;
        if slot >= P {
            slot -= P;
        }
        if slot < P {
            Some(self.slots[slot])
        } else {
            None
        }
    }
}

impl<B: Buffer, V: Ip, const P: usize, const H: usize> IpTransport<B, V, P, H> {
    fn give_tcp(&mut self, input: IpInput<B>) {
        // `room_below` leaves `P` places for one input's items.
        let _ = self.tcp_up.push(input);
    }

    /// RFC 9293 sections 3.1 and 3.9.2.3 (the spec's `segmentOf`): the
    /// host's segment for a delivery to TCP, or none when it does not
    /// decode. The data is a range of the delivery's buffer.
    fn segment(&mut self, d: &ip::Delivery<B>) -> Option<Incoming<B>> {
        let source = core_address(&d.source);
        let destination = core_address(&d.destination);
        let bytes = d.payload.bytes();
        let decoded = match wire::decode(&source, &destination, bytes) {
            Ok(decoded) => decoded,
            Err(_) => {
                self.drop_for(DropReason::Undecodable);
                return None;
            }
        };
        let start = d.payload.span.start + decoded.data;
        let data = Octets::new(d.payload.buf.clone()).part(start, d.payload.span.end);
        let broadcast = match &d.spec_dest {
            Some(a) => !a.same(&d.destination),
            None => true,
        };
        Some(Incoming {
            source,
            destination,
            source_port: decoded.source_port,
            destination_port: decoded.destination_port,
            arrival: Arrival {
                segment: Segment {
                    seq: decoded.seq,
                    ack: decoded.ack,
                    flags: decoded.flags,
                    window: decoded.window,
                    urgent: decoded.urgent,
                    options: decoded.options,
                    payload: Payload::one(data),
                },
                broadcast_destination: broadcast,
                source_valid: true,
                more: false,
                ce: wire::congestion(d.source.is_v6(), d.header.bytes()),
                return_route: None,
            },
        })
    }

    /// A delivery to TCP: its segment, when it decodes, goes up.
    pub(crate) fn tcp_deliver(&mut self, d: &ip::Delivery<B>) {
        if let Some(incoming) = self.segment(d) {
            self.give_tcp(IpInput::Segment(incoming));
        }
    }

    /// RFC 9293 section 3.9.2.2 (the spec's `errorOf`): an ICMP error for
    /// TCP as the host's report for the pair it quotes.
    pub(crate) fn tcp_report(&mut self, e: &ip::TransportError<B>) {
        let ipv6 = e.control.source.is_v6();
        let pair = wire::quoted_pair(ipv6, e.original_header.bytes(), e.quoted.bytes());
        let error = wire::icmp_error(ipv6, e.control.bytes.bytes());
        match (pair, error) {
            (Some(pair), Some(error)) => self.give_tcp(IpInput::Icmp { pair, error }),
            _ => self.drop_for(DropReason::UnreadableReport),
        }
    }

    /// RFC 1191 6.2 and RFC 8201 5.2 (the spec's `pathFan`): a new Path MTU
    /// to every connection that sent on the path, oldest first.
    pub(crate) fn tcp_path(&mut self, notice: &ip::PathNotice) {
        let local = core_address(&notice.source);
        let remote = core_address(&notice.destination);
        let mut i = 0usize;
        while i < P {
            if let Some(pair) = self.pairs.at(i) {
                if pair.local.address.same(&local) & pair.remote.address.same(&remote) {
                    self.give_tcp(IpInput::PathMtu {
                        pair,
                        mtu: notice.mtu,
                    });
                }
            }
            i += 1;
        }
    }

    /// RFC 9293 section 3.9.2 and RFC 1122 3.4 SEND (the spec's `ipSend`):
    /// a connection's segment as IP's send of its encoding, or none when it
    /// has none.
    fn segment_send(&mut self, pair: &SocketPair, o: &Outgoing<B>) -> Option<ip::Send<B>> {
        let (area, options) = match wire::option_area(&o.segment.options) {
            Some(found) => found,
            None => {
                self.drop_for(DropReason::Unencodable);
                return None;
            }
        };
        let first = o.segment.payload.first.bytes();
        let second = o.segment.payload.second.bytes();
        let length = wire::HEADER + options + first.len() + second.len();
        if length > wire::max_segment(!pair.remote.address.is_v4()) {
            self.drop_for(DropReason::Unencodable);
            return None;
        }
        let mut header = wire::fixed_header(pair, &o.segment, options);
        let area = &area[..options];
        let sum = wire::checksum(
            &pair.local.address,
            &pair.remote.address,
            length,
            &header,
            area,
            first,
            second,
        );
        let [c0, c1] = sum.to_be_bytes();
        header[16] = c0;
        header[17] = c1;
        let mut draft = B::draft(length);
        B::write(&mut draft, 0, &header);
        B::write(&mut draft, wire::HEADER, area);
        B::write(&mut draft, wire::HEADER + options, first);
        B::write(&mut draft, wire::HEADER + options + first.len(), second);
        let bytes = B::seal(draft);
        Some(ip::Send {
            source: ip_address(&pair.local.address),
            destination: ip_address(&pair.remote.address),
            protocol: wire::TCP,
            tos: ((o.diffserv & 63) << 2) | (o.ecn & 3),
            hop_limit: Some(o.ttl),
            dont_fragment: true,
            options: crate::held(&bytes, 0, 0),
            payload: crate::held(&bytes, 0, length),
            receiver_limit: None,
            initializing: false,
        })
    }

    /// One of the TCP host's requests (the spec's `FromTcp`).
    pub(crate) fn tcp_request(&mut self, output: IpOutput<B>) {
        match output {
            IpOutput::Send { pair, request } => match request {
                Request::Send(o) => {
                    self.pairs.note(pair);
                    if let Some(send) = self.segment_send(&pair, &o) {
                        self.down = Some(ip::Message::Send(send));
                    }
                }
                Request::NegativeAdvice => {
                    self.down = Some(ip::Message::Advise {
                        positive: false,
                        local: ip_address(&pair.local.address),
                        remote: ip_address(&pair.remote.address),
                        tos: 0,
                    });
                }
                Request::DiscoverPath | Request::PathAck(_) => {}
            },
            IpOutput::Advise(advice) => self.down = Some(crate::advise(&advice)),
        }
    }
}

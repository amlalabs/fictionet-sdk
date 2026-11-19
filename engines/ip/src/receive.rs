//! Received packets (`IpSpec.Receive4`, `IpSpec.Receive6`, `Dispatch4`,
//! `Dispatch6`) and the ICMP they carry (`IpSpec.IcmpAction`).

use fictionet_codec::checksum;
use fictionet_codec::parse::{Bytewise, Span};

use crate::buffer::Buffer;
use crate::engine::{
    Control, Delivery, Handle, IcmpOut, IcmpOutgoing, Ip, Key, Output, Quote, Report,
    TransportError, delivery_storage, multicast4, multicast6, outgoing_storage,
};
use crate::options::{echo_options4, options_fault4, route_open4, stamp4, stamps4};
use crate::types::{Address, END, Held, LinkCast};
use crate::wire::{be16, be32, be128, byte_at};

/// The checks after which an IPv4 datagram is silently discarded
/// (`IpSpec.WellFormed4`): length, version, header length, total length and
/// header checksum. The result is the header length in octets and the total
/// length, or none.
pub(crate) fn well_formed4(p: &[u8]) -> Option<(usize, usize)> {
    if p.len() < 20 {
        return None;
    }
    let first = p[0];
    if first >> 4 != 4 {
        return None;
    }
    let ihl = (first & 15) as usize * 4;
    if ihl < 20 {
        return None;
    }
    let total = be16(p, 2) as usize;
    if total < ihl {
        return None;
    }
    if total > p.len() {
        return None;
    }
    if checksum::internet(&p[..ihl]) != 0 {
        return None;
    }
    Some((ihl, total))
}

/// The packet's IPv6 Payload Length, or the Jumbo Payload length when the
/// field is zero (`FictionetSpec.Ip.v6PacketPayloadLength`). The engine
/// takes no Jumbo packets: with a zero field it reads zero.
fn payload_length6(p: &[u8]) -> usize {
    be16(p, 4) as usize
}

/// The ICMP checksum over `bytes`, with the IPv6 pseudo header when
/// `pseudo` holds the addresses (RFC 4443 2.3, RFC 8200 8.1).
fn icmp_checksum_ok(bytes: &[u8], pseudo: Option<(u128, u128)>) -> bool {
    match pseudo {
        None => checksum::internet(bytes) == 0,
        Some((source, destination)) => {
            let mut head = [0u8; 40];
            let mut i = 0;
            while i < 16 {
                head[i] = (source >> (120 - 8 * i)) as u8;
                head[16 + i] = (destination >> (120 - 8 * i)) as u8;
                i += 1;
            }
            let length = bytes.len() as u32;
            head[32] = (length >> 24) as u8;
            head[33] = (length >> 16) as u8;
            head[34] = (length >> 8) as u8;
            head[35] = length as u8;
            head[39] = 58;
            let mut sum = checksum::Internet::new();
            sum.run(&head);
            sum.run(bytes);
            sum.value() == 0
        }
    }
}

/// Where the structural walk of an IPv6 header chain reaches an upper-layer
/// header (`IpSpec.quotedUpper`): its protocol and offset.
pub(crate) fn quoted_upper(p: &[u8], first: u8, start: usize) -> Option<(u8, usize)> {
    let mut nh = first;
    let mut position = start;
    let mut fuel = p.len() + 1;
    while fuel > 0 {
        fuel -= 1;
        let options = (nh == 0) | (nh == 43) | (nh == 60);
        if options | (nh == 51) {
            if position + 2 > p.len() {
                return None;
            }
            let units = p[position + 1] as usize;
            let size = if nh == 51 {
                4 * (units + 2)
            } else {
                8 * (units + 1)
            };
            if nh == 51 {
                if size < 12 {
                    return None;
                }
                if size % 8 != 0 {
                    return None;
                }
            }
            if position + size > p.len() {
                return None;
            }
            nh = p[position];
            position += size;
        } else if nh == 44 {
            if position + 8 > p.len() {
                return None;
            }
            if be16(p, position + 2) / 8 != 0 {
                return None;
            }
            nh = p[position];
            position += 8;
        } else if (nh == 50) | (nh == 59) {
            return None;
        } else {
            return Some((nh, position));
        }
    }
    None
}

impl<B: Buffer, const Q: usize, const S: usize, const F: usize, const H: usize> Ip<B, Q, S, F, H> {
    /// The specific destination of an IPv4 datagram (`IpSpec.SpecDest`):
    /// the destination itself, or for a group destination the host's first
    /// address.
    fn spec_dest4(&self, destination: u32) -> Option<Address> {
        let group = self.config.broadcast_to4(destination) | multicast4(destination);
        if group {
            match self.config.first_local4() {
                Some(a) => Some(Address::V4(a)),
                None => None,
            }
        } else {
            Some(Address::V4(destination))
        }
    }

    fn spec_dest6(&self, destination: u128) -> Option<Address> {
        if !multicast6(destination) {
            return Some(Address::V6(destination));
        }
        if self.config.own6.count() == 0 {
            return None;
        }
        Some(Address::V6(self.config.own6.items[0]))
    }

    /// RFC 1122 3.2.2: whether an error about the datagram `d` may be sent
    /// (`IpSpec.mayReport4`).
    pub(crate) fn may_report4(&self, d: &[u8], ihl: usize, link: LinkCast) -> bool {
        let protocol = byte_at(d, 9);
        let kind = byte_at(d, ihl);
        let error = (kind == 3) | (kind == 4) | (kind == 5) | (kind == 11) | (kind == 12);
        if (protocol == 1) & error {
            return false;
        }
        let destination = be32(d, 16);
        if self.config.broadcast_to4(destination) {
            return false;
        }
        if multicast4(destination) {
            return false;
        }
        if link == LinkCast::Broadcast {
            return false;
        }
        if be16(d, 6) & 0x1fff != 0 {
            return false;
        }
        self.config.single_host4(be32(d, 12))
    }

    /// RFC 4443 2.4(e) (`IpSpec.mayReport6`), for a packet of `limit` octets
    /// without a Jumbo Payload.
    fn may_report6(&self, p: &[u8], limit: usize, group: bool, exempt: bool) -> bool {
        let quoted = if limit <= p.len() { &p[..limit] } else { p };
        if let Some((nh, position)) = quoted_upper(quoted, byte_at(p, 6), 40) {
            if nh == 58 {
                if position < limit {
                    let kind = byte_at(p, position);
                    if (kind < 128) | (kind == 137) {
                        return false;
                    }
                }
            }
        }
        let destination = be128(p, 24);
        if !exempt {
            if multicast6(destination) | group {
                return false;
            }
        }
        let source = be128(p, 8);
        if source == 0 {
            return false;
        }
        if multicast6(source) {
            return false;
        }
        !self.config.anycast6(source)
    }

    /// RFC 1122 3.2.1.3 and 3.3.6: the datagram is for this host and its
    /// source is valid (`IpSpec.Addressed4`).
    fn addressed4(&self, source: u32, destination: u32, link: LinkCast) -> bool {
        if !self.config.destined4(destination) {
            return false;
        }
        if !self.config.valid_source4(source) {
            return false;
        }
        if link == LinkCast::Broadcast {
            return self.config.broadcast_to4(destination) | multicast4(destination);
        }
        true
    }

    /// RFC 8200 3 and RFC 4291 2.5.3, 2.7: the packet is for this node and
    /// its source is valid (`IpSpec.Addressed6`).
    fn addressed6(&self, source: u128, destination: u128) -> bool {
        if destination == crate::config::LOOPBACK6 {
            return false;
        }
        let mine = self.config.own6(destination)
            | (multicast6(destination) & self.config.groups6(destination));
        if !mine {
            return false;
        }
        if multicast6(source) {
            return false;
        }
        if source == crate::config::LOOPBACK6 {
            return false;
        }
        !(multicast6(destination) & ((destination >> 112) & 0xf == 0))
    }

    /// One received IPv4 datagram (`Message.packet4`). Taken whatever it
    /// holds; when its result does not fit, the engine is left as it was
    /// (`Admitted.congested`). Not taken yet: options, and a Too Big report
    /// with discovery on.
    pub(crate) fn packet4(&mut self, packet: B, link: LinkCast) -> bool {
        let lengths = match well_formed4(packet.as_ref()) {
            Some(lengths) => lengths,
            // `Receive4.malformed`: silently discarded.
            None => return true,
        };
        let ihl = lengths.0;
        let total = lengths.1;
        let p = packet.as_ref();
        let source = be32(p, 12);
        let destination = be32(p, 16);
        // `Receive4.misaddressed`.
        if !self.addressed4(source, destination, link) {
            return true;
        }
        let flags = be16(p, 6);
        if ihl != 20 {
            // `Receive4.badOption`: Parameter Problem at the faulty option
            // (RFC 1122 3.2.2.5), the datagram not passed on.
            if let Some(pointer) = options_fault4(p, ihl) {
                return self.refuse4(packet, total, ihl, link, 12, 0, pointer);
            }
            // `Receive4.sourceRouteFailed`: Source Route Failed (RFC 1122
            // 3.3.5); the datagram is not at its final destination.
            if route_open4(p, ihl) {
                return self.refuse4(packet, total, ihl, link, 3, 5, 0);
            }
        }
        if flags & 0x3fff != 0 {
            return self.fragment4(packet, ihl, total, link);
        }
        if self.whole4(packet.clone(), ihl, total, link, END) {
            return true;
        }
        // `Receive4.whole` may release a reassembly with the same identity
        // when Don't Fragment is clear: that frees what the result needs.
        if flags & 0x4000 == 0 {
            let key = Key::V4 {
                source,
                destination,
                protocol: p[9],
                id: be16(p, 4),
            };
            let found = self.slot_of(&key);
            if found < S {
                let _ = self.whole4(packet, ihl, total, link, found);
            }
        }
        true
    }

    /// A datagram whose options the host does not pass on
    /// (`Receive4.badOption`, `Receive4.sourceRouteFailed`): the error
    /// `kind`/`code` with `pointer` about it, when `mayReport4` allows one
    /// and it fits. Taken either way; when the error does not fit, nothing
    /// changed (`Admitted.congested`).
    #[allow(clippy::too_many_arguments)]
    fn refuse4(
        &mut self,
        packet: B,
        total: usize,
        ihl: usize,
        link: LinkCast,
        kind: u8,
        code: u8,
        pointer: usize,
    ) -> bool {
        let reportable = self.may_report4(&packet.as_ref()[..total], ihl, link);
        if reportable {
            let r = Report {
                ipv6: false,
                kind,
                code,
                pointer: pointer as u32,
                invoking: Held {
                    buf: packet,
                    span: Span {
                        start: 0,
                        end: total,
                    },
                },
            };
            let _ = self.report(r, END);
        }
        true
    }

    /// The header a whole or reassembled IPv4 datagram is handed on with
    /// (`IpSpec.stampHeader4`): every Timestamp option this host stamps,
    /// stamped now with the specific destination `spec` as its address
    /// (RFC 1122 3.2.1.8(e)). A header with nothing to stamp is the one that
    /// arrived; otherwise the engine writes a copy of its own.
    fn stamped4(&self, header: Held<B>, spec: Option<Address>) -> Held<B> {
        let me = match spec {
            Some(Address::V4(a)) => Some(a),
            _ => None,
        };
        let ihl = header.len() as usize;
        let needed = stamps4(header.bytes(), ihl, me.is_some());
        if !needed {
            return header;
        }
        let mut draft = B::draft(ihl);
        B::write(&mut draft, 0, header.bytes());
        stamp4::<B>(&mut draft, header.bytes(), ihl, self.now, me);
        Held {
            buf: B::seal(draft),
            span: Span { start: 0, end: ihl },
        }
    }

    /// `Receive4.whole`: an unfragmented datagram goes to its protocol, the
    /// reassembly in row `release` (if any) going too. Returns whether its
    /// result fit; when it did not, nothing changed.
    fn whole4(
        &mut self,
        packet: B,
        ihl: usize,
        total: usize,
        link: LinkCast,
        release: usize,
    ) -> bool {
        let p = packet.as_ref();
        let reportable = self.may_report4(&p[..total], ihl, link);
        let source = be32(p, 12);
        let destination = be32(p, 16);
        let protocol = p[9];
        let header = Held {
            buf: packet.clone(),
            span: Span { start: 0, end: ihl },
        };
        let payload = Held {
            buf: packet.clone(),
            span: Span {
                start: ihl,
                end: total,
            },
        };
        let invoking = Held {
            buf: packet,
            span: Span {
                start: 0,
                end: total,
            },
        };
        self.dispatch4(
            source,
            destination,
            protocol,
            header,
            payload,
            invoking,
            reportable,
            false,
            release,
        )
    }

    /// A whole IPv4 datagram goes to its protocol (`IpSpec.Dispatch4`), the
    /// reassembly in row `release` (if any) going too. Returns whether the
    /// result fit; when it did not, nothing changed.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn dispatch4(
        &mut self,
        source: u32,
        destination: u32,
        protocol: u8,
        header: Held<B>,
        payload: Held<B>,
        invoking: Held<B>,
        reportable: bool,
        fragmented: bool,
        release: usize,
    ) -> bool {
        let spec = self.spec_dest4(destination);
        let header = self.stamped4(header, spec);
        if (protocol == 50) | (protocol == 51) {
            let d = Delivery {
                source: Address::V4(source),
                destination: Address::V4(destination),
                protocol,
                spec_dest: spec,
                reportable,
                header,
                payload,
                invoking,
            };
            return self.emit_freeing(Output::Ipsec(d), release);
        }
        if protocol == 1 {
            let group = self.config.broadcast_to4(destination) | multicast4(destination);
            if group & (byte_at(payload.bytes(), 0) == 8) {
                // `Dispatch4.echoBroadcast`.
                self.free_slot(release);
                return true;
            }
            let c = Control {
                source: Address::V4(source),
                destination: Address::V4(destination),
                hop_limit: byte_at(header.bytes(), 8),
                fragment_header: fragmented,
                spec_dest: spec,
                header,
                bytes: payload,
            };
            if !valid_icmp4(c.bytes.bytes()) {
                // `Dispatch4.icmpBad`.
                self.free_slot(release);
                return true;
            }
            return self.icmp4(c, release);
        }
        if self.config.upper4.has(protocol) {
            let d = Delivery {
                source: Address::V4(source),
                destination: Address::V4(destination),
                protocol,
                spec_dest: spec,
                reportable,
                header,
                payload,
                invoking,
            };
            return self.deliver(d, release);
        }
        // `Dispatch4.unknown`: Protocol Unreachable (RFC 1122 3.2.2.1).
        if !reportable {
            self.free_slot(release);
            return true;
        }
        let r = Report {
            ipv6: false,
            kind: 3,
            code: 2,
            pointer: 0,
            invoking,
        };
        self.report(r, release)
    }

    /// Hands a datagram up and keeps its context until the transport is
    /// done with it (`IpSpec.Machine.deliver`), the reassembly in row
    /// `release` (if any) going first. Returns whether it fit.
    fn deliver(&mut self, d: Delivery<B>, release: usize) -> bool {
        let one = 1 + delivery_storage(&d);
        if self.received.len() >= Q {
            return false;
        }
        if self.delivered.is_full() {
            return false;
        }
        // The machine limit: every serial below `u64::MAX` is spent.
        if self.next_serial == u64::MAX {
            return false;
        }
        if !self.fits_after(2 * one, self.slot_charge(release)) {
            return false;
        }
        self.free_slot(release);
        let kept = d.clone();
        let mut chain = self.delivered_chain;
        let pushed = self.delivered.push_back(&mut chain, kept);
        self.delivered_chain = chain;
        let row = match pushed {
            Ok(row) => row,
            Err(_) => return false,
        };
        let serial = self.next_serial;
        self.serials[row] = serial;
        self.next_serial = serial + 1;
        let _ = self
            .received
            .push(Output::Deliver(d, Handle { row, serial }));
        self.storage += 2 * one;
        true
    }

    /// Sends the error about `r` when it fits, the reassembly in row
    /// `release` (if any) going first: with the longest quote, else the
    /// shortest. Returns whether one fit; when none did, nothing changed.
    pub(crate) fn report(&mut self, r: Report<B>, release: usize) -> bool {
        let credit = self.error_credit;
        let freed = self.slot_charge(release);
        let long = match self.error_goes(&r, credit, Quote::Longest) {
            Some(octets) => octets,
            None => {
                // `ErrorAction.limited`, `disabled` or `noSource`.
                self.free_slot(release);
                return true;
            }
        };
        if self.icmp.len() >= Q {
            return false;
        }
        if self.fits_after(long, freed) {
            self.free_slot(release);
            self.error_action(r, Quote::Longest);
            return true;
        }
        let short = match self.error_goes(&r, credit, Quote::Shortest) {
            Some(octets) => octets,
            None => return false,
        };
        if self.fits_after(short, freed) {
            self.free_slot(release);
            self.error_action(r, Quote::Shortest);
            return true;
        }
        false
    }

    /// A checked ICMP message (`IpSpec.IcmpAction`, IPv4).
    fn icmp4(&mut self, c: Control<B>, release: usize) -> bool {
        let bytes = c.bytes.bytes();
        let kind = byte_at(bytes, 0);
        match kind {
            8 => self.echo4(c, release),
            0 | 14 => self.emit_freeing(Output::IcmpUser(c), release),
            // RFC 1191 3: Fragmentation Needed and DF Set with discovery on.
            3 if (byte_at(bytes, 1) == 4) & self.config.discover4 => self.too_big4(c, release),
            3 | 11 | 12 => self.transport_error(c, false, release),
            5 => self.redirect4(c, release),
            // Address Mask and Timestamp services are not offered.
            _ => {
                self.free_slot(release);
                true
            }
        }
    }

    /// RFC 1122 3.2.2.6: Echo Reply to the sender (`IpSpec.echoReply4`),
    /// with the request's options reflected (`echoOptions4`): to the first
    /// gateway of the reversed source route, if any, and with its data cut
    /// to what fits beside the options.
    fn echo4(&mut self, c: Control<B>, release: usize) -> bool {
        let source = match c.spec_dest {
            Some(Address::V4(a)) => a,
            _ => {
                self.free_slot(release);
                return true;
            }
        };
        let sender = match c.source {
            Address::V4(a) => a,
            Address::V6(_) => {
                self.free_slot(release);
                return true;
            }
        };
        if !self.config.single_host4(sender) {
            self.free_slot(release);
            return true;
        }
        let reflected = echo_options4(c.header.bytes(), sender, source);
        let area = reflected.0;
        let destination = reflected.1;
        let fits = self.emtu_s4(source, destination, 0);
        let mtu = if fits < 65535 { fits } else { 65535 };
        let used = 28 + 4 * (area.len as u64).div_ceil(4);
        let room = if mtu > used { mtu - used } else { 0 };
        let bytes = c.bytes.bytes();
        let id_sequence = be32(bytes, 4);
        let length = c.bytes.len();
        let available = if length > 8 { length - 8 } else { 0 };
        let taken = if available < room { available } else { room };
        let start = c.bytes.span.start + 8;
        let data = Held {
            buf: c.bytes.buf.clone(),
            span: Span {
                start,
                end: start + taken as usize,
            },
        };
        let kept = if area.len == 0 {
            Held {
                buf: c.bytes.buf.clone(),
                span: Span { start: 0, end: 0 },
            }
        } else {
            let mut draft = B::draft(area.len);
            B::write(&mut draft, 0, &area.bytes[..area.len]);
            Held {
                buf: B::seal(draft),
                span: Span {
                    start: 0,
                    end: area.len,
                },
            }
        };
        let o = IcmpOutgoing {
            source: Address::V4(source),
            destination: Address::V4(destination),
            tos: 0,
            hop_limit: self.ttl,
            options: kept,
            message: IcmpOut {
                kind: 0,
                code: 0,
                rest: id_sequence,
                data,
            },
            fragment: false,
        };
        self.outgoing(o, release)
    }

    /// Queues an outgoing ICMP message when it fits, the reassembly in row
    /// `release` (if any) going first.
    fn outgoing(&mut self, o: IcmpOutgoing<B>, release: usize) -> bool {
        let charge = 1 + outgoing_storage(&o);
        if self.icmp.len() >= Q {
            return false;
        }
        if !self.fits_after(charge, self.slot_charge(release)) {
            return false;
        }
        self.free_slot(release);
        match self.icmp.push_back(o) {
            Ok(()) => {
                self.storage += charge;
                true
            }
            Err(_) => false,
        }
    }

    /// RFC 1122 3.2.2.1, 3.2.2.4, 3.2.2.5: a received error goes to the
    /// transport its quote names (`IpSpec.quotedProtocol4`, `quotedProtocol6`,
    /// `IpSpec.reportReceived`).
    pub(crate) fn transport_error(&mut self, c: Control<B>, ipv6: bool, release: usize) -> bool {
        match self.transport_error_of(c, ipv6) {
            Some(e) => self.emit_freeing(e, release),
            None => {
                self.free_slot(release);
                true
            }
        }
    }

    /// The transport error a received ICMP error `c` hands up, when its
    /// quote names a protocol (`IpSpec.reportReceived`).
    pub(crate) fn transport_error_of(&self, c: Control<B>, ipv6: bool) -> Option<Output<B>> {
        let bytes = c.bytes.bytes();
        let quote_start = 8usize;
        let parsed = if bytes.len() < quote_start {
            None
        } else {
            let q = &bytes[quote_start..];
            if ipv6 {
                if (q.len() >= 40) & (byte_at(q, 0) >> 4 == 6) {
                    quoted_upper(q, byte_at(q, 6), 40)
                } else {
                    None
                }
            } else {
                let ihl = (byte_at(q, 0) & 15) as usize * 4;
                let ok =
                    (q.len() >= 20) & (byte_at(q, 0) >> 4 == 4) & (ihl >= 20) & (ihl <= q.len());
                if ok { Some((byte_at(q, 9), ihl)) } else { None }
            }
        };
        let found = match parsed {
            Some(found) => found,
            None => return None,
        };
        let protocol = found.0;
        let position = found.1;
        let base = c.bytes.span.start + quote_start;
        let end = c.bytes.span.end;
        let original_header = Held {
            buf: c.bytes.buf.clone(),
            span: Span {
                start: base,
                end: base + position,
            },
        };
        let quoted = Held {
            buf: c.bytes.buf.clone(),
            span: Span {
                start: base + position,
                end,
            },
        };
        Some(Output::TransportError(TransportError {
            control: c,
            protocol,
            original_header,
            quoted,
        }))
    }

    /// RFC 1122 3.2.2.2: a Redirect from the current first hop updates the
    /// route cache (`IpSpec.IcmpAction.redirect4`).
    fn redirect4(&mut self, c: Control<B>, release: usize) -> bool {
        let bytes = c.bytes.bytes();
        let code = byte_at(bytes, 1);
        if code > 3 {
            self.free_slot(release);
            return true;
        }
        let gateway = be32(bytes, 4);
        let q = if bytes.len() >= 8 {
            &bytes[8..]
        } else {
            &bytes[..0]
        };
        let ihl = (byte_at(q, 0) & 15) as usize * 4;
        let complete = (q.len() >= 20) & (byte_at(q, 0) >> 4 == 4) & (ihl >= 20) & (ihl <= q.len());
        if !complete {
            self.free_slot(release);
            return true;
        }
        let sender = c.source;
        let destination = Address::V4(be32(q, 16));
        let tos = if code >= 2 { Some(byte_at(q, 1)) } else { None };
        self.redirect_freeing(sender, destination, tos, Address::V4(gateway), release)
    }

    /// One received IPv6 packet (`Message.packet6`). Taken whatever it
    /// holds; when its result does not fit, the engine is left as it was.
    /// Not taken yet: extension headers, Jumbo Payloads, and a Packet Too
    /// Big with discovery on.
    pub(crate) fn packet6(&mut self, packet: B, group: bool) -> bool {
        let p = packet.as_ref();
        // `IpSpec.WellFormed6`.
        if p.len() < 40 {
            return true;
        }
        if p[0] >> 4 != 6 {
            return true;
        }
        let nh = p[6];
        if (be16(p, 4) == 0) & (nh == 0) {
            // A Jumbo Payload is not taken yet.
            return false;
        }
        let limit = 40 + payload_length6(p);
        if limit > p.len() {
            return true;
        }
        let source = be128(p, 8);
        let destination = be128(p, 24);
        if !self.addressed6(source, destination) {
            return true;
        }
        // The walk's first header.
        if nh == 59 {
            return true;
        }
        let extension = (nh == 0) | (nh == 60) | (nh == 43) | (nh == 44);
        if extension {
            return false;
        }
        if nh == 58 {
            if (byte_at(p, 40) == 2) & self.config.discover6 {
                // A Packet Too Big that may change a Path MTU is not taken yet.
                return false;
            }
        }
        let known = (nh == 50) | (nh == 51) | (nh == 58) | self.config.upper6.has(nh);
        if !known {
            // RFC 8200 4: an unrecognized Next Header, Parameter Problem
            // code 1 pointing at it.
            let reportable = self.may_report6(p, limit, group, false);
            if !reportable {
                return true;
            }
            let r = Report {
                ipv6: true,
                kind: 4,
                code: 1,
                pointer: 6,
                invoking: Held {
                    buf: packet,
                    span: Span {
                        start: 0,
                        end: limit,
                    },
                },
            };
            let _ = self.report(r, END);
            return true;
        }
        let _ = self.dispatch6(packet, limit, nh, 40, group, source, destination);
        true
    }

    /// An upper-layer header reached by the walk (`IpSpec.Dispatch6`).
    /// Returns whether the result fit; when it did not, nothing changed.
    #[allow(clippy::too_many_arguments)]
    fn dispatch6(
        &mut self,
        packet: B,
        limit: usize,
        protocol: u8,
        position: usize,
        group: bool,
        source: u128,
        destination: u128,
    ) -> bool {
        let spec = self.spec_dest6(destination);
        let header = Held {
            buf: packet.clone(),
            span: Span {
                start: 0,
                end: position,
            },
        };
        let payload = Held {
            buf: packet.clone(),
            span: Span {
                start: position,
                end: limit,
            },
        };
        if protocol == 58 {
            let kind = byte_at(payload.bytes(), 0);
            let c = Control {
                source: Address::V6(source),
                destination: Address::V6(destination),
                hop_limit: byte_at(packet.as_ref(), 7),
                fragment_header: false,
                spec_dest: spec,
                header,
                bytes: payload,
            };
            if (kind >= 133) & (kind <= 137) {
                return self.emit(Output::Neighbor(c));
            }
            let checked = icmp_checksum_ok(c.bytes.bytes(), Some((source, destination)));
            if !checked {
                return true;
            }
            if c.bytes.len() < 8 {
                return true;
            }
            let known = (kind < 128)
                | (kind == 128)
                | (kind == 129)
                | (kind == 130)
                | (kind == 131)
                | (kind == 132)
                | (kind == 143);
            if !known {
                return true;
            }
            return self.icmp6(c);
        }
        let reportable = self.may_report6(packet.as_ref(), limit, group, false);
        let invoking = Held {
            buf: packet,
            span: Span {
                start: 0,
                end: limit,
            },
        };
        let d = Delivery {
            source: Address::V6(source),
            destination: Address::V6(destination),
            protocol,
            spec_dest: spec,
            reportable,
            header,
            payload,
            invoking,
        };
        if (protocol == 50) | (protocol == 51) {
            return self.emit(Output::Ipsec(d));
        }
        self.deliver(d, END)
    }

    /// A checked ICMPv6 message (`IpSpec.IcmpAction`, IPv6).
    fn icmp6(&mut self, c: Control<B>) -> bool {
        let kind = byte_at(c.bytes.bytes(), 0);
        if kind == 128 {
            return self.echo6(c);
        }
        if kind == 129 {
            return self.emit(Output::IcmpUser(c));
        }
        if kind < 128 {
            return self.transport_error(c, true, END);
        }
        // Multicast Listener messages go to their service.
        self.emit(Output::Icmp(c))
    }

    /// RFC 4443 4.2: Echo Reply (`IpSpec.echoReply6`).
    fn echo6(&mut self, c: Control<B>) -> bool {
        let sender = match c.source {
            Address::V6(a) => a,
            Address::V4(_) => return true,
        };
        if (sender == 0) | (sender == crate::config::LOOPBACK6) {
            return true;
        }
        let to = match c.destination {
            Address::V6(a) => a,
            Address::V4(_) => return true,
        };
        let source = if multicast6(to) | self.config.anycast6(to) {
            match crate::config::first_source6(&self.config) {
                Some(a) => a,
                None => return true,
            }
        } else {
            to
        };
        let bytes = c.bytes.bytes();
        let id_sequence = be32(bytes, 4);
        let start = c.bytes.span.start + 8;
        let data = Held {
            buf: c.bytes.buf.clone(),
            span: Span {
                start,
                end: c.bytes.span.end,
            },
        };
        let o = IcmpOutgoing {
            source: Address::V6(source),
            destination: Address::V6(sender),
            tos: 0,
            hop_limit: self.hop_limit,
            options: Held {
                buf: data.buf.clone(),
                span: Span { start: 0, end: 0 },
            },
            message: IcmpOut {
                kind: 129,
                code: 0,
                rest: id_sequence,
                data,
            },
            fragment: true,
        };
        self.outgoing(o, END)
    }

    /// The transport has no listener for the IPv4 delivery `handle` names
    /// (`Message.portUnreachable4`, with that delivery's datagram as the
    /// packet). Not taken when the handle names no outstanding IPv4
    /// delivery whose datagram is well formed and addressed for `link`: the
    /// spec then has no step.
    pub(crate) fn port_unreachable4(&mut self, handle: Handle, link: LinkCast) -> bool {
        let row = self.delivered_at(handle);
        if !self.row_unreachable_ok4(row, link) {
            return false;
        }
        self.port_unreachable(row, false)
    }

    /// `unreachable_ok4` of the held delivery in row `row`; false when none.
    fn row_unreachable_ok4(&self, row: usize, link: LinkCast) -> bool {
        match self.delivered.get(row) {
            Some(d) => self.unreachable_ok4(d, link),
            None => false,
        }
    }

    /// `unreachable_ok6` of the held delivery in row `row`; false when none.
    fn row_unreachable_ok6(&self, row: usize) -> bool {
        match self.delivered.get(row) {
            Some(d) => self.unreachable_ok6(d),
            None => false,
        }
    }

    /// The checks of `Transition.portUnreachable4` on a held delivery.
    fn unreachable_ok4(&self, d: &Delivery<B>, link: LinkCast) -> bool {
        if d.source.is_v6() {
            return false;
        }
        let p = d.invoking.bytes();
        let lengths = match well_formed4(p) {
            Some(lengths) => lengths,
            None => return false,
        };
        if lengths.1 != p.len() {
            return false;
        }
        self.addressed4(be32(p, 12), be32(p, 16), link)
    }

    /// The same for IPv6 (`Message.portUnreachable6`).
    pub(crate) fn port_unreachable6(&mut self, handle: Handle, group: bool) -> bool {
        let _ = group;
        let row = self.delivered_at(handle);
        if !self.row_unreachable_ok6(row) {
            return false;
        }
        self.port_unreachable(row, true)
    }

    /// The checks of `Transition.portUnreachable6` on a held delivery.
    fn unreachable_ok6(&self, d: &Delivery<B>) -> bool {
        if !d.source.is_v6() {
            return false;
        }
        let p = d.invoking.bytes();
        if p.len() < 40 {
            return false;
        }
        if p[0] >> 4 != 6 {
            return false;
        }
        if (be16(p, 4) == 0) & (p[6] == 0) {
            return false;
        }
        if 40 + payload_length6(p) != p.len() {
            return false;
        }
        self.addressed6(be128(p, 8), be128(p, 24))
    }

    /// The error verdict and the invoking packet of the held delivery in row `row`.
    fn context_at(&self, row: usize) -> Option<(bool, Held<B>)> {
        match self.delivered.get(row) {
            Some(d) => Some(context_of(d)),
            None => None,
        }
    }

    /// Forgets the held delivery in row `row` and reports Port Unreachable
    /// when its verdict allows: with the longest quote, else the shortest.
    /// When neither fits, nothing changes and the message is not taken.
    fn port_unreachable(&mut self, row: usize, ipv6: bool) -> bool {
        let context = match self.context_at(row) {
            Some(context) => context,
            None => return false,
        };
        let reportable = context.0;
        let r = Report {
            ipv6,
            kind: if ipv6 { 1 } else { 3 },
            code: if ipv6 { 4 } else { 3 },
            pointer: 0,
            invoking: context.1,
        };
        if !reportable {
            self.forget(row);
            return true;
        }
        let credit = self.error_credit;
        let long = match self.error_goes(&r, credit, Quote::Longest) {
            Some(octets) => octets,
            None => {
                self.forget(row);
                return true;
            }
        };
        if self.icmp.len() >= Q {
            return false;
        }
        // The context's storage is freed first.
        let freed = self.delivered_charge(row);
        if self.fits_after(long, freed) {
            self.forget(row);
            self.error_action(r, Quote::Longest);
            return true;
        }
        let short = match self.error_goes(&r, credit, Quote::Shortest) {
            Some(octets) => octets,
            None => return false,
        };
        if self.fits_after(short, freed) {
            self.forget(row);
            self.error_action(r, Quote::Shortest);
            return true;
        }
        false
    }
}

fn context_of<B: Clone>(d: &Delivery<B>) -> (bool, Held<B>) {
    (d.reportable, d.invoking.clone())
}

/// The ICMP checks for IPv4 (`IpSpec.ValidIcmp`): checksum, length and a
/// known type other than Source Quench.
pub(crate) fn valid_icmp4(bytes: &[u8]) -> bool {
    if bytes.len() < 8 {
        return false;
    }
    if checksum::internet(bytes) != 0 {
        return false;
    }
    let kind = bytes[0];
    match kind {
        0 | 3 | 5 | 8 | 11 | 12 => true,
        13 | 14 => bytes.len() >= 20,
        17 | 18 => bytes.len() >= 12,
        _ => false,
    }
}

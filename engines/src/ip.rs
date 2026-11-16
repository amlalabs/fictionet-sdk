//! Ethernet and IP endpoint framing, fragment reassembly and control messages.
//!
//! A step consumes at most one frame. Fragment capacities are chosen by the
//! world. Payload buffers are moved, never cloned or copied. Neighbor and ICMP
//! messages go to the world's policy machine after validation. The world owns
//! address assignment, neighbor policy and the choice of outbound MAC address.

use core::net::Ipv6Addr;
use fictionet_codec::{Emit, Fed, Parse, layout::Layout, parse::Span};
use fictionet_core::{Piece, SM, Source, Time, Timers};
use fictionet_protocols::{arp, ethernet, icmp, ip as wire, ndp};

mod reassembly;
use reassembly::Coverage;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Address {
    V4([u8; 4]),
    V6([u8; 16]),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Header,
    Length,
    Capacity,
    Overlap,
    Expired,
    Unsupported,
    Checksum,
    FragmentedNeighbor,
}

/// Facts from the first fragment, or from an unfragmented datagram.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Header {
    pub source: Address,
    pub destination: Address,
    pub protocol: u8,
    pub hop_limit: u8,
    pub traffic_class: u8,
    pub flow_label: u32,
    pub options: [u8; 40],
    pub options_len: usize,
    pub extension_length: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Key {
    source: Address,
    destination: Address,
    identification: u32,
    protocol: u8,
}

enum Fragment<B> {
    Empty,
    Held { offset: usize, bytes: Piece<B> },
}

/// A datagram gives its original buffers in byte order, once each.
pub struct Datagram<B, const F: usize> {
    pub header: Header,
    fragments: [Fragment<B>; F],
    cursor: usize,
    length: usize,
}

impl<B, const F: usize> Datagram<B, F> {
    pub fn len(&self) -> usize {
        self.length
    }

    pub fn is_empty(&self) -> bool {
        self.length == 0
    }
}

impl<B: AsRef<[u8]>, const F: usize> Source<Piece<B>> for Datagram<B, F> {
    fn next(&mut self) -> Option<Piece<B>> {
        let mut found = None;
        let mut at = 0;
        while at < F {
            if let Some(Fragment::Held { offset, .. }) = self.fragments.get(at)
                && *offset == self.cursor
            {
                found = Some(at);
            }
            at = at.saturating_add(1);
        }
        let slot = self.fragments.get_mut(found?)?;
        match core::mem::replace(slot, Fragment::Empty) {
            Fragment::Held { bytes, .. } => {
                self.cursor = self.cursor.checked_add(bytes.len())?;
                Some(bytes)
            }
            Fragment::Empty => None,
        }
    }
}

/// Validated control messages retain their complete datagram, including options.
pub enum Event<B, const F: usize> {
    Datagram(Datagram<B, F>),
    Arp(arp::Packet),
    Icmp {
        header: icmp::Header,
        datagram: Datagram<B, F>,
    },
    Neighbor {
        header: ndp::Header,
        datagram: Datagram<B, F>,
    },
}

pub enum Command {
    SetHopLimit(u8),
}

/// Outbound IP datagrams are not fragmented. Oversize payloads are rejected.
pub struct Send<B> {
    pub source_mac: [u8; 6],
    pub destination_mac: [u8; 6],
    pub header: Header,
    pub identification: u16,
    pub payload: Piece<B>,
}

/// An Ethernet frame excluding padding and the frame check sequence.
pub struct Frame<B> {
    header: [u8; 74],
    length: usize,
    at: usize,
    payload: Option<Piece<B>>,
}

impl<B: AsRef<[u8]>> Source<u8> for Frame<B> {
    fn ready(&self) -> &[u8] {
        if self.at < self.length {
            match self.header.get(self.at..self.length) {
                Some(bytes) => bytes,
                None => &[],
            }
        } else {
            match &self.payload {
                Some(piece) => piece.ready(),
                None => &[],
            }
        }
    }

    fn skip(&mut self, count: usize) {
        if self.at < self.length {
            self.at = self
                .at
                .saturating_add(count.min(self.length.saturating_sub(self.at)));
        } else if let Some(piece) = &mut self.payload {
            piece.skip(count);
        }
    }

    fn next(&mut self) -> Option<u8> {
        if self.at < self.length {
            let byte = *self.header.get(self.at)?;
            self.at = self.at.checked_add(1)?;
            Some(byte)
        } else {
            self.payload.as_mut()?.next()
        }
    }
}

enum State<B, const F: usize> {
    Empty,
    Gathering {
        key: Key,
        coverage: Coverage<F>,
        datagram: Datagram<B, F>,
    },
    Discarding(Key),
}

/// Timers are exclusively owned and use table indices as keys. The timeout is
/// supplied in world clock units; IPv6 requires sixty seconds in those units.
pub struct Ip<B, T, const D: usize, const F: usize> {
    states: [State<B, F>; D],
    timers: T,
    timeout: u64,
    hop_limit: u8,
    out: Option<Result<Event<B, F>, Error>>,
    frame: Option<Result<Frame<B>, Error>>,
}

fn read<P: Parse, B: AsRef<[u8]>>(mut parser: P, bytes: &mut Piece<B>) -> Result<P::Out, Error> {
    parser.step(Time(0), bytes);
    match parser.next() {
        Some(Ok(Fed::Last(value))) => Ok(value),
        _ => Err(Error::Header),
    }
}

fn options(mut bytes: &[u8]) -> Result<(), Error> {
    let mut valid = true;
    while valid && !bytes.is_empty() {
        match bytes.split_first() {
            Some((0, rest)) => bytes = rest,
            Some((kind, rest)) => {
                if kind >> 6 != 0 {
                    valid = false;
                } else {
                    match rest.split_first() {
                        Some((length, data)) => match data.get(usize::from(*length)..) {
                            Some(remaining) => bytes = remaining,
                            None => valid = false,
                        },
                        None => valid = false,
                    }
                }
            }
            None => {}
        }
    }
    if valid {
        Ok(())
    } else {
        Err(Error::Unsupported)
    }
}

fn extension<B: AsRef<[u8]>>(
    kind: wire::ExtensionKind,
    bytes: &mut Piece<B>,
) -> Result<wire::Extension, Error> {
    let beginning = bytes.start();
    let value = read(wire::ReadExtension::new(kind, icmp::Family::V6), bytes)?;
    if let wire::Extension::HopByHop { options: span, .. }
    | wire::Extension::DestinationOptions { options: span, .. } = value
    {
        options(
            span.shifted(beginning)
                .ok_or(Error::Length)?
                .of(bytes.buffer().as_ref())
                .ok_or(Error::Length)?,
        )?;
    }
    Ok(value)
}

impl<B: AsRef<[u8]>, T: Timers<usize>, const D: usize, const F: usize> Ip<B, T, D, F> {
    pub fn new(mut timers: T, timeout: u64, hop_limit: u8) -> Result<Self, Error> {
        if D == 0 || F == 0 || timeout == 0 {
            return Err(Error::Capacity);
        }
        let mut at = 0;
        while at < D {
            timers.cancel(&at);
            at = at.saturating_add(1);
        }
        Ok(Self {
            states: [const { State::Empty }; D],
            timers,
            timeout,
            hop_limit,
            out: None,
            frame: None,
        })
    }

    fn receive(&mut self, now: Time, mut bytes: Piece<B>) -> Result<Option<Event<B, F>>, Error> {
        let link = read(ethernet::Header::parser(), &mut bytes)?;
        let mut kind = link.length_type;
        if kind == 0x8100 {
            read(ethernet::TagControl::parser(), &mut bytes)?;
            kind = read(
                fictionet_codec::parse::Uint::<2, fictionet_codec::parse::Be, u16>::new(),
                &mut bytes,
            )?;
        }
        if kind == 0x0806 {
            return Ok(Some(Event::Arp(read(arp::Packet::parser(), &mut bytes)?)));
        }
        let mut header = Header {
            source: Address::V4([0; 4]),
            destination: Address::V4([0; 4]),
            protocol: 0,
            hop_limit: 0,
            traffic_class: 0,
            flow_label: 0,
            options: [0; 40],
            options_len: 0,
            extension_length: 0,
        };
        let identification;
        let mut offset = 0;
        let mut more = false;
        let mut fragmented = false;
        let mut fragment_header = false;
        if kind == 0x0800 {
            let beginning = bytes.start();
            let value = read(wire::ReadIpv4::new(), &mut bytes)?;
            if bytes.len() < usize::from(value.payload_length) {
                return Err(Error::Length);
            }
            bytes.truncate(usize::from(value.payload_length));
            header.source = Address::V4(value.source);
            header.destination = Address::V4(value.destination);
            header.protocol = value.protocol;
            header.hop_limit = value.ttl;
            header.traffic_class = value.traffic_class;
            header.options_len = value.options.len();
            let options = value.options.shifted(beginning).ok_or(Error::Length)?;
            let original = options.of(bytes.buffer().as_ref()).ok_or(Error::Length)?;
            header
                .options
                .get_mut(..header.options_len)
                .ok_or(Error::Length)?
                .copy_from_slice(original);
            identification = u32::from(value.identification);
            offset = usize::from(value.fragment_offset)
                .checked_mul(8)
                .ok_or(Error::Length)?;
            more = value.more_fragments;
            fragmented = more || offset != 0;
            if value.dont_fragment && fragmented {
                return Err(Error::Header);
            }
            if offset.checked_add(bytes.len()).ok_or(Error::Length)? > 65515 {
                return Err(Error::Length);
            }
        } else if kind == 0x86dd {
            let value = read(wire::Ipv6::parser(), &mut bytes)?;
            if bytes.len() < usize::from(value.payload_length) {
                return Err(Error::Length);
            }
            bytes.truncate(usize::from(value.payload_length));
            header.source = Address::V6(value.source);
            header.destination = Address::V6(value.destination);
            header.protocol = value.next_header;
            header.hop_limit = value.hop_limit;
            header.traffic_class =
                u8::try_from(value.prefix.traffic_class).map_err(|_| Error::Header)?;
            header.flow_label = value.prefix.flow_label;
            let mut id = 0;
            let mut extensions = true;
            let mut first = true;
            let mut failure = None;
            while extensions && failure.is_none() {
                let extension_kind = match header.protocol {
                    wire::protocol::HOP_BY_HOP if first => Some(wire::ExtensionKind::HopByHop),
                    wire::protocol::DEST_OPTIONS => Some(wire::ExtensionKind::DestinationOptions),
                    wire::protocol::FRAGMENT => Some(wire::ExtensionKind::Fragment),
                    _ => None,
                };
                if let Some(extension_kind) = extension_kind {
                    let beginning = bytes.start();
                    match extension(extension_kind, &mut bytes) {
                        Ok(wire::Extension::Fragment {
                            next_header,
                            offset: units,
                            more: remaining,
                            identification: fragment_id,
                        }) => {
                            header.protocol = next_header;
                            offset = usize::from(units).saturating_mul(8);
                            more = remaining;
                            id = fragment_id;
                            fragmented = more || offset != 0;
                            fragment_header = true;
                            extensions = false;
                        }
                        Ok(
                            wire::Extension::HopByHop { next_header, .. }
                            | wire::Extension::DestinationOptions { next_header, .. },
                        ) => {
                            header.protocol = next_header;
                            header.extension_length = bytes
                                .start()
                                .saturating_sub(beginning)
                                .saturating_add(header.extension_length);
                        }
                        Ok(_) => extensions = false,
                        Err(error) => failure = Some(error),
                    }
                    first = false;
                } else {
                    extensions = false;
                }
            }
            if let Some(error) = failure {
                return Err(error);
            }
            identification = id;
        } else {
            return Err(Error::Unsupported);
        }
        let key = Key {
            source: header.source,
            destination: header.destination,
            identification,
            protocol: if matches!(header.source, Address::V4(_)) {
                header.protocol
            } else {
                0
            },
        };
        if !fragmented {
            let mut datagram = Datagram {
                header,
                fragments: [const { Fragment::Empty }; F],
                cursor: 0,
                length: bytes.len(),
            };
            *datagram.fragments.get_mut(0).ok_or(Error::Capacity)? =
                Fragment::Held { offset: 0, bytes };
            return self.deliver(datagram, fragment_header).map(Some);
        }
        let mut found = None;
        let mut vacant = None;
        let mut at = 0;
        while at < D {
            match self.states.get(at) {
                Some(State::Gathering { key: other, .. } | State::Discarding(other))
                    if *other == key =>
                {
                    found = Some(at)
                }
                Some(State::Empty) if vacant.is_none() => vacant = Some(at),
                _ => {}
            }
            at = at.saturating_add(1);
        }
        let index = found.or(vacant).ok_or(Error::Capacity)?;
        let state = self.states.get_mut(index).ok_or(Error::Capacity)?;
        if matches!(state, State::Discarding(_)) {
            return Err(Error::Overlap);
        }
        if matches!(state, State::Empty) {
            let deadline = Time(now.0.checked_add(self.timeout).ok_or(Error::Length)?);
            *state = State::Gathering {
                key,
                coverage: Coverage::new(),
                datagram: Datagram {
                    header,
                    fragments: [const { Fragment::Empty }; F],
                    cursor: 0,
                    length: 0,
                },
            };
            self.timers.set(index, deadline);
        }
        let mut complete = false;
        let mut failure = None;
        if let State::Gathering {
            coverage, datagram, ..
        } = state
        {
            if header.protocol != datagram.header.protocol {
                failure = Some(Error::Header);
            } else {
                let position = coverage.count;
                coverage.step(
                    now,
                    &mut fictionet_core::FromIter(core::iter::once((offset, bytes.len(), more))),
                );
                match coverage.next().ok_or(Error::Capacity)? {
                    Ok(done) => {
                        if let Some(slot) = datagram.fragments.get_mut(position) {
                            *slot = Fragment::Held { offset, bytes };
                            datagram.length = coverage.received;
                            if offset == 0 {
                                datagram.header = header;
                            }
                            complete = done;
                        } else {
                            failure = Some(Error::Capacity);
                        }
                    }
                    Err(error) => failure = Some(error),
                }
            }
        }
        if let Some(error) = failure {
            *state = State::Discarding(key);
            return Err(error);
        }
        if complete {
            self.timers.cancel(&index);
            match core::mem::replace(state, State::Empty) {
                State::Gathering { datagram, .. } => {
                    let overhead = if matches!(datagram.header.source, Address::V4(_)) {
                        20usize
                            .checked_add(datagram.header.options_len)
                            .ok_or(Error::Length)?
                    } else {
                        datagram.header.extension_length
                    };
                    if datagram.len().checked_add(overhead).ok_or(Error::Length)? > 65535 {
                        Err(Error::Length)
                    } else {
                        self.deliver(datagram, true).map(Some)
                    }
                }
                _ => Err(Error::Header),
            }
        } else {
            Ok(None)
        }
    }

    fn deliver(&self, datagram: Datagram<B, F>, fragmented: bool) -> Result<Event<B, F>, Error> {
        let v6 = matches!(datagram.header.source, Address::V6(_));
        if v6
            && matches!(
                datagram.header.protocol,
                wire::protocol::HOP_BY_HOP
                    | wire::protocol::DEST_OPTIONS
                    | wire::protocol::ROUTING
                    | wire::protocol::FRAGMENT
                    | wire::protocol::AUTH
            )
        {
            return Err(Error::Unsupported);
        }
        let control = if v6 {
            wire::protocol::ICMPV6
        } else {
            wire::protocol::ICMP
        };
        if datagram.header.protocol != control {
            return Ok(Event::Datagram(datagram));
        }
        let mut sum = fictionet_codec::checksum::Internet::new();
        if let (Address::V6(source), Address::V6(destination)) =
            (datagram.header.source, datagram.header.destination)
        {
            sum.step(Time(0), &mut Piece::new(&source));
            sum.step(Time(0), &mut Piece::new(&destination));
            sum.step(
                Time(0),
                &mut Piece::new(
                    &u32::try_from(datagram.len())
                        .map_err(|_| Error::Length)?
                        .to_be_bytes(),
                ),
            );
            sum.step(Time(0), &mut Piece::new(&[0, 0, 0, wire::protocol::ICMPV6]));
        }
        let mut cursor = 0;
        let mut at = 0;
        let mut parser = icmp::Header::parser(if v6 {
            icmp::Family::V6
        } else {
            icmp::Family::V4
        });
        let mut valid = true;
        let mut fragment_at = 0;
        while at < F && valid {
            if fragment_at < F {
                if let Some(Fragment::Held { offset, bytes }) = datagram.fragments.get(fragment_at)
                    && *offset == cursor
                {
                    sum.step(Time(0), &mut Piece::new(bytes.as_ref()));
                    parser.step(Time(0), &mut Piece::new(bytes.as_ref()));
                    match cursor.checked_add(bytes.len()) {
                        Some(end) => cursor = end,
                        None => valid = false,
                    }
                }
                fragment_at = fragment_at.saturating_add(1);
            } else {
                fragment_at = 0;
                at = at.saturating_add(1);
            }
        }
        if !valid {
            return Err(Error::Length);
        }
        if sum.value() != 0 {
            return Err(Error::Checksum);
        }
        let first = datagram
            .fragments
            .iter()
            .find_map(|fragment| match fragment {
                Fragment::Held { offset: 0, bytes } => bytes.as_ref().first().copied(),
                _ => None,
            });
        if v6 && matches!(first, Some(133..=137)) {
            if fragmented {
                return Err(Error::FragmentedNeighbor);
            }
            let (Address::V6(source), Address::V6(destination)) =
                (datagram.header.source, datagram.header.destination)
            else {
                return Err(Error::Header);
            };
            let mut message = ndp::Message::new(ndp::Envelope {
                source: Ipv6Addr::from(source),
                destination: Ipv6Addr::from(destination),
                hop_limit: datagram.header.hop_limit,
            })
            .map_err(|_| Error::Header)?;
            let mut header = None;
            let mut failure = false;
            let mut fragment_at = 0;
            let mut byte_at = 0;
            while fragment_at < F && !failure {
                match datagram.fragments.get(fragment_at) {
                    Some(Fragment::Held { bytes, .. }) if byte_at < bytes.len() => {
                        match bytes.as_ref().get(byte_at..) {
                            Some(unread) => {
                                let mut piece = Piece::new(unread);
                                message.step(Time(0), &mut piece);
                                match byte_at.checked_add(piece.start()) {
                                    Some(next) => byte_at = next,
                                    None => failure = true,
                                }
                                match message.next() {
                                    Some(Ok(Fed::More(ndp::Event::Header(value)))) => {
                                        header = Some(value)
                                    }
                                    Some(Err(_)) | None => failure = true,
                                    _ => {}
                                }
                            }
                            None => failure = true,
                        }
                    }
                    _ => {
                        fragment_at = fragment_at.saturating_add(1);
                        byte_at = 0;
                    }
                }
            }
            if failure {
                return Err(Error::Header);
            }
            message.end().map_err(|_| Error::Header)?;
            Ok(Event::Neighbor {
                header: header.ok_or(Error::Header)?,
                datagram,
            })
        } else {
            match parser.next() {
                Some(Ok(Fed::Last(header))) => Ok(Event::Icmp { header, datagram }),
                _ => Err(Error::Header),
            }
        }
    }
}

impl<B: AsRef<[u8]>, T: Timers<usize>, const D: usize, const F: usize> SM<Piece<B>>
    for Ip<B, T, D, F>
{
    fn step<I: Source<Piece<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        if self.out.is_some() {
            return self.timers.next_deadline();
        }
        if let Some(index) = self.timers.pop_due(now) {
            if let Some(state) = self.states.get_mut(index) {
                *state = State::Empty;
            }
            self.out = Some(Err(Error::Expired));
            return Some(now);
        }
        if let Some(bytes) = inputs.next() {
            match self.receive(now, bytes) {
                Ok(Some(event)) => self.out = Some(Ok(event)),
                Ok(None) => {}
                Err(error) => self.out = Some(Err(error)),
            }
            Some(now)
        } else {
            self.timers.next_deadline()
        }
    }
}

impl<B, T, const D: usize, const F: usize> SM<Command> for Ip<B, T, D, F> {
    fn step<I: Source<Command>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        match inputs.next() {
            Some(Command::SetHopLimit(value)) => {
                self.hop_limit = value;
                Some(now)
            }
            None => None,
        }
    }
}

impl<B, T, const D: usize, const F: usize> Source<Result<Event<B, F>, Error>> for Ip<B, T, D, F> {
    fn next(&mut self) -> Option<Result<Event<B, F>, Error>> {
        self.out.take()
    }
}

impl<B: AsRef<[u8]>, T: Timers<usize>, const D: usize, const F: usize> SM<Send<B>>
    for Ip<B, T, D, F>
{
    fn step<I: Source<Send<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        if self.frame.is_some() {
            return None;
        }
        if let Some(send) = inputs.next() {
            self.frame = Some(self.send(send));
            Some(now)
        } else {
            None
        }
    }
}

impl<B, T, const D: usize, const F: usize> Source<Result<Frame<B>, Error>> for Ip<B, T, D, F> {
    fn next(&mut self) -> Option<Result<Frame<B>, Error>> {
        self.frame.take()
    }
}

impl<B: AsRef<[u8]>, T: Timers<usize>, const D: usize, const F: usize> SM<arp::Packet>
    for Ip<B, T, D, F>
{
    fn step<I: Source<arp::Packet>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        if self.frame.is_some() {
            return None;
        }
        if let Some(packet) = inputs.next() {
            self.frame = Some(self.send_arp(packet));
            Some(now)
        } else {
            None
        }
    }
}

impl<B: AsRef<[u8]>, T: Timers<usize>, const D: usize, const F: usize> Ip<B, T, D, F> {
    fn send_arp(&self, packet: arp::Packet) -> Result<Frame<B>, Error> {
        let mut header = [0; 74];
        let destination = if packet.operation == 1 {
            [255; 6]
        } else {
            packet.target_mac
        };
        let mut link = ethernet::Header::emitter(
            &ethernet::Header {
                source: packet.sender_mac,
                destination,
                length_type: 0x0806,
            },
            &[],
        )
        .map_err(|_| Error::Header)?;
        let (used, done) = link.emit(&mut header);
        if !done {
            return Err(Error::Capacity);
        }
        let mut message = arp::Packet::emitter(&packet, &[]).map_err(|_| Error::Header)?;
        let (count, done) = message.emit(header.get_mut(used..).ok_or(Error::Capacity)?);
        if !done {
            return Err(Error::Capacity);
        }
        Ok(Frame {
            header,
            length: used.checked_add(count).ok_or(Error::Length)?,
            at: 0,
            payload: None,
        })
    }

    fn send(&self, send: Send<B>) -> Result<Frame<B>, Error> {
        let mut header = [0; 74];
        let length_type = match send.header.source {
            Address::V4(_) => 0x0800,
            Address::V6(_) => 0x86dd,
        };
        let mut link = ethernet::Header::emitter(
            &ethernet::Header {
                source: send.source_mac,
                destination: send.destination_mac,
                length_type,
            },
            &[],
        )
        .map_err(|_| Error::Header)?;
        let (used, done) = link.emit(&mut header);
        if !done {
            return Err(Error::Capacity);
        }
        let payload_length = u16::try_from(send.payload.len()).map_err(|_| Error::Length)?;
        let output = header.get_mut(used..).ok_or(Error::Capacity)?;
        let (count, done) = match (send.header.source, send.header.destination) {
            (Address::V4(source), Address::V4(destination)) => {
                let mut ip = wire::PutIpv4::new(
                    wire::Ipv4 {
                        source,
                        destination,
                        traffic_class: send.header.traffic_class,
                        payload_length,
                        identification: send.identification,
                        dont_fragment: true,
                        more_fragments: false,
                        fragment_offset: 0,
                        ttl: self.hop_limit,
                        protocol: send.header.protocol,
                        options: Span {
                            start: 0,
                            end: send.header.options_len,
                        },
                    },
                    &send.header.options,
                )
                .map_err(|_| Error::Header)?;
                ip.emit(output)
            }
            (Address::V6(source), Address::V6(destination)) => {
                if send.header.options_len != 0 || send.header.extension_length != 0 {
                    return Err(Error::Unsupported);
                }
                let mut ip = wire::Ipv6::emitter(
                    &wire::Ipv6 {
                        source,
                        destination,
                        payload_length,
                        next_header: send.header.protocol,
                        hop_limit: self.hop_limit,
                        prefix: wire::Ipv6Prefix {
                            version: 6,
                            traffic_class: u32::from(send.header.traffic_class),
                            flow_label: send.header.flow_label,
                        },
                    },
                    &[],
                )
                .map_err(|_| Error::Header)?;
                ip.emit(output)
            }
            _ => return Err(Error::Header),
        };
        if !done {
            return Err(Error::Capacity);
        }
        Ok(Frame {
            header,
            length: used.checked_add(count).ok_or(Error::Length)?,
            at: 0,
            payload: Some(send.payload),
        })
    }
}

#[cfg(test)]
mod tests;

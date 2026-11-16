use super::*;
use core::net::Ipv6Addr;
use fictionet_codec::{Emit, Fed, Parse, layout::Layout, parse::Span};
use fictionet_protocols::{ethernet, icmp, ndp};

pub(super) fn read<P: Parse, B: AsRef<[u8]>>(mut parser: P, bytes: &mut Piece<B>) -> Result<P::Out, Error> {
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

fn decode<B: AsRef<[u8]>>(mut bytes: Piece<B>) -> Result<Heard<B>, Error> {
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
            return Ok(Heard::Arp(read(arp::Packet::parser(), &mut bytes)?));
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
        Ok(Heard::Packet { header, identification, offset, more, fragmented, fragment_header, bytes })
}

fn deliver<B: AsRef<[u8]>, const F: usize>(datagram: Datagram<B, F>, fragmented: bool) -> Result<Event<B, F>, Error> {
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
        let mut sum = wire::checksum::Checksum::new();
        if let (Address::V6(source), Address::V6(destination)) =
            (datagram.header.source, datagram.header.destination)
        {
            sum.add(&source);
            sum.add(&destination);
            sum.add(
                &u32::try_from(datagram.len())
                    .map_err(|_| Error::Length)?
                    .to_be_bytes(),
            );
            sum.add(&[0, 0, 0, wire::protocol::ICMPV6]);
        }
        let mut cursor = 0;
        let mut at = 0;
        let mut parser = icmp::Header::parser(if v6 {
            icmp::Family::V6
        } else {
            icmp::Family::V4
        });
        let mut valid = true;
        while at < F && valid {
            match checksum_fragments(&datagram.fragments, &mut sum, &mut parser, cursor) {
                Ok(end) => cursor = end,
                Err(_) => valid = false,
            }
            at = at.saturating_add(1);
        }
        if !valid {
            return Err(Error::Length);
        }
        if sum.finish() != 0 {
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
            let mut fragment_index = 0usize;
            while fragment_index < F {
                if let Some(Fragment::Held { bytes, .. }) = datagram.fragments.get(fragment_index) {
                    match neighbor_piece(&mut message, bytes.as_ref()) {
                        Ok(Some(value)) => header = Some(value),
                        Ok(None) => {},
                        Err(_) => failure = true,
                    }
                }
                fragment_index = fragment_index.saturating_add(1);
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

    fn send_arp<B>(packet: arp::Packet) -> Result<Frame<B>, Error> {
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

    fn send<B: AsRef<[u8]>>(hop_limit: u8, send: Send<B>) -> Result<Frame<B>, Error> {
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
                        ttl: hop_limit,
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
                        hop_limit: hop_limit,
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

impl<B: AsRef<[u8]>, T: Timers<usize>, const D: usize, const F: usize> Takes<Piece<B>> for Ip<B, T, D, F> {
    fn room(&self) -> bool { Takes::<Result<Heard<B>, Error>>::room(self) }
    fn take(&mut self, now: Time, bytes: Piece<B>) { Takes::take(self, now, decode(bytes)); }
}
impl<B: AsRef<[u8]>, T: Timers<usize>, const D: usize, const F: usize> SM<Piece<B>> for Ip<B, T, D, F> {
    fn step<I: Source<Piece<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> { drive(self, now, inputs) }
}
impl<B: AsRef<[u8]>, T: Timers<usize>, const D: usize, const F: usize> Takes<Send<B>> for Ip<B, T, D, F> {
    fn room(&self) -> bool { self.frame.is_none() }
    fn take(&mut self, now: Time, value: Send<B>) {
        Takes::take(self, now, send(self.hop_limit, value));
    }
}
impl<B: AsRef<[u8]>, T: Timers<usize>, const D: usize, const F: usize> SM<Send<B>> for Ip<B, T, D, F> {
    fn step<I: Source<Send<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> { drive(self, now, inputs) }
}
impl<B: AsRef<[u8]>, T: Timers<usize>, const D: usize, const F: usize> Takes<arp::Packet> for Ip<B, T, D, F> {
    fn room(&self) -> bool { self.frame.is_none() }
    fn take(&mut self, now: Time, value: arp::Packet) {
        Takes::take(self, now, send_arp(value));
    }
}
impl<B: AsRef<[u8]>, T: Timers<usize>, const D: usize, const F: usize> SM<arp::Packet> for Ip<B, T, D, F> {
    fn step<I: Source<arp::Packet>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> { drive(self, now, inputs) }
}
impl<B: AsRef<[u8]>, T, const D: usize, const F: usize> Source<Result<Event<B, F>, Error>> for Ip<B, T, D, F> {
    fn next(&mut self) -> Option<Result<Event<B, F>, Error>> {
        Some(match self.take_said()? {
            Ok(Said::Arp(packet)) => Ok(Event::Arp(packet)),
            Ok(Said::Datagram(datagram, fragmented)) => deliver(datagram, fragmented),
            Err(error) => Err(error),
        })
    }
}

fn checksum_fragments<B: AsRef<[u8]>, P: Parse>(
    fragments: &[Fragment<B>], sum: &mut wire::checksum::Checksum, parser: &mut P, mut cursor: usize,
) -> Result<usize, Error> {
    let mut index = 0usize;
    while index < fragments.len() {
        if let Some(Fragment::Held { offset, bytes }) = fragments.get(index)
            && *offset == cursor
        {
            sum.add(bytes.as_ref());
            parser.step(Time(0), &mut Piece::new(bytes.as_ref()));
            cursor = cursor.checked_add(bytes.len()).ok_or(Error::Length)?;
        }
        index = index.saturating_add(1);
    }
    Ok(cursor)
}
fn neighbor_piece(message: &mut ndp::Message, bytes: &[u8]) -> Result<Option<ndp::Header>, Error> {
    let mut piece = Piece::new(bytes);
    let mut header = None;
    let mut failure = false;
    while !piece.is_empty() && !failure {
        message.step(Time(0), &mut piece);
        match message.next() {
            Some(Ok(Fed::More(ndp::Event::Header(value)))) => header = Some(value),
            Some(Err(_)) | None => failure = true,
            _ => {},
        }
    }
    if failure { Err(Error::Header) } else { Ok(header) }
}

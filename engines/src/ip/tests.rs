use super::*;
use fictionet_core::{FromIter, TimerList};

fn header() -> Header {
    Header {
        source: Address::V4([192, 0, 2, 1]),
        destination: Address::V4([192, 0, 2, 2]),
        protocol: wire::protocol::UDP,
        hop_limit: 64,
        traffic_class: 0,
        flow_label: 0,
        options: [0; 40],
        options_len: 0,
        extension_length: 0,
    }
}

fn fragment(payload: &[u8], offset: u16, more: bool, id: u16) -> Result<([u8; 128], usize), Error> {
    let mut bytes = [0; 128];
    let mut ethernet = ethernet::Header::emitter(
        &ethernet::Header {
            source: [2; 6],
            destination: [4; 6],
            length_type: 0x0800,
        },
        &[],
    )
    .map_err(|_| Error::Header)?;
    let (link, _) = ethernet.emit(&mut bytes);
    let mut ip = wire::PutIpv4::new(
        wire::Ipv4 {
            source: [192, 0, 2, 1],
            destination: [192, 0, 2, 2],
            traffic_class: 0,
            payload_length: u16::try_from(payload.len()).map_err(|_| Error::Length)?,
            identification: id,
            dont_fragment: false,
            more_fragments: more,
            fragment_offset: offset,
            ttl: 64,
            protocol: wire::protocol::UDP,
            options: Span::EMPTY,
        },
        &[],
    )
    .map_err(|_| Error::Header)?;
    let (ip_len, _) = ip.emit(bytes.get_mut(link..).ok_or(Error::Length)?);
    let start = link.checked_add(ip_len).ok_or(Error::Length)?;
    let end = start.checked_add(payload.len()).ok_or(Error::Length)?;
    bytes
        .get_mut(start..end)
        .ok_or(Error::Length)?
        .copy_from_slice(payload);
    Ok((bytes, end))
}

#[test]
fn every_fragment_order_reconstructs_the_original_without_copying() -> Result<(), Error> {
    let original = core::array::from_fn::<_, 37, _>(|at| at as u8);
    let fragments = [
        fragment(original.get(..16).ok_or(Error::Length)?, 0, true, 1)?,
        fragment(original.get(16..32).ok_or(Error::Length)?, 2, true, 1)?,
        fragment(original.get(32..).ok_or(Error::Length)?, 4, false, 1)?,
    ];
    for order in [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ] {
        let mut engine = Ip::<&[u8], _, 2, 4>::new(TimerList::default(), 60, 64)?;
        for index in order {
            let (backing, length) = fragments.get(index).ok_or(Error::Length)?;
            let bytes = backing.get(..*length).ok_or(Error::Length)?;
            engine.step(Time(0), &mut FromIter(core::iter::once(Piece::new(bytes))));
        }
        let output: Result<Event<_, 4>, Error> = engine.next().ok_or(Error::Header)?;
        let Event::Datagram(mut datagram) = output? else {
            return Err(Error::Header);
        };
        assert!(datagram.len() == original.len());
        let mut at = 0;
        while let Some(piece) = datagram.next() {
            let input = fragments
                .iter()
                .any(|(backing, _)| piece.buffer().as_ptr() == backing.as_ptr());
            assert!(input, "each piece retains its input buffer");
            for byte in piece.as_ref() {
                assert!(
                    Some(byte) == original.get(at),
                    "reassembly preserves each original byte"
                );
                at = at.checked_add(1).ok_or(Error::Length)?;
            }
        }
        assert!(at == original.len(), "no byte is duplicated or omitted");
        assert!(datagram.next().is_none(), "delivery happens once");
    }
    Ok(())
}

#[test]
fn an_overlap_discards_the_assembly_and_later_fragments_until_expiry() -> Result<(), Error> {
    let data = [5; 24];
    for reversed in [false, true] {
        let first = fragment(data.get(..16).ok_or(Error::Length)?, 0, true, 7)?;
        let overlap = fragment(data.get(8..).ok_or(Error::Length)?, 1, true, 7)?;
        let last = fragment(data.get(16..).ok_or(Error::Length)?, 2, false, 7)?;
        let mut engine = Ip::<&[u8], _, 1, 4>::new(TimerList::default(), 60, 64)?;
        for item in if reversed {
            [&overlap, &first]
        } else {
            [&first, &overlap]
        } {
            engine.step(
                Time(0),
                &mut FromIter(core::iter::once(Piece::new(
                    item.0.get(..item.1).ok_or(Error::Length)?,
                ))),
            );
        }
        let output: Result<Event<_, 4>, Error> = engine.next().ok_or(Error::Header)?;
        assert!(matches!(output, Err(Error::Overlap)));
        engine.step(
            Time(1),
            &mut FromIter(core::iter::once(Piece::new(
                last.0.get(..last.1).ok_or(Error::Length)?,
            ))),
        );
        let output: Result<Event<_, 4>, Error> = engine.next().ok_or(Error::Header)?;
        assert!(
            matches!(output, Err(Error::Overlap)),
            "discarding cannot restart an assembly"
        );
        engine.step(Time(60), &mut FromIter(core::iter::empty::<Piece<&[u8]>>()));
        let output: Result<Event<_, 4>, Error> = engine.next().ok_or(Error::Header)?;
        assert!(matches!(output, Err(Error::Expired)));
    }
    Ok(())
}

#[test]
fn accepting_an_overlapping_fragment_breaks_the_reassembly_property() -> Result<(), Error> {
    let original = [7; 24];
    let attacker = [9; 16];
    let first = fragment(original.get(..16).ok_or(Error::Length)?, 0, true, 3)?;
    let overlap = fragment(&attacker, 1, false, 3)?;
    let mut engine = Ip::<&[u8], _, 1, 4>::new(TimerList::default(), 60, 64)?;
    for (bytes, length) in [&first, &overlap] {
        engine.step(
            Time(0),
            &mut FromIter(core::iter::once(Piece::new(
                bytes.get(..*length).ok_or(Error::Length)?,
            ))),
        );
    }
    let result: Result<Event<_, 4>, Error> = engine.next().ok_or(Error::Header)?;
    assert!(matches!(result, Err(Error::Overlap)));
    // The accepting control applies both payloads at their advertised offsets.
    let mut accepted = [0; 24];
    for ((bytes, length), offset) in [(&first, 0usize), (&overlap, 8)] {
        let mut piece = Piece::new(bytes.get(..*length).ok_or(Error::Length)?);
        read(ethernet::Header::parser(), &mut piece)?;
        read(wire::ReadIpv4::new(), &mut piece)?;
        let payload = piece.as_ref();
        let end = offset.checked_add(payload.len()).ok_or(Error::Length)?;
        accepted
            .get_mut(offset..end)
            .ok_or(Error::Length)?
            .copy_from_slice(payload);
    }
    assert!(
        accepted.iter().zip(original.iter()).any(|(a, b)| a != b),
        "accepting overlap violates byte preservation"
    );
    Ok(())
}

#[test]
fn coverage_rejects_conflicting_ends_and_unrepresentable_ranges_transactionally()
-> Result<(), Error> {
    let mut coverage = Coverage::<4>::new();
    assert!(!{
        coverage.step(
            Time(0),
            &mut fictionet_core::FromIter(core::iter::once((8, 8, false))),
        );
        coverage.next().ok_or(Error::Capacity)?
    }?);
    for (offset, length, more) in [
        (16, 8, true),
        (0, 24, false),
        (usize::MAX, 1, false),
        (0, 7, true),
    ] {
        let before = coverage;
        assert!(
            {
                coverage.step(
                    Time(0),
                    &mut fictionet_core::FromIter(core::iter::once((offset, length, more))),
                );
                coverage.next().ok_or(Error::Capacity)?
            }
            .is_err()
        );
        assert!(
            coverage.count == before.count
                && coverage.received == before.received
                && coverage.end == before.end
        );
        assert!(coverage.ranges == before.ranges);
    }
    assert!({
        coverage.step(
            Time(0),
            &mut fictionet_core::FromIter(core::iter::once((0, 8, true))),
        );
        coverage.next().ok_or(Error::Capacity)?
    }?);
    Ok(())
}

#[test]
fn backpressure_preserves_the_next_input_and_controls_remain_live() -> Result<(), Error> {
    let (bytes, length) = fragment(&[7; 8], 0, false, 1)?;
    let mut engine = Ip::<&[u8], _, 1, 2>::new(TimerList::default(), 60, 64)?;
    let input = bytes.get(..length).ok_or(Error::Length)?;
    let mut source = FromIter([Piece::new(input), Piece::new(input)].into_iter());
    engine.step(Time(0), &mut source);
    engine.step(Time(0), &mut source);
    assert!(
        source.0.len() > 0,
        "an occupied output prevents pulling another frame"
    );
    engine.step(
        Time(0),
        &mut FromIter(core::iter::once(Command::SetHopLimit(17))),
    );
    engine.step(
        Time(0),
        &mut FromIter(core::iter::once(Send {
            source_mac: [2; 6],
            destination_mac: [4; 6],
            header: header(),
            identification: 1,
            payload: Piece::new(&[7; 8][..]),
        })),
    );
    let frame: Result<Frame<_>, Error> = engine.next().ok_or(Error::Header)?;
    let mut frame = frame?;
    let link = ethernet::Header::parser();
    let _ = read_source(link, &mut frame)?;
    let ip = read_source(wire::ReadIpv4::new(), &mut frame)?;
    assert!(
        ip.ttl == engine.hop_limit,
        "the command controls newly emitted headers"
    );
    Ok(())
}

fn read_source<P: Parse, I: Source<u8>>(mut parser: P, bytes: &mut I) -> Result<P::Out, Error> {
    parser.step(Time(0), bytes);
    match parser.next() {
        Some(Ok(Fed::Last(value))) => Ok(value),
        _ => Err(Error::Header),
    }
}

fn fragment_v6(
    payload: &[u8],
    offset: u16,
    more: bool,
    id: u32,
    protocol: u8,
) -> Result<([u8; 128], usize), Error> {
    let mut bytes = [0; 128];
    let mut link = ethernet::Header::emitter(
        &ethernet::Header {
            source: [2; 6],
            destination: [4; 6],
            length_type: 0x86dd,
        },
        &[],
    )
    .map_err(|_| Error::Header)?;
    let (a, _) = link.emit(&mut bytes);
    let mut ip = wire::Ipv6::emitter(
        &wire::Ipv6 {
            prefix: wire::Ipv6Prefix {
                version: 6,
                traffic_class: 17,
                flow_label: 0,
            },
            payload_length: u16::try_from(payload.len().checked_add(8).ok_or(Error::Length)?)
                .map_err(|_| Error::Length)?,
            next_header: wire::protocol::FRAGMENT,
            hop_limit: 255,
            source: Ipv6Addr::LOCALHOST.octets(),
            destination: Ipv6Addr::LOCALHOST.octets(),
        },
        &[],
    )
    .map_err(|_| Error::Header)?;
    let (b, _) = ip.emit(bytes.get_mut(a..).ok_or(Error::Length)?);
    let mut extension = wire::PutExtension::new(
        wire::Extension::Fragment {
            next_header: protocol,
            offset,
            more,
            identification: id,
        },
        &[],
        icmp::Family::V6,
    )
    .map_err(|_| Error::Header)?;
    let start = a.checked_add(b).ok_or(Error::Length)?;
    let (c, _) = extension.emit(bytes.get_mut(start..).ok_or(Error::Length)?);
    let start = start.checked_add(c).ok_or(Error::Length)?;
    let end = start.checked_add(payload.len()).ok_or(Error::Length)?;
    bytes
        .get_mut(start..end)
        .ok_or(Error::Length)?
        .copy_from_slice(payload);
    Ok((bytes, end))
}

#[test]
fn ipv6_reassembly_is_order_independent_and_atomic_fragments_are_independent() -> Result<(), Error>
{
    let original = [4; 21];
    let fragments = [
        fragment_v6(
            original.get(..8).ok_or(Error::Length)?,
            0,
            true,
            1,
            wire::protocol::UDP,
        )?,
        fragment_v6(
            original.get(8..16).ok_or(Error::Length)?,
            1,
            true,
            1,
            wire::protocol::UDP,
        )?,
        fragment_v6(
            original.get(16..).ok_or(Error::Length)?,
            2,
            false,
            1,
            wire::protocol::UDP,
        )?,
    ];
    for order in [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ] {
        let mut engine = Ip::<&[u8], _, 1, 4>::new(TimerList::default(), 60, 64)?;
        for index in order {
            let (bytes, length) = fragments.get(index).ok_or(Error::Length)?;
            engine.step(
                Time(0),
                &mut FromIter(core::iter::once(Piece::new(
                    bytes.get(..*length).ok_or(Error::Length)?,
                ))),
            );
        }
        let result: Result<Event<_, 4>, Error> = engine.next().ok_or(Error::Header)?;
        let Event::Datagram(mut datagram) = result? else {
            return Err(Error::Header);
        };
        let mut cursor = 0;
        while let Some(piece) = datagram.next() {
            for byte in piece.as_ref() {
                assert!(original.get(cursor) == Some(byte));
                cursor = cursor.checked_add(1).ok_or(Error::Length)?;
            }
        }
        assert!(cursor == original.len());
    }
    let first = fragments.first().ok_or(Error::Length)?;
    let atomic = fragment_v6(&original, 0, false, 1, wire::protocol::UDP)?;
    let mut engine = Ip::<&[u8], _, 1, 4>::new(TimerList::default(), 60, 64)?;
    for (bytes, length) in [first, &atomic] {
        engine.step(
            Time(0),
            &mut FromIter(core::iter::once(Piece::new(
                bytes.get(..*length).ok_or(Error::Length)?,
            ))),
        );
    }
    let result: Result<Event<_, 4>, Error> = engine.next().ok_or(Error::Header)?;
    assert!(
        matches!(result, Ok(Event::Datagram(_))),
        "an atomic fragment bypasses an existing assembly with the same identity"
    );
    Ok(())
}

#[test]
fn neighbor_messages_are_checked_before_delivery_and_atomic_fragments_are_rejected()
-> Result<(), Error> {
    let envelope = ndp::Envelope {
        source: Ipv6Addr::LOCALHOST,
        destination: Ipv6Addr::LOCALHOST,
        hop_limit: 255,
    };
    let mut body = [0; 32];
    let mut emitter = ndp::PutMessage::new(
        envelope,
        ndp::Header::NeighborSolicitation {
            target: Ipv6Addr::LOCALHOST,
        },
        &[],
    )
    .map_err(|_| Error::Header)?;
    let (length, done) = emitter.emit(&mut body);
    assert!(done);
    let message = body.get(..length).ok_or(Error::Length)?;
    let atomic = fragment_v6(message, 0, false, 1, wire::protocol::ICMPV6)?;
    let mut engine = Ip::<&[u8], _, 1, 4>::new(TimerList::default(), 60, 64)?;
    engine.step(
        Time(0),
        &mut FromIter(core::iter::once(Piece::new(
            atomic.0.get(..atomic.1).ok_or(Error::Length)?,
        ))),
    );
    let result: Result<Event<_, 4>, Error> = engine.next().ok_or(Error::Header)?;
    assert!(matches!(result, Err(Error::FragmentedNeighbor)));
    let mut sender = Ip::<&[u8], _, 1, 4>::new(TimerList::default(), 60, 255)?;
    let mut outbound = header();
    outbound.source = Address::V6(envelope.source.octets());
    outbound.destination = Address::V6(envelope.destination.octets());
    outbound.protocol = wire::protocol::ICMPV6;
    sender.step(
        Time(0),
        &mut FromIter(core::iter::once(Send {
            source_mac: [2; 6],
            destination_mac: [4; 6],
            header: outbound,
            identification: 0,
            payload: Piece::new(message),
        })),
    );
    let result: Result<Frame<_>, Error> = sender.next().ok_or(Error::Header)?;
    let mut frame = result?;
    let mut encoded = [0; 128];
    let mut length = 0;
    while let Some(byte) = frame.next() {
        *encoded.get_mut(length).ok_or(Error::Length)? = byte;
        length = length.checked_add(1).ok_or(Error::Length)?;
    }
    engine.step(
        Time(0),
        &mut FromIter(core::iter::once(Piece::new(
            encoded.get(..length).ok_or(Error::Length)?,
        ))),
    );
    let result: Result<Event<_, 4>, Error> = engine.next().ok_or(Error::Header)?;
    assert!(matches!(result, Ok(Event::Neighbor { .. })));
    let mut corrupted = encoded;
    *corrupted
        .get_mut(length.checked_sub(1).ok_or(Error::Length)?)
        .ok_or(Error::Length)? ^= 1;
    engine.step(
        Time(0),
        &mut FromIter(core::iter::once(Piece::new(
            corrupted.get(..length).ok_or(Error::Length)?,
        ))),
    );
    let result: Result<Event<_, 4>, Error> = engine.next().ok_or(Error::Header)?;
    assert!(
        matches!(result, Err(Error::Checksum)),
        "corrupt control messages never reach policy"
    );
    Ok(())
}

#[test]
fn every_truncation_is_rejected_without_a_partial_datagram() -> Result<(), Error> {
    let (bytes, length) = fragment(&[3; 16], 0, false, 1)?;
    for cut in 0..length {
        let mut engine = Ip::<&[u8], _, 1, 2>::new(TimerList::default(), 60, 64)?;
        engine.step(
            Time(0),
            &mut FromIter(core::iter::once(Piece::new(
                bytes.get(..cut).ok_or(Error::Length)?,
            ))),
        );
        let result: Result<Event<_, 2>, Error> = engine.next().ok_or(Error::Header)?;
        assert!(result.is_err());
    }
    Ok(())
}

#[test]
fn arp_transmission_preserves_the_request_or_reply_and_addresses_the_link() -> Result<(), Error> {
    for operation in [1, 2] {
        let packet = arp::Packet {
            hardware: arp::HARDWARE_ETHERNET,
            protocol: arp::PROTOCOL_IPV4,
            hardware_len: 6,
            protocol_len: 4,
            operation,
            sender_mac: [2; 6],
            sender_ip: [192, 0, 2, 1],
            target_mac: [4; 6],
            target_ip: [192, 0, 2, 2],
        };
        let mut engine = Ip::<&[u8], _, 1, 2>::new(TimerList::default(), 60, 64)?;
        engine.step(Time(0), &mut FromIter(core::iter::once(packet)));
        let result: Result<Frame<_>, Error> = engine.next().ok_or(Error::Header)?;
        let mut frame = result?;
        let link = read_source(ethernet::Header::parser(), &mut frame)?;
        let decoded = read_source(arp::Packet::parser(), &mut frame)?;
        assert!(decoded == packet, "ARP fields survive Ethernet framing");
        assert!(link.source == packet.sender_mac);
        assert!(
            link.destination
                == if operation == 1 {
                    [255; 6]
                } else {
                    packet.target_mac
                }
        );
        assert!(
            frame.next().is_none(),
            "the frame ends at the end of its ARP message"
        );
    }
    Ok(())
}

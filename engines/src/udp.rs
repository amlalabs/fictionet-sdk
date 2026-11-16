//! IPv4 UDP dispatch and sending with one pending datagram per neighbor.
//! IP supplies reassembled packets and decides whether an ICMP reply is allowed.
//! Full places drop incoming datagrams and count the loss. No timers or allocation.

use fictionet_codec::Fed;
use fictionet_codec::checksum::Internet;
use fictionet_core::{Piece, SM, Source, Time};
use fictionet_protocols::udp::{HEADER_LEN, Header};

/// An IP payload beginning at its UDP header. Buffers move without cloning.
pub struct Datagram<B> {
    pub source: [u8; 4],
    pub destination: [u8; 4],
    pub bytes: Piece<B>,
    pub reply_allowed: bool,
}

pub enum IpInput<B> {
    Datagram(Datagram<B>),
}

pub enum Command<B> {
    Send {
        source: [u8; 4],
        destination: [u8; 4],
        source_port: u16,
        destination_port: u16,
        payload: Piece<B>,
    },
}

pub enum Event<B> {
    Received {
        source: [u8; 4],
        destination: [u8; 4],
        header: Header,
        payload: Piece<B>,
    },
}

pub enum IpOutput<B> {
    /// The UDP header followed by the owned payload, without copying the payload.
    Send {
        source: [u8; 4],
        destination: [u8; 4],
        header: [u8; HEADER_LEN],
        payload: Piece<B>,
    },
    /// IP supplies its retained IP header for the ICMP quote.
    PortUnreachable(Datagram<B>),
}

enum Pending<B> {
    Send { command: Command<B>, length: u16 },
    Unreachable(Datagram<B>),
}

pub struct Udp<B, const PORTS: usize> {
    ports: [u16; PORTS],
    report_unreachable: bool,
    received: Option<(Header, Datagram<B>)>,
    pending: Option<Pending<B>>,
    dropped: u64,
}

impl<B, const PORTS: usize> Udp<B, PORTS> {
    /// Repeated port entries denote the same binding. Both places start empty.
    pub const fn new(ports: [u16; PORTS], report_unreachable: bool) -> Self {
        Self {
            ports,
            report_unreachable,
            received: None,
            pending: None,
            dropped: 0,
        }
    }

    /// Invalid, suppressed, oversize and capacity drops, saturating at the limit.
    pub const fn dropped(&self) -> u64 {
        self.dropped
    }

    fn discard(&mut self) {
        self.dropped = self.dropped.saturating_add(1);
    }
}

fn decode(now: Time, source: [u8; 4], destination: [u8; 4], bytes: &[u8]) -> Option<Header> {
    let mut parser = Header::parser();
    parser.step(now, &mut Piece::new(bytes));
    let header = match parser.next() {
        Some(Ok(Fed::Last(header))) => header,
        _ => return None,
    };
    let length = header.payload_length.checked_add(8)?;
    let wire = bytes.get(..usize::from(length))?;
    if header.checksum != 0 {
        let mut sum = Internet::new();
        sum.step(Time(0), &mut Piece::new(&source));
        sum.step(Time(0), &mut Piece::new(&destination));
        sum.step(Time(0), &mut Piece::new(&[0, 17]));
        let length_bytes = length.to_be_bytes();
        sum.step(Time(0), &mut Piece::new(&length_bytes));
        sum.step(Time(0), &mut Piece::new(wire));
        if sum.value() != 0 {
            return None;
        }
    }
    Some(header)
}

impl<B: AsRef<[u8]>, const PORTS: usize> Udp<B, PORTS> {
    fn receive(&mut self, now: Time, datagram: Datagram<B>) {
        let Some(header) = decode(
            now,
            datagram.source,
            datagram.destination,
            datagram.bytes.as_ref(),
        ) else {
            self.discard();
            return;
        };
        if self.ports.contains(&header.destination) {
            if self.received.is_none() {
                self.received = Some((header, datagram));
            } else {
                self.discard();
            }
        } else if self.report_unreachable && datagram.reply_allowed && self.pending.is_none() {
            self.pending = Some(Pending::Unreachable(datagram));
        } else {
            self.discard();
        }
    }

    fn send(&mut self, command: Command<B>) {
        if self.pending.is_some() {
            self.discard();
            return;
        }
        let Command::Send { ref payload, .. } = command;
        let Some(length) = payload.len().checked_add(HEADER_LEN) else {
            self.discard();
            return;
        };
        if length > usize::from(u16::MAX) {
            self.discard();
            return;
        }
        self.pending = Some(Pending::Send {
            command,
            length: length as u16,
        });
    }
}

impl<B: AsRef<[u8]>, const PORTS: usize> SM<IpInput<B>> for Udp<B, PORTS> {
    fn step<I: Source<IpInput<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let IpInput::Datagram(datagram) = inputs.next()?;
        self.receive(now, datagram);
        Some(now)
    }
}

impl<B: AsRef<[u8]>, const PORTS: usize> SM<Command<B>> for Udp<B, PORTS> {
    fn step<I: Source<Command<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        self.send(inputs.next()?);
        Some(now)
    }
}

impl<B: AsRef<[u8]>, const PORTS: usize> Source<Event<B>> for Udp<B, PORTS> {
    fn next(&mut self) -> Option<Event<B>> {
        let (header, mut datagram) = self.received.take()?;
        let mut consumed = 0usize;
        while consumed < HEADER_LEN {
            datagram.bytes.next();
            consumed = consumed.saturating_add(1);
        }
        datagram.bytes.truncate(usize::from(header.payload_length));
        Some(Event::Received {
            source: datagram.source,
            destination: datagram.destination,
            header,
            payload: datagram.bytes,
        })
    }
}

impl<B: AsRef<[u8]>, const PORTS: usize> Source<IpOutput<B>> for Udp<B, PORTS> {
    fn next(&mut self) -> Option<IpOutput<B>> {
        match self.pending.take()? {
            Pending::Unreachable(datagram) => Some(IpOutput::PortUnreachable(datagram)),
            Pending::Send {
                command:
                    Command::Send {
                        source,
                        destination,
                        source_port,
                        destination_port,
                        payload,
                    },
                length,
            } => {
                let [s0, s1] = source_port.to_be_bytes();
                let [d0, d1] = destination_port.to_be_bytes();
                let [l0, l1] = length.to_be_bytes();
                let mut sum = Internet::new();
                sum.step(Time(0), &mut Piece::new(&source));
                sum.step(Time(0), &mut Piece::new(&destination));
                sum.step(Time(0), &mut Piece::new(&[0, 17]));
                sum.step(Time(0), &mut Piece::new(&[l0, l1]));
                sum.step(Time(0), &mut Piece::new(&[s0, s1, d0, d1, l0, l1, 0, 0]));
                sum.step(Time(0), &mut Piece::new(payload.as_ref()));
                let checksum = sum.value();
                let [c0, c1] = if checksum == 0 { u16::MAX } else { checksum }.to_be_bytes();
                Some(IpOutput::Send {
                    source,
                    destination,
                    header: [s0, s1, d0, d1, l0, l1, c0, c1],
                    payload,
                })
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fictionet_core::FromIter;

    const SOURCE: [u8; 4] = [192, 0, 2, 1];
    const DESTINATION: [u8; 4] = [198, 51, 100, 2];

    // Deliberately has no Clone implementation.
    struct Buffer<'a>(&'a [u8]);

    impl AsRef<[u8]> for Buffer<'_> {
        fn as_ref(&self) -> &[u8] {
            self.0
        }
    }

    fn datagram(bytes: &[u8], reply_allowed: bool) -> IpInput<Buffer<'_>> {
        IpInput::Datagram(Datagram {
            source: SOURCE,
            destination: DESTINATION,
            bytes: Piece::new(Buffer(bytes)),
            reply_allowed,
        })
    }

    fn wire(port: u16, payload: &[u8]) -> Result<[u8; 72], &'static str> {
        let mut header = etherparse::UdpHeader::without_ipv4_checksum(0, port, payload.len())
            .map_err(|_| "UDP length")?;
        header.checksum = header
            .calc_checksum_ipv4_raw(SOURCE, DESTINATION, payload)
            .map_err(|_| "UDP checksum")?;
        let mut bytes = [0; 72];
        bytes
            .get_mut(..8)
            .ok_or("header space")?
            .copy_from_slice(&header.to_bytes());
        let end = 8usize.checked_add(payload.len()).ok_or("payload length")?;
        bytes
            .get_mut(8..end)
            .ok_or("payload space")?
            .copy_from_slice(payload);
        Ok(bytes)
    }

    #[test]
    fn every_port_is_delivered_or_rejected_according_to_membership() -> Result<(), &'static str> {
        let ports = [0, 53, 5353, u16::MAX];
        let payload = [19, 27, 38];
        for port in 0..=u16::MAX {
            let bytes = wire(port, &payload)?;
            let mut udp = Udp::new(ports, true);
            assert!(
                udp.step(Time(7), &mut FromIter([datagram(&bytes, true)].into_iter()))
                    .is_some()
            );
            match (
                Source::<Event<_>>::next(&mut udp),
                Source::<IpOutput<_>>::next(&mut udp),
            ) {
                (
                    Some(Event::Received {
                        source,
                        destination,
                        header,
                        payload: received,
                    }),
                    None,
                ) => {
                    assert!(ports.contains(&port));
                    assert!(source == SOURCE && destination == DESTINATION);
                    assert!(header.destination == port);
                    assert!(received.as_ref() == payload);
                    assert!(core::ptr::eq(received.buffer().0.as_ptr(), bytes.as_ptr()));
                }
                (None, Some(IpOutput::PortUnreachable(original))) => {
                    assert!(!ports.contains(&port));
                    assert!(original.bytes.as_ref() == bytes);
                    assert!(core::ptr::eq(
                        original.bytes.buffer().0.as_ptr(),
                        bytes.as_ptr()
                    ));
                }
                _ => return Err("incorrect neighbor"),
            }
            assert!(Source::<Event<_>>::next(&mut udp).is_none());
            assert!(Source::<IpOutput<_>>::next(&mut udp).is_none());
            assert!(udp.dropped() == 0);
        }
        Ok(())
    }

    #[test]
    fn silent_control_and_ip_error_prohibitions_suppress_only_rejections()
    -> Result<(), &'static str> {
        for bound in [false, true] {
            for report in [false, true] {
                for allowed in [false, true] {
                    let bytes = wire(53, &[])?;
                    let mut udp = Udp::new([if bound { 53 } else { 54 }], report);
                    udp.step(
                        Time(0),
                        &mut FromIter([datagram(&bytes, allowed)].into_iter()),
                    );
                    assert!(Source::<Event<_>>::next(&mut udp).is_some() == bound);
                    let rejected = Source::<IpOutput<_>>::next(&mut udp).is_some();
                    assert!(rejected == (!bound && report && allowed));
                    assert!((udp.dropped() > 0) == (!bound && !rejected));
                }
            }
        }
        Ok(())
    }

    #[test]
    fn full_places_drop_and_count_without_blocking_either_neighbor() -> Result<(), &'static str> {
        let first = wire(53, &[1])?;
        let second = wire(53, &[2])?;
        let unbound = wire(54, &[3])?;
        let mut udp = Udp::new([53], true);
        let mut inputs = FromIter(
            [
                datagram(&first, true),
                datagram(&second, true),
                datagram(&unbound, true),
                datagram(&unbound, true),
            ]
            .into_iter(),
        );
        for _ in 0..4 {
            let remaining = inputs.0.len();
            assert!(udp.step(Time(u64::MAX), &mut inputs).is_some());
            assert!(inputs.0.len() < remaining);
        }
        assert!(inputs.0.len() == 0);
        assert!(udp.dropped() == 2);
        let Some(Event::Received { payload, .. }) = Source::<Event<_>>::next(&mut udp) else {
            return Err("missing original delivery");
        };
        assert!(core::ptr::eq(payload.buffer().0.as_ptr(), first.as_ptr()));
        assert!(matches!(
            Source::<IpOutput<_>>::next(&mut udp),
            Some(IpOutput::PortUnreachable(_))
        ));
        assert!(Source::<Event<_>>::next(&mut udp).is_none());
        assert!(Source::<IpOutput<_>>::next(&mut udp).is_none());
        assert!(udp.step(Time(0), &mut inputs).is_none());
        udp.step(
            Time(0),
            &mut FromIter([datagram(&second, true)].into_iter()),
        );
        assert!(Source::<Event<_>>::next(&mut udp).is_some());
        Ok(())
    }

    #[test]
    fn invalid_lengths_and_corrupt_checksums_never_reach_a_port_or_icmp() -> Result<(), &'static str>
    {
        for report in [false, true] {
            for ports in [[53], [54]] {
                for cut in 0..8 {
                    let bytes = wire(53, &[])?;
                    let mut udp = Udp::new(ports, report);
                    udp.step(
                        Time(0),
                        &mut FromIter([datagram(bytes.get(..cut).ok_or("cut")?, true)].into_iter()),
                    );
                    assert!(Source::<Event<_>>::next(&mut udp).is_none());
                    assert!(Source::<IpOutput<_>>::next(&mut udp).is_none());
                    assert!(udp.dropped() > 0);
                }
                for length in 0u16..8 {
                    let mut bytes = wire(53, &[])?;
                    bytes
                        .get_mut(4..6)
                        .ok_or("length field")?
                        .copy_from_slice(&length.to_be_bytes());
                    let mut udp = Udp::new(ports, report);
                    udp.step(Time(0), &mut FromIter([datagram(&bytes, true)].into_iter()));
                    assert!(Source::<Event<_>>::next(&mut udp).is_none());
                    assert!(Source::<IpOutput<_>>::next(&mut udp).is_none());
                    assert!(udp.dropped() > 0);
                }
                let mut short = wire(53, &[1, 2, 3])?;
                short
                    .get_mut(4..6)
                    .ok_or("length field")?
                    .copy_from_slice(&u16::MAX.to_be_bytes());
                let mut udp = Udp::new(ports, report);
                udp.step(Time(0), &mut FromIter([datagram(&short, true)].into_iter()));
                assert!(Source::<Event<_>>::next(&mut udp).is_none());
                assert!(Source::<IpOutput<_>>::next(&mut udp).is_none());
                assert!(udp.dropped() > 0);
                let bytes = wire(53, &[1, 2, 3])?;
                for at in 0..11 {
                    let mut corrupt = bytes;
                    *corrupt.get_mut(at).ok_or("corruption position")? ^= 1;
                    let mut udp = Udp::new(ports, report);
                    udp.step(
                        Time(0),
                        &mut FromIter([datagram(&corrupt, true)].into_iter()),
                    );
                    assert!(Source::<Event<_>>::next(&mut udp).is_none());
                    assert!(Source::<IpOutput<_>>::next(&mut udp).is_none());
                    assert!(udp.dropped() > 0);
                }
            }
        }
        Ok(())
    }

    #[test]
    fn independent_checksums_accept_odd_even_and_absent_checksums() -> Result<(), &'static str> {
        let payload = [37; 64];
        for length in 0..=payload.len() {
            let data = payload.get(..length).ok_or("payload range")?;
            let bytes = wire(53, data)?;
            for checksum_present in [false, true] {
                let mut input = bytes;
                if !checksum_present {
                    input.get_mut(6..8).ok_or("checksum field")?.fill(0);
                }
                let mut udp = Udp::new([53, 53], true);
                udp.step(Time(0), &mut FromIter([datagram(&input, true)].into_iter()));
                let Some(Event::Received {
                    payload: received, ..
                }) = Source::<Event<_>>::next(&mut udp)
                else {
                    return Err("missing delivery");
                };
                assert!(received.as_ref() == data);
                assert!(udp.dropped() == 0);
            }
        }
        let bytes = wire(53, &[])?;
        let mut no_ports = Udp::new([], true);
        no_ports.step(Time(0), &mut FromIter([datagram(&bytes, true)].into_iter()));
        assert!(matches!(
            Source::<IpOutput<_>>::next(&mut no_ports),
            Some(IpOutput::PortUnreachable(_))
        ));
        Ok(())
    }

    #[test]
    fn sending_preserves_payload_and_emits_an_independently_validated_header()
    -> Result<(), &'static str> {
        let bytes = [37; 65528];
        for length in [0, 1, 2, 63, 64, 65527, 65528] {
            let payload = bytes.get(..length).ok_or("payload range")?;
            let mut udp = Udp::new([], true);
            udp.step(
                Time(0),
                &mut FromIter(
                    [Command::Send {
                        source: SOURCE,
                        destination: DESTINATION,
                        source_port: 65535,
                        destination_port: 53,
                        payload: Piece::new(Buffer(payload)),
                    }]
                    .into_iter(),
                ),
            );
            assert!(Source::<Event<_>>::next(&mut udp).is_none());
            if length > usize::from(fictionet_protocols::udp::MAX_PAYLOAD) {
                assert!(Source::<IpOutput<_>>::next(&mut udp).is_none());
                assert!(udp.dropped() > 0);
                continue;
            }
            let Some(IpOutput::Send {
                source,
                destination,
                header,
                payload: sent,
            }) = Source::<IpOutput<_>>::next(&mut udp)
            else {
                return Err("missing send");
            };
            let parsed = etherparse::UdpHeader::from_slice(&header)
                .map_err(|_| "header")?
                .0;
            assert!(source == SOURCE && destination == DESTINATION);
            assert!(usize::from(parsed.length) == payload.len().saturating_add(HEADER_LEN));
            assert!(parsed.source_port == 65535 && parsed.destination_port == 53);
            assert!(parsed.checksum != 0);
            assert!(
                parsed
                    .calc_checksum_ipv4_raw(source, destination, sent.as_ref())
                    .map_err(|_| "checksum")?
                    == parsed.checksum
            );
            assert!(sent.as_ref() == payload);
            assert!(core::ptr::eq(sent.buffer().0.as_ptr(), payload.as_ptr()));
            assert!(Source::<IpOutput<_>>::next(&mut udp).is_none());
            assert!(udp.dropped() == 0);
        }
        Ok(())
    }

    #[test]
    fn every_payload_word_has_a_valid_nonzero_wire_checksum() -> Result<(), &'static str> {
        for word in 0..=u16::MAX {
            let payload = word.to_be_bytes();
            let mut udp = Udp::new([], false);
            udp.step(
                Time(0),
                &mut FromIter(
                    [Command::Send {
                        source: SOURCE,
                        destination: DESTINATION,
                        source_port: 0,
                        destination_port: 0,
                        payload: Piece::new(Buffer(&payload)),
                    }]
                    .into_iter(),
                ),
            );
            let Some(IpOutput::Send {
                source,
                destination,
                header,
                payload,
            }) = Source::<IpOutput<_>>::next(&mut udp)
            else {
                return Err("missing send");
            };
            let parsed = etherparse::UdpHeader::from_slice(&header)
                .map_err(|_| "header")?
                .0;
            assert!(parsed.checksum != 0);
            assert!(
                parsed
                    .calc_checksum_ipv4_raw(source, destination, payload.as_ref())
                    .map_err(|_| "checksum")?
                    == parsed.checksum
            );
        }
        Ok(())
    }

    #[test]
    fn sending_and_rejections_share_capacity_while_deliveries_remain_independent()
    -> Result<(), &'static str> {
        let bytes = wire(53, &[])?;
        let unbound = wire(54, &[])?;
        for send_first in [false, true] {
            let mut udp = Udp::new([53], true);
            let mut commands = FromIter(
                [Command::Send {
                    source: SOURCE,
                    destination: DESTINATION,
                    source_port: 53,
                    destination_port: 54,
                    payload: Piece::new(Buffer(&bytes)),
                }]
                .into_iter(),
            );
            let mut inputs = FromIter([datagram(&unbound, true)].into_iter());
            if send_first {
                udp.step(Time(0), &mut commands);
                udp.step(Time(0), &mut inputs);
            } else {
                udp.step(Time(0), &mut inputs);
                udp.step(Time(0), &mut commands);
            }
            assert!(commands.0.len() == 0 && inputs.0.len() == 0);
            assert!(udp.dropped() > 0);
            udp.step(Time(0), &mut FromIter([datagram(&bytes, true)].into_iter()));
            assert!(Source::<Event<_>>::next(&mut udp).is_some());
            match Source::<IpOutput<_>>::next(&mut udp) {
                Some(IpOutput::Send { .. }) => assert!(send_first),
                Some(IpOutput::PortUnreachable(_)) => assert!(!send_first),
                None => return Err("pending packet was lost"),
            }
            assert!(Source::<IpOutput<_>>::next(&mut udp).is_none());
        }
        Ok(())
    }

    #[test]
    fn drop_count_saturates_without_disturbing_pending_packets() -> Result<(), &'static str> {
        let bytes = wire(53, &[])?;
        let mut udp = Udp::new([53], true);
        udp.dropped = u64::MAX;
        for _ in 0..3 {
            udp.step(Time(0), &mut FromIter([datagram(&bytes, true)].into_iter()));
            assert!(udp.dropped() == u64::MAX);
        }
        assert!(Source::<Event<_>>::next(&mut udp).is_some());
        assert!(Source::<Event<_>>::next(&mut udp).is_none());
        Ok(())
    }
}

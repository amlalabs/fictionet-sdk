//! IPv4 and IPv6 UDP: binding ports, dispatch and sending.
//! IP supplies reassembled packets and decides whether an ICMP reply is allowed.
//! Each bound port queues unread datagrams within its receive byte budget.
//! Full ports drop and count without blocking IP or other ports. Sends and
//! ICMP reports have independent places. No timers.

use crate::ip::Address;
use crate::shape::{Takes, Timed, drive};
use alloc::collections::VecDeque;
use alloc::vec::Vec;
use fictionet_core::{Piece, SM, Source, Time};
use fictionet_protocols::udp::{HEADER_LEN, Header};

mod wire;

struct Heard<B> {
    header: Option<Header>,
    datagram: Datagram<B>,
}

/// An IP payload beginning at its UDP header. Buffers move without cloning.
/// Both addresses are of one family.
pub struct Datagram<B> {
    pub source: Address,
    pub destination: Address,
    pub bytes: Piece<B>,
    pub reply_allowed: bool,
}

pub enum IpInput<B> {
    Datagram(Datagram<B>),
}

pub enum Command<B> {
    /// Binds `port`, or for port 0 a free port from the ephemeral range of
    /// RFC 6335. Answered by `Event::Bound`, in the order binds are given.
    Bind { port: u16 },
    /// Releases a bound port. Datagrams to it are then unreachable.
    Unbind { port: u16 },
    /// Sends one datagram. Both addresses must be of one family.
    Send {
        source: Address,
        destination: Address,
        source_port: u16,
        destination_port: u16,
        payload: Piece<B>,
    },
}

pub enum Event<B> {
    /// The answer to a bind of `asked`: the port now bound, or none when
    /// `asked` is already bound or no ephemeral port is free.
    Bound { asked: u16, port: Option<u16> },
    Received {
        source: Address,
        destination: Address,
        header: Header,
        payload: Piece<B>,
    },
}

pub enum IpOutput<B> {
    /// The UDP header followed by the owned payload, without copying the payload.
    Send {
        source: Address,
        destination: Address,
        header: [u8; HEADER_LEN],
        payload: Piece<B>,
    },
    /// IP supplies its retained IP header for the ICMP quote.
    PortUnreachable(Datagram<B>),
}

struct Pending<B> {
    source: Address,
    destination: Address,
    source_port: u16,
    destination_port: u16,
    payload: Piece<B>,
    length: u16,
}

/// The first and last ports of the ephemeral range (RFC 6335 section 6).
const EPHEMERAL_FIRST: u16 = 49152;
const EPHEMERAL_LAST: u16 = 65535;

struct Port<B> {
    number: u16,
    received: VecDeque<(Header, Datagram<B>)>,
    used: usize,
    dropped: u64,
}

impl<B> Port<B> {
    fn receive(&mut self, capacity: usize, header: Header, datagram: Datagram<B>) -> bool {
        let size = usize::from(header.payload_length).saturating_add(HEADER_LEN);
        if size <= capacity.saturating_sub(self.used) {
            self.used = self.used.saturating_add(size);
            self.received.push_back((header, datagram));
            false
        } else {
            self.dropped = self.dropped.saturating_add(1);
            true
        }
    }
}

pub struct Udp<B> {
    bound: Vec<Port<B>>,
    receive_buffer: usize,
    cursor: usize,
    /// Where the search for a free ephemeral port starts next.
    ephemeral: u16,
    report_unreachable: bool,
    report: Option<Datagram<B>>,
    answer: Option<(u16, Option<u16>)>,
    pending: Option<Pending<B>>,
    dropped: u64,
}

fn same_family(a: &Address, b: &Address) -> bool {
    matches!(
        (a, b),
        (Address::V4(_), Address::V4(_)) | (Address::V6(_), Address::V6(_))
    )
}

impl<B> Udp<B> {
    /// No port is bound and every place starts empty. Each port's receive
    /// budget counts UDP header and payload bytes, including empty datagrams.
    pub const fn new(report_unreachable: bool, receive_buffer: usize) -> Self {
        Self {
            bound: Vec::new(),
            receive_buffer,
            cursor: 0,
            ephemeral: EPHEMERAL_FIRST,
            report_unreachable,
            report: None,
            answer: None,
            pending: None,
            dropped: 0,
        }
    }

    /// Invalid, suppressed and oversize drops, saturating at the limit.
    pub const fn dropped(&self) -> u64 {
        self.dropped
    }

    /// Losses at a bound port's full receive buffer, saturating at the limit.
    pub fn dropped_at(&self, port: u16) -> Option<u64> {
        let i = self.position(port)?;
        Some(self.bound.get(i)?.dropped)
    }

    fn discard(&mut self) {
        self.dropped = self.dropped.saturating_add(1);
    }

    fn position(&self, port: u16) -> Option<usize> {
        let mut i = 0usize;
        let mut found = None;
        while i < self.bound.len() && found.is_none() {
            if let Some(row) = self.bound.get(i)
                && row.number == port
            {
                found = Some(i);
            }
            i = i.saturating_add(1);
        }
        found
    }

    /// A free port from the ephemeral range, searched from where the last
    /// search stopped.
    fn free(&mut self) -> Option<u16> {
        let mut candidate = self.ephemeral;
        let mut left = u32::from(EPHEMERAL_LAST)
            .saturating_sub(u32::from(EPHEMERAL_FIRST))
            .saturating_add(1);
        let mut found = None;
        while left > 0 && found.is_none() {
            if self.position(candidate).is_none() {
                found = Some(candidate);
            }
            candidate = if candidate == EPHEMERAL_LAST {
                EPHEMERAL_FIRST
            } else {
                candidate.saturating_add(1)
            };
            left = left.saturating_sub(1);
        }
        if found.is_some() {
            self.ephemeral = candidate;
        }
        found
    }

    fn bind(&mut self, asked: u16) {
        let port = if asked == 0 {
            self.free()
        } else if self.position(asked).is_none() {
            Some(asked)
        } else {
            None
        };
        if let Some(port) = port {
            self.bound.push(Port {
                number: port,
                received: VecDeque::new(),
                used: 0,
                dropped: 0,
            });
        }
        self.answer = Some((asked, port));
    }

    fn unbind(&mut self, port: u16) {
        if let Some(i) = self.position(port)
            && i < self.bound.len()
        {
            self.bound.swap_remove(i);
            self.cursor = 0;
        }
    }
}

impl<B: AsRef<[u8]>> Udp<B> {
    fn receive(&mut self, heard: Heard<B>) {
        let Heard { header, datagram } = heard;
        let Some(header) = header else {
            self.discard();
            return;
        };
        if let Some(i) = self.position(header.destination) {
            let dropped = match self.bound.get_mut(i) {
                Some(row) => row.receive(self.receive_buffer, header, datagram),
                None => true,
            };
            if dropped {
                self.discard();
            }
        } else if self.report_unreachable && datagram.reply_allowed && self.report.is_none() {
            self.report = Some(datagram);
        } else {
            self.discard();
        }
    }

    fn command(&mut self, command: Command<B>) {
        match command {
            Command::Bind { port } => self.bind(port),
            Command::Unbind { port } => self.unbind(port),
            Command::Send {
                source,
                destination,
                source_port,
                destination_port,
                payload,
            } => {
                let length = if same_family(&source, &destination) {
                    payload.len().checked_add(HEADER_LEN)
                } else {
                    None
                };
                match length {
                    Some(length) if length <= usize::from(u16::MAX) => {
                        self.pending = Some(Pending {
                            source,
                            destination,
                            source_port,
                            destination_port,
                            payload,
                            length: length as u16,
                        });
                    }
                    _ => self.discard(),
                }
            }
        }
    }
}

impl<B> Udp<B> {
    fn take_received(&mut self) -> Option<(Header, Datagram<B>)> {
        let rows = self.bound.len();
        let mut left = rows;
        while left > 0 {
            if self.cursor >= rows {
                self.cursor = 0;
            }
            let i = self.cursor;
            self.cursor = self.cursor.saturating_add(1);
            if let Some(row) = self.bound.get_mut(i)
                && let Some((header, packet)) = row.received.pop_front()
            {
                let size = usize::from(header.payload_length).saturating_add(HEADER_LEN);
                row.used = row.used.saturating_sub(size);
                return Some((header, packet));
            }
            left = left.saturating_sub(1);
        }
        None
    }
    fn take_answer(&mut self) -> Option<(u16, Option<u16>)> {
        self.answer.take()
    }
    fn take_pending(&mut self) -> Option<Pending<B>> {
        self.pending.take()
    }
}
impl<B> Timed for Udp<B> {
    fn tick(&mut self, _now: Time) -> bool {
        false
    }
    fn wake(&self) -> Option<Time> {
        None
    }
}
/// IP always gives its datagram; a full destination drops and counts it.
impl<B: AsRef<[u8]>> Takes<Heard<B>> for Udp<B> {
    fn room(&self) -> bool {
        true
    }
    fn take(&mut self, _now: Time, heard: Heard<B>) {
        self.receive(heard);
    }
}
/// A sent datagram waits for IP, and a bind's answer for the application,
/// before the application gives another command.
impl<B: AsRef<[u8]>> Takes<Command<B>> for Udp<B> {
    fn room(&self) -> bool {
        self.pending.is_none() && self.answer.is_none()
    }
    fn take(&mut self, _now: Time, command: Command<B>) {
        self.command(command);
    }
}
impl<B: AsRef<[u8]>> SM<Command<B>> for Udp<B> {
    fn step<I: Source<Command<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        drive(self, now, inputs)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fictionet_core::FromIter;

    const SOURCE: Address = Address::V4([192, 0, 2, 1]);
    const DESTINATION: Address = Address::V4([198, 51, 100, 2]);
    const SOURCE6: Address =
        Address::V6([0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]);
    const DESTINATION6: Address =
        Address::V6([0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]);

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

    fn command<'a>(udp: &mut Udp<Buffer<'a>>, command: Command<Buffer<'a>>) -> bool {
        let mut one = FromIter([command].into_iter());
        udp.step(Time(0), &mut one);
        one.0.len() == 0
    }

    fn bind<B: AsRef<[u8]>>(udp: &mut Udp<B>, port: u16) -> Option<u16> {
        let mut one = FromIter([Command::Bind { port }].into_iter());
        udp.step(Time(0), &mut one);
        match Source::<Event<B>>::next(udp) {
            Some(Event::Bound { asked, port: bound }) if asked == port => bound,
            _ => None,
        }
    }

    /// An engine with `ports` bound.
    fn engine<'a>(ports: &[u16], report: bool) -> Result<Udp<Buffer<'a>>, &'static str> {
        let mut udp = Udp::new(report, 65535);
        for port in ports {
            if bind(&mut udp, *port) != Some(*port) {
                return Err("bind");
            }
        }
        Ok(udp)
    }

    fn octets4(address: Address) -> [u8; 4] {
        match address {
            Address::V4(bytes) => bytes,
            Address::V6(_) => [0; 4],
        }
    }

    fn wire(port: u16, payload: &[u8]) -> Result<[u8; 72], &'static str> {
        let mut header = etherparse::UdpHeader::without_ipv4_checksum(0, port, payload.len())
            .map_err(|_| "UDP length")?;
        header.checksum = header
            .calc_checksum_ipv4_raw(octets4(SOURCE), octets4(DESTINATION), payload)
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
        let ports = [1, 53, 5353, u16::MAX];
        let payload = [19, 27, 38];
        for port in 0..=u16::MAX {
            let bytes = wire(port, &payload)?;
            let mut udp = engine(&ports, true)?;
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
    fn binds_name_their_port_and_ephemeral_ports_are_distinct() -> Result<(), &'static str> {
        let mut udp = Udp::<&[u8]>::new(true, 65535);
        assert!(bind(&mut udp, 53) == Some(53));
        // A bound port is not bound twice.
        assert!(bind(&mut udp, 53).is_none());
        let mut ephemeral = Vec::new();
        while let Some(port) = bind(&mut udp, 0) {
            assert!((EPHEMERAL_FIRST..=EPHEMERAL_LAST).contains(&port));
            assert!(!ephemeral.contains(&port));
            ephemeral.push(port);
        }
        // Every ephemeral port was given out before a bind of 0 failed.
        assert!(ephemeral.len() == usize::from(EPHEMERAL_LAST - EPHEMERAL_FIRST) + 1);
        let freed = ephemeral.get(100).copied().ok_or("a port")?;
        let mut one = FromIter([Command::Unbind { port: freed }].into_iter());
        udp.step(Time(0), &mut one);
        assert!(bind(&mut udp, 0) == Some(freed));
        assert!(bind(&mut udp, 0).is_none());
        Ok(())
    }

    #[test]
    fn an_unbound_port_is_unreachable_again() -> Result<(), &'static str> {
        let bytes = wire(53, &[1])?;
        let mut udp = engine(&[53], true)?;
        assert!(command(&mut udp, Command::Unbind { port: 53 }));
        udp.step(Time(0), &mut FromIter([datagram(&bytes, true)].into_iter()));
        assert!(Source::<Event<_>>::next(&mut udp).is_none());
        assert!(matches!(
            Source::<IpOutput<_>>::next(&mut udp),
            Some(IpOutput::PortUnreachable(_))
        ));
        Ok(())
    }

    #[test]
    fn silent_control_and_ip_error_prohibitions_suppress_only_rejections()
    -> Result<(), &'static str> {
        for bound in [false, true] {
            for report in [false, true] {
                for allowed in [false, true] {
                    let bytes = wire(53, &[])?;
                    let mut udp = engine(&[if bound { 53 } else { 54 }], report)?;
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
    fn invalid_lengths_and_corrupt_checksums_never_reach_a_port_or_icmp() -> Result<(), &'static str>
    {
        for report in [false, true] {
            for ports in [[53], [54]] {
                for cut in 0..8 {
                    let bytes = wire(53, &[])?;
                    let mut udp = engine(&ports, report)?;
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
                    let mut udp = engine(&ports, report)?;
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
                let mut udp = engine(&ports, report)?;
                udp.step(Time(0), &mut FromIter([datagram(&short, true)].into_iter()));
                assert!(Source::<Event<_>>::next(&mut udp).is_none());
                assert!(Source::<IpOutput<_>>::next(&mut udp).is_none());
                assert!(udp.dropped() > 0);
                let bytes = wire(53, &[1, 2, 3])?;
                for at in 0..11 {
                    let mut corrupt = bytes;
                    *corrupt.get_mut(at).ok_or("corruption position")? ^= 1;
                    let mut udp = engine(&ports, report)?;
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
                let mut udp = engine(&[53], true)?;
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
        let mut no_ports = Udp::new(true, 65535);
        no_ports.step(Time(0), &mut FromIter([datagram(&bytes, true)].into_iter()));
        assert!(matches!(
            Source::<IpOutput<_>>::next(&mut no_ports),
            Some(IpOutput::PortUnreachable(_))
        ));
        Ok(())
    }

    /// Sends `payload` from one engine and gives the datagram to another
    /// bound to its port, in the family of `source` and `destination`.
    fn round_trip(
        source: Address,
        destination: Address,
        payload: &[u8],
        absent_checksum: bool,
    ) -> Result<Option<Vec<u8>>, &'static str> {
        let mut sender = Udp::new(false, 65535);
        let mut one = FromIter(
            [Command::Send {
                source,
                destination,
                source_port: 40000,
                destination_port: 53,
                payload: Piece::new(Buffer(payload)),
            }]
            .into_iter(),
        );
        sender.step(Time(0), &mut one);
        let Some(IpOutput::Send {
            source,
            destination,
            mut header,
            payload: sent,
        }) = Source::<IpOutput<_>>::next(&mut sender)
        else {
            return Err("missing send");
        };
        if absent_checksum {
            header.get_mut(6..8).ok_or("checksum field")?.fill(0);
        }
        let mut bytes = header.to_vec();
        bytes.extend_from_slice(sent.as_ref());
        let mut receiver = engine(&[53], false)?;
        receiver.step(
            Time(0),
            &mut FromIter(
                [IpInput::Datagram(Datagram {
                    source,
                    destination,
                    bytes: Piece::new(Buffer(&bytes)),
                    reply_allowed: true,
                })]
                .into_iter(),
            ),
        );
        Ok(match Source::<Event<_>>::next(&mut receiver) {
            Some(Event::Received {
                source: from,
                header,
                payload,
                ..
            }) => {
                assert!(from == source && header.source == 40000);
                Some(payload.as_ref().to_vec())
            }
            _ => None,
        })
    }

    #[test]
    fn ipv6_datagrams_go_and_come_back_with_their_payload() -> Result<(), &'static str> {
        let payload = [5u8; 300];
        for length in [0, 1, 2, 299, 300] {
            let data = payload.get(..length).ok_or("payload range")?;
            assert!(round_trip(SOURCE6, DESTINATION6, data, false)? == Some(data.to_vec()));
            assert!(round_trip(SOURCE, DESTINATION, data, false)? == Some(data.to_vec()));
            // A zero checksum is allowed over IPv4 and refused over IPv6.
            assert!(round_trip(SOURCE, DESTINATION, data, true)?.is_some());
            assert!(round_trip(SOURCE6, DESTINATION6, data, true)?.is_none());
        }
        Ok(())
    }

    #[test]
    fn ipv6_sends_carry_an_independently_validated_checksum() -> Result<(), &'static str> {
        let Address::V6(source) = SOURCE6 else {
            return Err("v6");
        };
        let Address::V6(destination) = DESTINATION6 else {
            return Err("v6");
        };
        for word in (0..=u16::MAX).step_by(251) {
            let payload = word.to_be_bytes();
            let mut udp = Udp::new(false, 65535);
            assert!(command(
                &mut udp,
                Command::Send {
                    source: SOURCE6,
                    destination: DESTINATION6,
                    source_port: 1,
                    destination_port: 2,
                    payload: Piece::new(Buffer(&payload)),
                }
            ));
            let Some(IpOutput::Send {
                header, payload, ..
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
                    .calc_checksum_ipv6_raw(source, destination, payload.as_ref())
                    .map_err(|_| "checksum")?
                    == parsed.checksum
            );
        }
        Ok(())
    }

    #[test]
    fn a_send_across_families_is_dropped() -> Result<(), &'static str> {
        let mut udp = Udp::new(false, 65535);
        assert!(command(
            &mut udp,
            Command::Send {
                source: SOURCE,
                destination: DESTINATION6,
                source_port: 1,
                destination_port: 2,
                payload: Piece::new(Buffer(&[])),
            }
        ));
        assert!(Source::<IpOutput<_>>::next(&mut udp).is_none());
        assert!(udp.dropped() == 1);
        Ok(())
    }

    #[test]
    fn sending_preserves_payload_and_emits_an_independently_validated_header()
    -> Result<(), &'static str> {
        let bytes = [37; 65528];
        for length in [0, 1, 2, 63, 64, 65527, 65528] {
            let payload = bytes.get(..length).ok_or("payload range")?;
            let mut udp = Udp::new(true, 65535);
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
                    .calc_checksum_ipv4_raw(octets4(source), octets4(destination), sent.as_ref())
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
            let mut udp = Udp::new(false, 65535);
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
                    .calc_checksum_ipv4_raw(octets4(source), octets4(destination), payload.as_ref())
                    .map_err(|_| "checksum")?
                    == parsed.checksum
            );
        }
        Ok(())
    }

    #[test]
    fn network_reports_leave_command_room_and_send_obligations_independent()
    -> Result<(), &'static str> {
        let bytes = wire(54, &[])?;
        let mut udp = engine(&[53], true)?;
        udp.step(Time(0), &mut FromIter([datagram(&bytes, true)].into_iter()));
        assert!(Takes::<Command<Buffer<'_>>>::room(&udp));
        assert!(command(&mut udp, Command::Bind { port: 7 }));
        assert!(Source::<Event<_>>::next(&mut udp).is_some());
        assert!(command(
            &mut udp,
            Command::Send {
                source: SOURCE,
                destination: DESTINATION,
                source_port: 53,
                destination_port: 54,
                payload: Piece::new(Buffer(&[])),
            }
        ));
        assert!(matches!(
            Source::<IpOutput<_>>::next(&mut udp),
            Some(IpOutput::Send { .. })
        ));
        assert!(matches!(
            Source::<IpOutput<_>>::next(&mut udp),
            Some(IpOutput::PortUnreachable(_))
        ));
        Ok(())
    }

    #[test]
    fn unread_ports_never_hold_network_input() -> Result<(), &'static str> {
        let first = wire(53, &[1])?;
        let second = wire(54, &[2])?;
        let mut udp = engine(&[53, 54], true)?;
        let mut inputs = FromIter([datagram(&first, true), datagram(&second, true)].into_iter());
        udp.step(Time(0), &mut inputs);
        assert!(inputs.0.len() == 0);
        assert!(Source::<Event<_>>::next(&mut udp).is_some());
        assert!(Source::<Event<_>>::next(&mut udp).is_some());
        Ok(())
    }

    #[test]
    fn full_ports_drop_and_count_without_losing_other_ports_or_queued_data()
    -> Result<(), &'static str> {
        for payload in [b"".as_slice(), b"payload"] {
            let first = wire(53, payload)?;
            let other = wire(54, payload)?;
            let budget = payload.len().saturating_add(HEADER_LEN);
            let mut udp = Udp::new(true, budget);
            assert!(bind(&mut udp, 53).is_some());
            assert!(bind(&mut udp, 54).is_some());
            let mut inputs = FromIter(
                [
                    datagram(&first, true),
                    datagram(&first, true),
                    datagram(&other, true),
                ]
                .into_iter(),
            );
            udp.step(Time(0), &mut inputs);
            assert!(inputs.0.len() == 0);
            assert!(udp.dropped_at(53).is_some_and(|count| count > 0));
            assert!(udp.dropped_at(54).is_some_and(|count| count == 0));
            let mut ports = Vec::new();
            while let Some(Event::Received {
                header,
                payload: received,
                ..
            }) = Source::<Event<_>>::next(&mut udp)
            {
                assert!(received.as_ref() == payload);
                assert!(!ports.contains(&header.destination));
                ports.push(header.destination);
            }
            assert!(ports.contains(&53) && ports.contains(&54));
            udp.step(Time(0), &mut FromIter([datagram(&first, true)].into_iter()));
            assert!(Source::<Event<_>>::next(&mut udp).is_some());
            let position = udp.position(53).ok_or("bound port")?;
            udp.bound.get_mut(position).ok_or("port row")?.dropped = u64::MAX;
            udp.step(
                Time(0),
                &mut FromIter([datagram(&first, true), datagram(&first, true)].into_iter()),
            );
            assert!(udp.dropped_at(53).is_some_and(|count| count == u64::MAX));
            assert!(command(&mut udp, Command::Unbind { port: 53 }));
            assert!(udp.dropped_at(53).is_none());
            assert!(bind(&mut udp, 53).is_some());
            assert!(udp.dropped_at(53).is_some_and(|count| count == 0));
        }
        Ok(())
    }

    #[test]
    fn drop_count_saturates_without_disturbing_held_datagrams() -> Result<(), &'static str> {
        let bytes = wire(53, &[])?;
        let mut udp = engine(&[53], false)?;
        udp.dropped = u64::MAX;
        let corrupt = [0u8; 3];
        for _ in 0..3 {
            udp.step(
                Time(0),
                &mut FromIter([datagram(&corrupt, true)].into_iter()),
            );
            assert!(udp.dropped() == u64::MAX);
        }
        udp.step(Time(0), &mut FromIter([datagram(&bytes, true)].into_iter()));
        assert!(Source::<Event<_>>::next(&mut udp).is_some());
        assert!(Source::<Event<_>>::next(&mut udp).is_none());
        Ok(())
    }
}

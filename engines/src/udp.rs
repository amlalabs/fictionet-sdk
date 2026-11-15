//! Receive-port dispatch for IPv4 UDP, after RFC 768 and RFC 1122 section 4.1.
//! IP supplies complete, reassembled datagrams addressed to this host. It also
//! decides whether an ICMP error is permitted, including the broadcast,
//! multicast and source-address restrictions in RFC 1122 section 3.2.2.

use fictionet_codec::Fed;
use fictionet_core::{Piece, SM, Source, Time};
use fictionet_protocols::ip::checksum::Checksum;
use fictionet_protocols::udp::{HEADER_LEN, Header};

/// An IP payload beginning at its UDP header. The buffer need not be cloneable.
pub struct Datagram<B> {
    pub source: [u8; 4],
    pub destination: [u8; 4],
    pub bytes: Piece<B>,
    /// IP permits an error reply for this packet.
    pub reply_allowed: bool,
}

pub enum Output<B> {
    /// Data for the bound destination port, with its sender and local address.
    Received {
        source: [u8; 4],
        destination: [u8; 4],
        header: Header,
        payload: Piece<B>,
    },
    /// Ask IP for ICMP destination unreachable, port unreachable (type three,
    /// code three). IP retains its header for the quote; this is the original
    /// UDP payload, including its header, without copying or truncation.
    PortUnreachable(Datagram<B>),
}

/// Fixed receive ports and one output slot. A full slot prevents input pulls.
/// Every call handles at most one datagram. There are no timers or allocation.
pub struct Udp<B, const PORTS: usize> {
    ports: [u16; PORTS],
    report_unreachable: bool,
    out: Option<Output<B>>,
}

impl<B, const PORTS: usize> Udp<B, PORTS> {
    /// Create the receive ports. Repeated entries denote the same port.
    /// Disable reports to silently discard datagrams for unbound ports.
    pub const fn new(ports: [u16; PORTS], report_unreachable: bool) -> Self {
        Self {
            ports,
            report_unreachable,
            out: None,
        }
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
        let mut sum = Checksum::new();
        sum.add(&source);
        sum.add(&destination);
        sum.add(&[0, 17]);
        sum.add(&length.to_be_bytes());
        sum.add(wire);
        if sum.finish() != 0 {
            return None;
        }
    }
    Some(header)
}

impl<B: AsRef<[u8]>, const PORTS: usize> Udp<B, PORTS> {
    fn receive(&mut self, now: Time, mut datagram: Datagram<B>) {
        if let Some(header) = decode(
            now,
            datagram.source,
            datagram.destination,
            datagram.bytes.as_ref(),
        ) {
            if self.ports.contains(&header.destination) {
                let mut consumed = 0usize;
                while consumed < HEADER_LEN {
                    datagram.bytes.next();
                    consumed = consumed.saturating_add(1);
                }
                datagram.bytes.truncate(usize::from(header.payload_length));
                self.out = Some(Output::Received {
                    source: datagram.source,
                    destination: datagram.destination,
                    header,
                    payload: datagram.bytes,
                });
            } else if self.report_unreachable && datagram.reply_allowed {
                self.out = Some(Output::PortUnreachable(datagram));
            }
        }
    }
}

impl<B: AsRef<[u8]>, const PORTS: usize> SM<Datagram<B>> for Udp<B, PORTS> {
    fn step<I: Source<Datagram<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        if self.out.is_some() {
            None
        } else {
            match inputs.next() {
                Some(datagram) => {
                    self.receive(now, datagram);
                    Some(now)
                }
                None => None,
            }
        }
    }
}

impl<B, const PORTS: usize> Source<Output<B>> for Udp<B, PORTS> {
    fn next(&mut self) -> Option<Output<B>> {
        self.out.take()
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

    fn datagram(bytes: &[u8], reply_allowed: bool) -> Datagram<Buffer<'_>> {
        Datagram {
            source: SOURCE,
            destination: DESTINATION,
            bytes: Piece::new(Buffer(bytes)),
            reply_allowed,
        }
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
            let mut inputs = FromIter([datagram(&bytes, true)].into_iter());
            assert!(udp.step(Time(7), &mut inputs).is_some());
            match udp.next().ok_or("missing output")? {
                Output::Received {
                    source,
                    destination,
                    header,
                    payload: received,
                } => {
                    assert!(ports.contains(&port));
                    assert!(source == SOURCE && destination == DESTINATION);
                    assert!(header.destination == port);
                    assert!(received.as_ref() == payload);
                    assert!(core::ptr::eq(received.buffer().0.as_ptr(), bytes.as_ptr()));
                }
                Output::PortUnreachable(original) => {
                    assert!(!ports.contains(&port));
                    assert!(original.bytes.as_ref() == bytes);
                    assert!(core::ptr::eq(
                        original.bytes.buffer().0.as_ptr(),
                        bytes.as_ptr()
                    ));
                }
            }
            assert!(udp.next().is_none());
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
                    match udp.next() {
                        Some(Output::Received { .. }) => assert!(bound),
                        Some(Output::PortUnreachable(_)) => assert!(!bound && report && allowed),
                        None => assert!(!bound && !(report && allowed)),
                    }
                }
            }
        }
        Ok(())
    }

    #[test]
    fn a_pending_output_prevents_pulls_and_draining_resumes_in_order() -> Result<(), &'static str> {
        let bytes = wire(53, &[])?;
        let mut udp = Udp::new([53], true);
        let mut inputs = FromIter([datagram(&bytes, true), datagram(&bytes, true)].into_iter());
        udp.step(Time(0), &mut inputs);
        let remaining = inputs.0.len();
        assert!(udp.step(Time(u64::MAX), &mut inputs).is_none());
        assert!(inputs.0.len() == remaining && remaining > 0);
        assert!(udp.next().is_some());
        assert!(udp.step(Time(u64::MAX), &mut inputs).is_some());
        assert!(inputs.0.len() < remaining);
        assert!(udp.next().is_some());
        assert!(udp.step(Time(0), &mut inputs).is_none());
        assert!(udp.next().is_none());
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
                    assert!(udp.next().is_none());
                }
                for length in 0u16..8 {
                    let mut bytes = wire(53, &[])?;
                    bytes
                        .get_mut(4..6)
                        .ok_or("length field")?
                        .copy_from_slice(&length.to_be_bytes());
                    let mut udp = Udp::new(ports, report);
                    udp.step(Time(0), &mut FromIter([datagram(&bytes, true)].into_iter()));
                    assert!(udp.next().is_none());
                }
                let mut short = wire(53, &[1, 2, 3])?;
                short
                    .get_mut(4..6)
                    .ok_or("length field")?
                    .copy_from_slice(&u16::MAX.to_be_bytes());
                let mut udp = Udp::new(ports, report);
                udp.step(Time(0), &mut FromIter([datagram(&short, true)].into_iter()));
                assert!(udp.next().is_none());
                let bytes = wire(53, &[1, 2, 3])?;
                for at in 0..11 {
                    let mut corrupt = bytes;
                    *corrupt.get_mut(at).ok_or("corruption position")? ^= 1;
                    let mut udp = Udp::new(ports, report);
                    udp.step(
                        Time(0),
                        &mut FromIter([datagram(&corrupt, true)].into_iter()),
                    );
                    assert!(udp.next().is_none());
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
                let Output::Received {
                    payload: received, ..
                } = udp.next().ok_or("missing delivery")?
                else {
                    return Err("bound port rejected");
                };
                assert!(received.as_ref() == data);
            }
        }
        let bytes = wire(53, &[])?;
        let mut no_ports = Udp::new([], true);
        no_ports.step(Time(0), &mut FromIter([datagram(&bytes, true)].into_iter()));
        assert!(matches!(no_ports.next(), Some(Output::PortUnreachable(_))));
        Ok(())
    }
}

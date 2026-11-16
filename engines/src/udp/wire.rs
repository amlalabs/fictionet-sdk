use super::*;
use fictionet_codec::Fed;
use fictionet_codec::{checksum::Internet, parse::Bytewise};

/// Adds an address to a pseudo-header sum.
fn run_address(sum: &mut Internet, address: &Address) {
    match address {
        Address::V4(bytes) => {
            sum.run(bytes);
        }
        Address::V6(bytes) => {
            sum.run(bytes);
        }
    }
}

/// The pseudo-header sum (RFC 768 for IPv4, RFC 8200 section 8.1 for IPv6).
/// IPv6's 32-bit length and next-header fields hold the same 16-bit words
/// as IPv4's protocol and length, so one sum serves both.
fn pseudo(source: &Address, destination: &Address, length: [u8; 2]) -> Internet {
    let mut sum = Internet::new();
    run_address(&mut sum, source);
    run_address(&mut sum, destination);
    sum.run(&[0, 17]);
    sum.run(&length);
    sum
}

fn decode(now: Time, source: &Address, destination: &Address, bytes: &[u8]) -> Option<Header> {
    if !same_family(source, destination) {
        return None;
    }
    let mut parser = Header::parser();
    parser.step(now, &mut Piece::new(bytes));
    let header = match parser.next() {
        Some(Ok(Fed::Last(header))) => header,
        _ => return None,
    };
    let length = header.payload_length.checked_add(8)?;
    let wire = bytes.get(..usize::from(length))?;
    if header.checksum == 0 {
        // IPv6 receivers discard a zero checksum (RFC 8200 section 8.1).
        return match source {
            Address::V4(_) => Some(header),
            Address::V6(_) => None,
        };
    }
    let mut sum = pseudo(source, destination, length.to_be_bytes());
    sum.run(wire);
    if sum.value() != 0 {
        return None;
    }
    Some(header)
}

impl<B: AsRef<[u8]>> Takes<IpInput<B>> for Udp<B> {
    fn room(&self) -> bool {
        Takes::<Heard<B>>::room(self)
    }
    fn take(&mut self, now: Time, input: IpInput<B>) {
        let IpInput::Datagram(datagram) = input;
        let header = decode(
            now,
            &datagram.source,
            &datagram.destination,
            datagram.bytes.as_ref(),
        );
        Takes::take(self, now, Heard { header, datagram });
    }
}
impl<B: AsRef<[u8]>> SM<IpInput<B>> for Udp<B> {
    fn step<I: Source<IpInput<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        drive(self, now, inputs)
    }
}

impl<B: AsRef<[u8]>> Source<Event<B>> for Udp<B> {
    fn next(&mut self) -> Option<Event<B>> {
        if let Some((asked, port)) = self.take_answer() {
            return Some(Event::Bound { asked, port });
        }
        let (header, mut datagram) = self.take_received()?;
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

impl<B: AsRef<[u8]>> Source<IpOutput<B>> for Udp<B> {
    fn next(&mut self) -> Option<IpOutput<B>> {
        let Some(pending) = self.take_pending() else {
            return self.report.take().map(IpOutput::PortUnreachable);
        };
        match pending {
            Pending::Send {
                source,
                destination,
                source_port,
                destination_port,
                payload,
                length,
            } => {
                let [s0, s1] = source_port.to_be_bytes();
                let [d0, d1] = destination_port.to_be_bytes();
                let [l0, l1] = length.to_be_bytes();
                let mut sum = pseudo(&source, &destination, [l0, l1]);
                sum.run(&[s0, s1, d0, d1, l0, l1, 0, 0]);
                sum.run(payload.as_ref());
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

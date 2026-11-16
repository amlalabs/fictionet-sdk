use super::*;
use fictionet_codec::Fed;
use fictionet_codec::{checksum::Internet, parse::Bytewise};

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
        sum.run(&source);
        sum.run(&destination);
        sum.run(&[0, 17]);
        sum.run(&length.to_be_bytes());
        sum.run(wire);
        if sum.value() != 0 {
            return None;
        }
    }
    Some(header)
}

impl<B: AsRef<[u8]>, const PORTS: usize> Takes<IpInput<B>> for Udp<B, PORTS> {
    fn room(&self) -> bool {
        true
    }
    fn take(&mut self, now: Time, input: IpInput<B>) {
        let IpInput::Datagram(datagram) = input;
        let header = decode(
            now,
            datagram.source,
            datagram.destination,
            datagram.bytes.as_ref(),
        );
        Takes::take(self, now, Heard { header, datagram });
    }
}
impl<B: AsRef<[u8]>, const PORTS: usize> SM<IpInput<B>> for Udp<B, PORTS> {
    fn step<I: Source<IpInput<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        drive(self, now, inputs)
    }
}

impl<B: AsRef<[u8]>, const PORTS: usize> Source<Event<B>> for Udp<B, PORTS> {
    fn next(&mut self) -> Option<Event<B>> {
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

impl<B: AsRef<[u8]>, const PORTS: usize> Source<IpOutput<B>> for Udp<B, PORTS> {
    fn next(&mut self) -> Option<IpOutput<B>> {
        match self.take_pending()? {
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
                sum.run(&source);
                sum.run(&destination);
                sum.run(&[0, 17]);
                sum.run(&[l0, l1]);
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

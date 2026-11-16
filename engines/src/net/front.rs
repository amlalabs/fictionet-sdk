use super::*;
use crate::shape::{Takes, drive};
use fictionet_codec::{Fed, layout::Layout};
use fictionet_core::{Piece, SM, Source};
use fictionet_protocols::ip as wire;

/// The destination of an IPv4 or IPv6 packet, read by the proved parsers.
fn destination(now: Time, bytes: &[u8]) -> Option<Address> {
    match bytes.first() {
        Some(first) if first >> 4 == 4 => {
            let mut parser = wire::ReadIpv4::new();
            parser.step(now, &mut Piece::new(bytes));
            match parser.next() {
                Some(Ok(Fed::Last(header))) => Some(Address::V4(header.destination)),
                _ => None,
            }
        }
        Some(first) if first >> 4 == 6 => {
            let mut parser = wire::Ipv6::parser();
            parser.step(now, &mut Piece::new(bytes));
            match parser.next() {
                Some(Ok(Fed::Last(header))) => Some(Address::V6(header.destination)),
                _ => None,
            }
        }
        _ => None,
    }
}

impl<P: AsRef<[u8]>> Takes<P> for Net<P> {
    fn room(&self) -> bool {
        true
    }
    fn take(&mut self, now: Time, packet: P) {
        let to = destination(now, packet.as_ref());
        let from = self.at;
        self.arrive(now, Sent { from, to, packet });
    }
}

impl<P: AsRef<[u8]>> SM<P> for Net<P> {
    fn step<I: Source<P>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        drive(self, now, inputs)
    }
}

impl<P: AsRef<[u8]>> Source<P> for Net<P> {
    fn next(&mut self) -> Option<P> {
        let port = self.at;
        self.deliver(port)
    }
}

impl<P> Source<Dropped> for Net<P> {
    fn next(&mut self) -> Option<Dropped> {
        self.notes.pop_front()
    }
}

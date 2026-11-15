//! The far end of a stack of `Reply` over `Framer` over `Reorder`, with a
//! `Tunnel` and another `Reorder` for each further layer, over `Wire`.
//!
//! It is written out plainly over `Vec`s and shares no code with the
//! machines, so a test that sends through it and reads back through it
//! states what the stack must do without repeating how the stack does it.

use std::collections::BTreeMap;

/// The address every frame carries.
pub const ADDR: u8 = 9;

/// Two bytes of length, the extra header bytes, and the body.
fn prefixed(extra: &[u8], body: &[u8]) -> Vec<u8> {
    let mut out = (body.len() as u16).to_be_bytes().to_vec();
    out.extend_from_slice(extra);
    out.extend_from_slice(body);
    out
}

/// One direction of one layer coming back: numbered datagrams put in order
/// into a stream.
#[derive(Default)]
struct Join {
    want: u32,
    early: BTreeMap<u32, Vec<u8>>,
    stream: Vec<u8>,
}

impl Join {
    fn feed(&mut self, datagram: &[u8]) {
        let (number, bytes) = datagram.split_at(4);
        let number = u32::from_be_bytes(number.try_into().unwrap());
        if number >= self.want {
            self.early.insert(number, bytes.to_vec());
        }
        while let Some(bytes) = self.early.remove(&self.want) {
            self.stream.extend_from_slice(&bytes);
            self.want += 1;
        }
    }

    /// The whole records now in the stream, without their headers.
    fn records(&mut self, extra: usize) -> Vec<Vec<u8>> {
        let mut out = Vec::new();
        loop {
            let head = 2 + extra;
            if self.stream.len() < head {
                return out;
            }
            let length = usize::from(u16::from_be_bytes([self.stream[0], self.stream[1]]));
            if self.stream.len() < head + length {
                return out;
            }
            out.push(self.stream[head..head + length].to_vec());
            self.stream.drain(..head + length);
        }
    }
}

/// The far end.
pub struct Far {
    /// How many bytes of stream it puts in one datagram.
    piece: usize,
    /// The next number of each layer going out. Layer 0 is the one under
    /// the framer.
    sent: Vec<u32>,
    joins: Vec<Join>,
}

impl Far {
    /// A far end for a stack with `layers` `Reorder`s.
    pub fn new(layers: usize, piece: usize) -> Self {
        Far {
            piece,
            sent: vec![0; layers],
            joins: (0..layers).map(|_| Join::default()).collect(),
        }
    }

    /// The frames that carry one message, in order.
    pub fn send(&mut self, message: &[u8]) -> Vec<Vec<u8>> {
        let mut stream = prefixed(&[], message);
        let layers = self.sent.len();
        for layer in 0..layers {
            let mut datagrams = Vec::new();
            for piece in stream.chunks(self.piece) {
                let mut datagram = self.sent[layer].to_be_bytes().to_vec();
                datagram.extend_from_slice(piece);
                self.sent[layer] += 1;
                datagrams.push(datagram);
            }
            if layer + 1 == layers {
                return datagrams
                    .iter()
                    .map(|datagram| [&[ADDR][..], datagram].concat())
                    .collect();
            }
            stream = datagrams
                .iter()
                .flat_map(|datagram| prefixed(&[ADDR], datagram))
                .collect();
        }
        Vec::new()
    }

    /// The messages one more frame from the stack completes.
    pub fn receive(&mut self, frame: &[u8]) -> Vec<Vec<u8>> {
        assert_eq!(
            frame[0], ADDR,
            "a frame goes back to the address it came from"
        );
        let mut datagrams = vec![frame[1..].to_vec()];
        for layer in (0..self.joins.len()).rev() {
            for datagram in &datagrams {
                self.joins[layer].feed(datagram);
            }
            datagrams = self.joins[layer].records(usize::from(layer > 0));
        }
        datagrams
    }
}

//! The far end of a stack of `Reply` over `Framer` over `Reorder`, with a
//! `Tunnel` and another `Reorder` for each further layer, over `Wire`.
//!
//! It is plain code over `Vec`s and shares nothing with the machines, so
//! a test that sends through it and reads back through it states what the
//! stack must do without repeating how the stack does it.

use std::collections::BTreeMap;

/// The address every frame carries.
pub const ADDR: u8 = 9;

/// A length of two bytes, then `extra`, then `body`.
fn record(extra: &[u8], body: &[u8]) -> Vec<u8> {
    let mut out = (body.len() as u16).to_be_bytes().to_vec();
    out.extend_from_slice(extra);
    out.extend_from_slice(body);
    out
}

/// One layer coming back: numbered datagrams joined in order into a
/// stream, whatever order they come in and however often.
#[derive(Default)]
struct Joined {
    next: u32,
    waiting: BTreeMap<u32, Vec<u8>>,
    stream: Vec<u8>,
}

impl Joined {
    fn take(&mut self, datagram: &[u8]) {
        let (number, bytes) = datagram.split_at(4);
        let number = u32::from_be_bytes(number.try_into().unwrap());
        if number >= self.next {
            self.waiting.insert(number, bytes.to_vec());
        }
        while let Some(bytes) = self.waiting.remove(&self.next) {
            self.stream.extend_from_slice(&bytes);
            self.next += 1;
        }
    }

    /// The whole records now in the stream, each without its header of a
    /// length and `extra` more bytes.
    fn records(&mut self, extra: usize) -> Vec<Vec<u8>> {
        let head = 2 + extra;
        let mut out = Vec::new();
        while self.stream.len() >= head {
            let length = usize::from(u16::from_be_bytes([self.stream[0], self.stream[1]]));
            if self.stream.len() < head + length {
                break;
            }
            out.push(self.stream[head..head + length].to_vec());
            self.stream.drain(..head + length);
        }
        out
    }
}

/// The far end.
pub struct Far {
    /// The most stream bytes it puts in one datagram.
    piece: usize,
    /// The next number of each layer going out. Layer 0 is the one under
    /// the framer.
    numbers: Vec<u32>,
    back: Vec<Joined>,
}

impl Far {
    /// A far end for a stack with `layers` `Reorder`s.
    pub fn new(layers: usize, piece: usize) -> Self {
        Far {
            piece,
            numbers: vec![0; layers],
            back: (0..layers).map(|_| Joined::default()).collect(),
        }
    }

    /// The frames that carry one message, in order.
    pub fn send(&mut self, message: &[u8]) -> Vec<Vec<u8>> {
        let mut stream = record(&[], message);
        for layer in 0..self.numbers.len() {
            let mut datagrams = Vec::new();
            for piece in stream.chunks(self.piece) {
                let mut datagram = self.numbers[layer].to_be_bytes().to_vec();
                datagram.extend_from_slice(piece);
                self.numbers[layer] += 1;
                datagrams.push(datagram);
            }
            if layer + 1 == self.numbers.len() {
                return datagrams
                    .iter()
                    .map(|datagram| [&[ADDR][..], datagram].concat())
                    .collect();
            }
            stream = datagrams
                .iter()
                .flat_map(|datagram| record(&[ADDR], datagram))
                .collect();
        }
        Vec::new()
    }

    /// The messages one more frame from the stack completes.
    pub fn receive(&mut self, frame: &[u8]) -> Vec<Vec<u8>> {
        assert_eq!(frame[0], ADDR, "a frame goes back where it came from");
        let mut datagrams = vec![frame[1..].to_vec()];
        for layer in (0..self.back.len()).rev() {
            for datagram in &datagrams {
                self.back[layer].take(datagram);
            }
            datagrams = self.back[layer].records(usize::from(layer > 0));
        }
        datagrams
    }
}

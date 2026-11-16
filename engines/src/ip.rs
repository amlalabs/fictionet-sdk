//! Ethernet and IP endpoint framing, fragment reassembly and control messages.
//!
//! Fragment capacities are chosen by the
//! world. Payload buffers are moved, never cloned or copied. Neighbor and ICMP
//! messages go to the world's policy machine after validation. The world owns
//! address assignment, neighbor policy and the choice of outbound MAC address.

use crate::shape::{Gives, Takes, Timed, drive, sweep};
use fictionet_core::{Piece, SM, Source, Time, Timers};
use fictionet_protocols::{arp, icmp, ip as wire, ndp};
mod front;
#[cfg(test)]
use core::net::Ipv6Addr;
#[cfg(test)]
use fictionet_codec::{Emit, Fed, Parse, layout::Layout, parse::Span};
#[cfg(test)]
use fictionet_protocols::ethernet;
#[cfg(test)]
use front::read;

mod reassembly;
use reassembly::Coverage;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Address {
    V4([u8; 4]),
    V6([u8; 16]),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Header,
    Length,
    Capacity,
    Overlap,
    Expired,
    Unsupported,
    Checksum,
    FragmentedNeighbor,
}

/// Facts from the first fragment, or from an unfragmented datagram.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Header {
    pub source: Address,
    pub destination: Address,
    pub protocol: u8,
    pub hop_limit: u8,
    pub traffic_class: u8,
    pub flow_label: u32,
    pub options: [u8; 40],
    pub options_len: usize,
    pub extension_length: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Key {
    source: Address,
    destination: Address,
    identification: u32,
    protocol: u8,
}

enum Fragment<B> {
    Empty,
    Held { offset: usize, bytes: Piece<B> },
}

/// A datagram gives its original buffers in byte order, once each.
pub struct Datagram<B, const F: usize> {
    pub header: Header,
    fragments: [Fragment<B>; F],
    cursor: usize,
    length: usize,
}

impl<B, const F: usize> Datagram<B, F> {
    pub fn len(&self) -> usize {
        self.length
    }

    pub fn is_empty(&self) -> bool {
        self.length == 0
    }
}

impl<B: AsRef<[u8]>, const F: usize> Gives<Result<Piece<B>, Error>> for Datagram<B, F> {
    fn rows(&self) -> usize {
        F
    }

    fn give(&mut self, row: usize) -> Option<Result<Piece<B>, Error>> {
        let at = F.checked_sub(row)?.checked_sub(1)?;
        let slot = self.fragments.get_mut(at)?;
        if !matches!(slot, Fragment::Held { offset, .. } if *offset == self.cursor) {
            return None;
        }
        match core::mem::replace(slot, Fragment::Empty) {
            Fragment::Held { bytes, .. } => match self.cursor.checked_add(bytes.len()) {
                Some(cursor) => {
                    self.cursor = cursor;
                    Some(Ok(bytes))
                }
                None => Some(Err(Error::Length)),
            },
            Fragment::Empty => None,
        }
    }
}

impl<B: AsRef<[u8]>, const F: usize> Source<Piece<B>> for Datagram<B, F> {
    fn next(&mut self) -> Option<Piece<B>> {
        sweep(self, 0)?.1.ok()
    }
}

/// Validated control messages retain their complete datagram, including options.
pub enum Event<B, const F: usize> {
    Datagram(Datagram<B, F>),
    Arp(arp::Packet),
    Icmp {
        header: icmp::Header,
        datagram: Datagram<B, F>,
    },
    Neighbor {
        header: ndp::Header,
        datagram: Datagram<B, F>,
    },
}

pub enum Command {
    SetHopLimit(u8),
}

/// Outbound IP datagrams are not fragmented. Oversize payloads are rejected.
pub struct Send<B> {
    pub source_mac: [u8; 6],
    pub destination_mac: [u8; 6],
    pub header: Header,
    pub identification: u16,
    pub payload: Piece<B>,
}

/// An Ethernet frame excluding padding and the frame check sequence.
pub struct Frame<B> {
    header: [u8; 74],
    length: usize,
    at: usize,
    payload: Option<Piece<B>>,
}

impl<B: AsRef<[u8]>> Source<u8> for Frame<B> {
    fn ready(&self) -> &[u8] {
        if self.at < self.length {
            match self.header.get(self.at..self.length) {
                Some(bytes) => bytes,
                None => &[],
            }
        } else {
            match &self.payload {
                Some(piece) => piece.ready(),
                None => &[],
            }
        }
    }

    fn skip(&mut self, count: usize) {
        if self.at < self.length {
            self.at = self
                .at
                .saturating_add(count.min(self.length.saturating_sub(self.at)));
        } else if let Some(piece) = &mut self.payload {
            piece.skip(count);
        }
    }

    fn next(&mut self) -> Option<u8> {
        if self.at < self.length {
            let byte = *self.header.get(self.at)?;
            self.at = self.at.checked_add(1)?;
            Some(byte)
        } else {
            self.payload.as_mut()?.next()
        }
    }
}

enum State<B, const F: usize> {
    Empty,
    Gathering {
        key: Key,
        coverage: Coverage<F>,
        datagram: Datagram<B, F>,
    },
    Discarding(Key),
}

/// Timers are exclusively owned and use table indices as keys. The timeout is
/// supplied in world clock units; IPv6 requires sixty seconds in those units.
pub struct Ip<B, T, const D: usize, const F: usize> {
    states: [State<B, F>; D],
    timers: T,
    timeout: u64,
    hop_limit: u8,
    out: Option<Result<Said<B, F>, Error>>,
    wake: Option<Time>,
    frame: Option<Result<Frame<B>, Error>>,
}

enum Heard<B> {
    Arp(arp::Packet),
    Packet {
        header: Header,
        identification: u32,
        offset: usize,
        more: bool,
        fragmented: bool,
        fragment_header: bool,
        bytes: Piece<B>,
    },
}
enum Said<B, const F: usize> {
    Arp(arp::Packet),
    Datagram(Datagram<B, F>, bool),
}

impl<B: AsRef<[u8]>, T: Timers<usize>, const D: usize, const F: usize> Ip<B, T, D, F> {
    pub fn new(mut timers: T, timeout: u64, hop_limit: u8) -> Result<Self, Error> {
        if D == 0 || F == 0 || timeout == 0 {
            return Err(Error::Capacity);
        }
        let mut at = 0;
        while at < D {
            timers.cancel(&at);
            at = at.saturating_add(1);
        }
        Ok(Self {
            states: [const { State::Empty }; D],
            timers,
            timeout,
            hop_limit,
            out: None,
            wake: None,
            frame: None,
        })
    }

    fn receive(&mut self, now: Time, heard: Heard<B>) -> Result<Option<Said<B, F>>, Error> {
        let Heard::Packet {
            header,
            identification,
            offset,
            more,
            fragmented,
            fragment_header,
            bytes,
        } = heard
        else {
            let Heard::Arp(packet) = heard else {
                return Err(Error::Header);
            };
            return Ok(Some(Said::Arp(packet)));
        };
        let key = Key {
            source: header.source,
            destination: header.destination,
            identification,
            protocol: if matches!(header.source, Address::V4(_)) {
                header.protocol
            } else {
                0
            },
        };
        if !fragmented {
            let mut datagram = Datagram {
                header,
                fragments: [const { Fragment::Empty }; F],
                cursor: 0,
                length: bytes.len(),
            };
            *datagram.fragments.get_mut(0).ok_or(Error::Capacity)? =
                Fragment::Held { offset: 0, bytes };
            return Ok(Some(Said::Datagram(datagram, fragment_header)));
        }
        let mut found = None;
        let mut vacant = None;
        let mut at = 0;
        while at < D {
            match self.states.get(at) {
                Some(State::Gathering { key: other, .. } | State::Discarding(other))
                    if *other == key =>
                {
                    found = Some(at)
                }
                Some(State::Empty) if vacant.is_none() => vacant = Some(at),
                _ => {}
            }
            at = at.saturating_add(1);
        }
        let index = found.or(vacant).ok_or(Error::Capacity)?;
        let state = self.states.get_mut(index).ok_or(Error::Capacity)?;
        if matches!(state, State::Discarding(_)) {
            return Err(Error::Overlap);
        }
        if matches!(state, State::Empty) {
            let deadline = Time(now.0.checked_add(self.timeout).ok_or(Error::Length)?);
            *state = State::Gathering {
                key,
                coverage: Coverage::new(),
                datagram: Datagram {
                    header,
                    fragments: [const { Fragment::Empty }; F],
                    cursor: 0,
                    length: 0,
                },
            };
            self.timers.set(index, deadline);
        }
        let mut complete = false;
        let mut failure = None;
        if let State::Gathering {
            coverage, datagram, ..
        } = state
        {
            if header.protocol != datagram.header.protocol {
                failure = Some(Error::Header);
            } else {
                let position = coverage.count;
                match coverage.insert(offset, bytes.len(), more) {
                    Ok(done) => {
                        if let Some(slot) = datagram.fragments.get_mut(position) {
                            *slot = Fragment::Held { offset, bytes };
                            datagram.length = coverage.received;
                            if offset == 0 {
                                datagram.header = header;
                            }
                            complete = done;
                        } else {
                            failure = Some(Error::Capacity);
                        }
                    }
                    Err(error) => failure = Some(error),
                }
            }
        }
        if let Some(error) = failure {
            *state = State::Discarding(key);
            return Err(error);
        }
        if complete {
            self.timers.cancel(&index);
            match core::mem::replace(state, State::Empty) {
                State::Gathering { datagram, .. } => {
                    let overhead = if matches!(datagram.header.source, Address::V4(_)) {
                        20usize
                            .checked_add(datagram.header.options_len)
                            .ok_or(Error::Length)?
                    } else {
                        datagram.header.extension_length
                    };
                    if datagram.len().checked_add(overhead).ok_or(Error::Length)? > 65535 {
                        Err(Error::Length)
                    } else {
                        Ok(Some(Said::Datagram(datagram, true)))
                    }
                }
                _ => Err(Error::Header),
            }
        } else {
            Ok(None)
        }
    }
}

impl<B: AsRef<[u8]>, T: Timers<usize>, const D: usize, const F: usize> Timed for Ip<B, T, D, F> {
    fn tick(&mut self, now: Time) -> bool {
        let mut changed = false;
        if self.out.is_none()
            && let Some(index) = self.timers.pop_due(now)
        {
            if let Some(state) = self.states.get_mut(index) {
                *state = State::Empty;
            }
            self.out = Some(Err(Error::Expired));
            changed = true;
        }
        self.wake = self.timers.next_deadline();
        changed
    }
    fn wake(&self) -> Option<Time> {
        self.wake
    }
}
impl<B: AsRef<[u8]>, T: Timers<usize>, const D: usize, const F: usize>
    Takes<Result<Heard<B>, Error>> for Ip<B, T, D, F>
{
    fn room(&self) -> bool {
        self.out.is_none()
    }
    fn take(&mut self, now: Time, heard: Result<Heard<B>, Error>) {
        match heard.and_then(|value| self.receive(now, value)) {
            Ok(Some(said)) => self.out = Some(Ok(said)),
            Ok(None) => {}
            Err(error) => self.out = Some(Err(error)),
        }
        self.wake = self.timers.next_deadline();
    }
}
impl<B: AsRef<[u8]>, T: Timers<usize>, const D: usize, const F: usize> Takes<Command>
    for Ip<B, T, D, F>
{
    fn room(&self) -> bool {
        true
    }
    fn take(&mut self, _now: Time, command: Command) {
        let Command::SetHopLimit(value) = command;
        self.hop_limit = value;
    }
}
impl<B: AsRef<[u8]>, T: Timers<usize>, const D: usize, const F: usize> SM<Command>
    for Ip<B, T, D, F>
{
    fn step<I: Source<Command>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        drive(self, now, inputs)
    }
}
impl<B: AsRef<[u8]>, T: Timers<usize>, const D: usize, const F: usize>
    Takes<Result<Frame<B>, Error>> for Ip<B, T, D, F>
{
    fn room(&self) -> bool {
        self.frame.is_none()
    }
    fn take(&mut self, _now: Time, frame: Result<Frame<B>, Error>) {
        self.frame = Some(frame);
    }
}
impl<B, T, const D: usize, const F: usize> Ip<B, T, D, F> {
    fn take_said(&mut self) -> Option<Result<Said<B, F>, Error>> {
        self.out.take()
    }
}
impl<B, T, const D: usize, const F: usize> Source<Result<Frame<B>, Error>> for Ip<B, T, D, F> {
    fn next(&mut self) -> Option<Result<Frame<B>, Error>> {
        self.frame.take()
    }
}
#[cfg(test)]
mod tests;

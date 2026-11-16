//! Unprotected routing fields, read before packet header protection is removed.

use fictionet_codec::parse::Span;
use fictionet_codec::view::{Name, Place, Value, View};
use fictionet_codec::{Fed, Flaw, Parse};
use fictionet_core::{SM, Source, Time};

use super::{Error, MAX_DATAGRAM, VERSION_1, VERSION_2};

/// Positions refer to the datagram. Protected packet-number bits are ignored.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Route {
    pub first: u8,
    pub version: u32,
    pub destination: Span,
    pub source: Span,
    pub token: Span,
    pub end: usize,
}

#[derive(Clone, Copy)]
enum At {
    First,
    Version,
    DestinationLength,
    Destination,
    SourceLength,
    Source,
    TokenLength,
    Token,
    Done,
}

/// Retains values and positions only; stops before protected packet numbers.
pub struct ReadRoute {
    route: Route,
    at: At,
    short_length: u8,
    left: usize,
    integer: u64,
    width: u8,
    have: u8,
    out: Option<Result<Fed<Route>, Error>>,
}

impl ReadRoute {
    pub fn new(short_length: u8) -> Result<Self, Error> {
        if short_length > 20 {
            return Err(Error::ConnectionId);
        }
        Ok(Self {
            route: Route {
                first: 0,
                version: 0,
                destination: Span::EMPTY,
                source: Span::EMPTY,
                token: Span::EMPTY,
                end: 0,
            },
            at: At::First,
            short_length,
            left: 0,
            integer: 0,
            width: 0,
            have: 0,
            out: None,
        })
    }

    fn finish(&mut self) {
        self.at = At::Done;
        self.out = Some(Ok(Fed::Last(self.route)));
    }

    fn after_destination(&mut self) {
        self.route.destination.end = self.route.end;
        if self.route.first & 128 == 0 {
            self.finish();
        } else {
            self.at = At::SourceLength;
        }
    }

    fn after_source(&mut self) -> Result<(), Error> {
        self.route.source.end = self.route.end;
        let supported = matches!(self.route.version, VERSION_1 | VERSION_2);
        if supported && self.route.first & 64 == 0 {
            return Err(Error::FixedBit);
        }
        let kind = (self.route.first >> 4) & 3;
        let initial = (self.route.version == VERSION_1 && kind == 0)
            || (self.route.version == VERSION_2 && kind == 1);
        if initial {
            self.at = At::TokenLength;
        } else {
            self.finish();
        }
        Ok(())
    }

    fn byte(&mut self, byte: u8) -> Result<(), Error> {
        self.route.end = self.route.end.checked_add(1).ok_or(Error::Length)?;
        if self.route.end > MAX_DATAGRAM {
            return Err(Error::Length);
        }
        match self.at {
            At::First => {
                self.route.first = byte;
                if byte & 128 != 0 {
                    self.at = At::Version;
                    self.left = 4;
                } else {
                    if byte & 64 == 0 {
                        return Err(Error::FixedBit);
                    }
                    self.route.destination.start = self.route.end;
                    self.left = usize::from(self.short_length);
                    self.at = At::Destination;
                    if self.left == 0 {
                        self.after_destination();
                    }
                }
            }
            At::Version => {
                self.route.version = (self.route.version << 8) | u32::from(byte);
                self.left = self.left.checked_sub(1).ok_or(Error::Length)?;
                if self.left == 0 {
                    self.at = At::DestinationLength;
                }
            }
            At::DestinationLength | At::SourceLength => {
                if matches!(self.route.version, VERSION_1 | VERSION_2) && byte > 20 {
                    return Err(Error::ConnectionId);
                }
                self.left = usize::from(byte);
                if matches!(self.at, At::DestinationLength) {
                    self.route.destination.start = self.route.end;
                    self.at = At::Destination;
                    if self.left == 0 {
                        self.after_destination();
                    }
                } else {
                    self.route.source.start = self.route.end;
                    self.at = At::Source;
                    if self.left == 0 {
                        self.after_source()?;
                    }
                }
            }
            At::Destination | At::Source => {
                self.left = self.left.checked_sub(1).ok_or(Error::Length)?;
                if self.left == 0 {
                    if matches!(self.at, At::Destination) {
                        self.after_destination();
                    } else {
                        self.after_source()?;
                    }
                }
            }
            At::TokenLength => {
                if self.have == 0 {
                    self.width = 1u8 << (byte >> 6);
                    self.integer = u64::from(byte & 63);
                } else {
                    self.integer = (self.integer << 8) | u64::from(byte);
                }
                self.have = self.have.saturating_add(1);
                if self.have == self.width {
                    self.left = usize::try_from(self.integer).or(Err(Error::Length))?;
                    if self.left > MAX_DATAGRAM.saturating_sub(self.route.end) {
                        return Err(Error::Length);
                    }
                    self.route.token.start = self.route.end;
                    self.at = At::Token;
                    if self.left == 0 {
                        self.route.token.end = self.route.end;
                        self.finish();
                    }
                }
            }
            At::Token => {
                self.left = self.left.checked_sub(1).ok_or(Error::Length)?;
                if self.left == 0 {
                    self.route.token.end = self.route.end;
                    self.finish();
                }
            }
            At::Done => {}
        }
        Ok(())
    }
}

impl SM<u8> for ReadRoute {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut did = false;
        let mut running = !matches!(self.at, At::Done);
        while running {
            match inputs.next() {
                None => running = false,
                Some(byte) => {
                    did = true;
                    if let Err(error) = self.byte(byte) {
                        self.out = Some(Err(error));
                        self.at = At::Done;
                    }
                    running = !matches!(self.at, At::Done);
                }
            }
        }
        if did { Some(now) } else { None }
    }
}

impl Source<Result<Fed<Route>, Error>> for ReadRoute {
    fn next(&mut self) -> Option<Result<Fed<Route>, Error>> {
        self.out.take()
    }
}

impl Parse for ReadRoute {
    type Out = Route;
    type Error = Error;

    fn end(&mut self) -> Result<(), Error> {
        if matches!(self.at, At::Done) {
            Ok(())
        } else {
            self.at = At::Done;
            let error = Error::Shape(Flaw::Cut);
            self.out = Some(Err(error));
            Err(error)
        }
    }

    fn reset(&mut self) {
        if let Ok(parser) = Self::new(self.short_length) {
            *self = parser;
        }
    }

    fn show<V: View>(&self, found: &Route, place: Place<'_>, output: &mut V) {
        for (name, span) in [
            ("destination", found.destination),
            ("source", found.source),
            ("token", found.token),
        ] {
            let span = place.span(span);
            let value = match span.of(place.input) {
                Some(bytes) => Value::Bytes(bytes),
                None => Value::Missing,
            };
            output.field(Name::Is(name), span, value);
        }
    }
}

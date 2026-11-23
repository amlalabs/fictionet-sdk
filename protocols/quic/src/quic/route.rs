//! Unprotected routing fields, read before packet header protection is removed.

use fictionet_codec::parse::Span;
use fictionet_codec::view::{Name, Place, View};
use fictionet_codec::{Fed, Flaw, Parse};
use fictionet_codec::{SM, Source};
use fictionet_core::Time;

use super::{Error, MAX_DATAGRAM, VERSION_1, VERSION_2};

/// Positions refer to the datagram. Protected packet-number bits are ignored.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Route {
    /// First byte as carried on the wire.
    pub first: u8,
    /// Version from the long header, or zero for a short header.
    pub version: u32,
    /// Span of the destination connection ID.
    pub destination: Span,
    /// Span of the source connection ID, empty for a short header.
    pub source: Span,
    /// Initial token span, empty for other packets.
    pub token: Span,
    /// First byte after the routing fields.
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
    /// Starts reading the routing fields, using the given short-header ID width.
    ///
    /// # Errors
    ///
    /// Returns [`Error::ConnectionId`] if the width exceeds 20 bytes.
    pub const fn new(short_length: u8) -> Result<Self, Error> {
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

    const fn finish(&mut self) {
        self.at = At::Done;
        self.out = Some(Ok(Fed::Last(self.route)));
    }

    const fn after_destination(&mut self) {
        self.route.destination.end = self.route.end;
        if self.route.first & 128 == 0 {
            self.finish();
        } else {
            self.at = At::SourceLength;
        }
    }

    const fn after_source(&mut self) -> Result<(), Error> {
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

    const fn check_id_length(version: u32, byte: u8) -> Result<(), Error> {
        if matches!(version, VERSION_1 | VERSION_2) && byte > 20 {
            return Err(Error::ConnectionId);
        }
        Ok(())
    }

    fn token_length_byte(&mut self, byte: u8) -> Result<(), Error> {
        if self.have == 0 {
            self.width = 1u8 << (byte >> 6);
            self.integer = u64::from(byte & 63);
        } else {
            self.integer = (self.integer << 8) | u64::from(byte);
        }
        self.have = self.have.saturating_add(1);
        if self.have == self.width {
            let Some(left) = fictionet_codec::parse::count_of(self.integer) else {
                return Err(Error::Length);
            };
            self.left = left;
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
        Ok(())
    }

    fn advance_byte(&mut self, byte: u8) -> Result<(), Error> {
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
                Self::check_id_length(self.route.version, byte)?;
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
            At::TokenLength => self.token_length_byte(byte)?,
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

impl fictionet_codec::parse::Bytewise for ReadRoute {
    fn full(&self) -> bool {
        matches!(self.at, At::Done) || self.out.is_some()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }
        if let Err(error) = self.advance_byte(byte) {
            self.out = Some(Err(error));
            self.at = At::Done;
        }
    }
}

impl SM<u8> for ReadRoute {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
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
        let destination = place.span(found.destination);
        output.field(
            Name::Is("destination"),
            destination,
            place.bytes(destination),
        );
        let source = place.span(found.source);
        output.field(Name::Is("source"), source, place.bytes(source));
        let token = place.span(found.token);
        output.field(Name::Is("token"), token, place.bytes(token));
    }
}

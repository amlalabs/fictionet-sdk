//! SSH connection messages from RFC 4254.
//!
//! `GLOBAL_REQUEST`, `REQUEST_SUCCESS`, `REQUEST_FAILURE`, `CHANNEL_OPEN`,
//! `CHANNEL_OPEN_CONFIRMATION`, `CHANNEL_OPEN_FAILURE`, `CHANNEL_WINDOW_ADJUST`,
//! `CHANNEL_DATA`, `CHANNEL_EXTENDED_DATA`, `CHANNEL_EOF`, `CHANNEL_CLOSE`,
//! `CHANNEL_REQUEST`, `CHANNEL_SUCCESS` and `CHANNEL_FAILURE`; RFC 4254 sections
//! 4 through 8. Named requests cover forwarding, X11, terminal allocation,
//! environment, shell, command, subsystem, window changes, flow control,
//! signals and exits.
//!
//! Input ends at the transport payload boundary. Unknown named requests
//! retain spans through that boundary. The caller owns channels, windows,
//! authorization and process execution. Names are matched incrementally;
//! payloads stay in the caller's input.

use crate::ssh::{Boolean, Error, Language, MAX_PAYLOAD, Octets, ServiceName, Utf8};
use fictionet_codec::emit::{PutArray, PutBytes, PutUint};
use fictionet_codec::layout::{Layout, ToEnd, span_at};
use fictionet_codec::parse::Bytewise;
use fictionet_codec::parse::{Be, Seq, Span, rest};
use fictionet_codec::view::{Name, Place, Value, View};
use fictionet_codec::{Emit, Fed, Flaw, Parse, layout};
use fictionet_core::{Piece, SM, Source, Time};

/// Extended data type for channel standard error.
pub const STDERR: u32 = 1;
/// For extras: OpenSSH host key announcements, outside RFC 4254.
pub const HOSTKEYS: &str = "hostkeys-00@openssh.com";
/// For extras: OpenSSH host key proofs, outside RFC 4254.
pub const HOSTKEYS_PROVE: &str = "hostkeys-prove-00@openssh.com";

layout! {
    /// Terminal size in character cells and pixels.
    pub struct Dimensions {
        /// Width in character columns.
        columns: u32 be,
        /// Height in character rows.
        rows: u32 be,
        /// Width in pixels.
        pixel_width: u32 be,
        /// Height in pixels.
        pixel_height: u32 be,
    }
}
layout! {
    /// Addresses carried when opening a TCP forwarding channel.
    pub struct TcpIp else Error {
        /// Target host name or address.
        host: Octets,
        /// Target TCP port.
        port: u32 be,
        /// Originator host address.
        originator: Octets,
        /// Originator TCP port.
        originator_port: u32 be,
    }
}
layout! {
    /// Address on which the peer should listen for forwarding.
    pub struct Forward else Error {
        /// Bind address.
        address: Octets,
        /// Bind port, with zero requesting an allocated port.
        port: u32 be,
    }
}
layout! {
    /// Originator of a forwarded X11 channel.
    pub struct X11 else Error {
        /// Originator host address.
        originator: Octets,
        /// Originator TCP port.
        originator_port: u32 be,
    }
}
layout! {
    /// Request to forward X11 connections.
    pub struct X11Request else Error {
        /// Whether to forward a single connection only.
        single: Boolean,
        /// Authentication protocol name.
        protocol: Octets,
        /// Hexadecimal authentication cookie.
        cookie: Octets,
        /// X11 screen number.
        screen: u32 be,
    }
}
layout! {
    /// Common fields of a global request.
    pub struct GlobalHead else Error {
        /// Whether the sender requests a reply.
        want_reply: Boolean,
    }
}
layout! {
    /// Common fields of a channel open request.
    pub struct OpenHead {
        /// Channel identifier allocated by the sender.
        sender: u32 be,
        /// Initial receive window in bytes.
        window: u32 be,
        /// Largest data packet the sender accepts in bytes.
        max_packet: u32 be,
    }
}
layout! {
    /// Common fields of a channel request.
    pub struct RequestHead else Error {
        /// Whether the sender requests a reply.
        want_reply: Boolean,
    }
}
layout! {
    /// Request to set an environment variable for a session.
    pub struct Env else Error {
        /// Environment variable name.
        name: Octets,
        /// Value of the variable.
        value: Octets,
    }
}
layout! {
    /// Request to run a command in a session.
    pub struct Exec else Error {
        /// Command bytes supplied by the client.
        command: Octets,
    }
}
layout! {
    /// Request to start a named subsystem.
    pub struct Subsystem else Error {
        /// Subsystem name.
        name: ServiceName,
    }
}
layout! {
    /// Request to deliver a signal to the remote process.
    pub struct Signal else Error {
        /// Signal name without the SIG prefix.
        name: SignalName,
    }
}
layout! {
    /// Notification of the peer responsible for terminal flow control.
    pub struct XonXoff else Error {
        /// Whether the client may perform flow control.
        client: Boolean,
    }
}
layout! {
    /// Exit status of the remote process.
    pub struct ExitStatus {
        /// Process exit status.
        status: u32 be,
    }
}
layout! {
    /// Reports that a signal terminated the remote process.
    pub struct ExitSignal else Error {
        /// Signal that terminated the process.
        signal: SignalName,
        /// Whether the process dumped core.
        core_dumped: Boolean,
        /// Diagnostic message.
        message: Utf8,
        /// Language tag for the message.
        language: Language,
    }
}

fn signal_byte(index: u32, offset: usize) -> Option<u8> {
    match index {
        0 => b"ABRT".get(offset).copied(),
        1 => b"ALRM".get(offset).copied(),
        2 => b"FPE".get(offset).copied(),
        3 => b"HUP".get(offset).copied(),
        4 => b"ILL".get(offset).copied(),
        5 => b"INT".get(offset).copied(),
        6 => b"KILL".get(offset).copied(),
        7 => b"PIPE".get(offset).copied(),
        8 => b"QUIT".get(offset).copied(),
        9 => b"SEGV".get(offset).copied(),
        10 => b"TERM".get(offset).copied(),
        11 => b"USR1".get(offset).copied(),
        12 => b"USR2".get(offset).copied(),
        _ => None,
    }
}

fn signal_name(bytes: &[u8]) -> bool {
    if bytes.is_empty() || bytes.len() > crate::ssh::MAX_NAME {
        return false;
    }
    let mut extension = false;
    let mut domain = false;
    let mut offset = 0usize;
    while let Some(byte) = bytes.get(offset) {
        if *byte < 0x21 || *byte > 0x7e || *byte == b',' {
            return false;
        }
        // No branch on the flags kept across iterations: an '@' first or
        // after another is invalid, an '@' starts the domain, and any other
        // byte after the '@' is part of it.
        let at = *byte == b'@';
        if at & (extension | (offset == 0)) {
            return false;
        }
        domain = !at & (domain | extension);
        extension |= at;
        offset = offset.saturating_add(1);
    }
    let mut found = extension && domain;
    if bytes.len() >= 3 && bytes.len() <= 4 {
        let mut index = 0;
        while index < 13 {
            let mut same = signal_byte(index, bytes.len()).is_none();
            let mut offset = 0usize;
            while let Some(byte) = bytes.get(offset) {
                same &= signal_byte(index, offset) == Some(*byte);
                offset = offset.saturating_add(1);
            }
            found |= same;
            index += 1;
        }
    }
    found
}

/// Layout of a standard or extension signal name.
pub struct SignalName;
/// Incremental reader that validates a signal name.
pub struct ReadSignalName {
    name: <ServiceName as Layout<'static>>::Parser,
    used: usize,
    candidates: u64,
    extension: u8,
    domain: bool,
    done: bool,
    out: Option<Result<Fed<Span>, Error>>,
}
impl Bytewise for ReadSignalName {
    fn full(&self) -> bool {
        self.done || self.out.is_some()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }
        if let Some(offset) = self.used.checked_sub(4) {
            if byte == b'@' {
                self.extension = self.extension.saturating_add(1);
                self.domain = false;
                if offset == 0 {
                    self.extension = 2;
                }
            } else if self.extension > 0 {
                self.domain = true;
            }
            let mut index = 0;
            while index < 13 {
                if signal_byte(index, offset) != Some(byte) {
                    self.candidates &= !(1u64 << index);
                }
                index += 1;
            }
        }
        self.used = self.used.saturating_add(1);
        self.name.byte(byte);
        if let Some(found) = self.name.next() {
            self.done = true;
            self.out = Some(found.and_then(|found| {
                let span = found.found();
                let mut standard = false;
                let mut index = 0;
                while index < 13 {
                    standard |= signal_byte(index, span.len()).is_none()
                        && signal_byte(index, span.len().saturating_sub(1)).is_some()
                        && self.candidates & (1u64 << index) != 0;
                    index += 1;
                }
                if self.extension == 1 && self.domain || standard {
                    Ok(Fed::Last(span))
                } else {
                    Err(Error::Name)
                }
            }));
        }
    }
}
impl SM<u8> for ReadSignalName {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<Span>, Error>> for ReadSignalName {
    fn next(&mut self) -> Option<Result<Fed<Span>, Error>> {
        self.out.take()
    }
}
impl Parse for ReadSignalName {
    type Out = Span;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        self.name.end()
    }
    fn reset(&mut self) {
        *self = SignalName::parser();
    }
    fn show<V: View>(&self, found: &Span, place: Place<'_>, view: &mut V) {
        self.name.show(found, place, view);
    }
}

impl<'a> Layout<'a> for SignalName {
    type Value = Span;
    type Error = Error;
    type Parser = ReadSignalName;
    type Emitter = <ServiceName as Layout<'a>>::Emitter;
    const EMPTY: Span = Span::EMPTY;
    fn parser() -> ReadSignalName {
        ReadSignalName {
            name: ServiceName::parser(),
            used: 0,
            candidates: u64::MAX,
            extension: 0,
            domain: false,
            done: false,
            out: None,
        }
    }
    fn emitter(value: &Span, bytes: &'a [u8]) -> Result<Self::Emitter, Error> {
        if !signal_name(value.of(bytes).ok_or(Flaw::Span)?) {
            return Err(Error::Name);
        }
        ServiceName::emitter(value, bytes)
    }
    fn size(value: &Span) -> usize {
        ServiceName::size(value)
    }
    fn shifted(value: Span, by: usize) -> Result<Span, Flaw> {
        ServiceName::shifted(value, by)
    }
    fn show<V: View>(value: &Span, name: Name, at: usize, bytes: &[u8], view: &mut V) {
        ServiceName::show(value, name, at, bytes, view);
    }
}

layout! {
    /// One encoded terminal mode with an argument.
    pub struct TerminalMode else Error {
        /// Mode opcode from 1 through 159.
        opcode: u8 where (1..=159, else Error::Name),
        /// Argument interpreted according to the opcode.
        value: u32 be,
    }
}

/// Terminal settings stop at zero or an unknown encoding, as section 8
/// requires. Bytes after that opcode remain available to packet views.
pub struct Modes;

/// Incrementally reads a length-prefixed terminal mode list.
pub struct ReadModes {
    octets: <Octets as Layout<'static>>::Parser,
    used: usize,
    argument: u8,
    stopped: bool,
    done: bool,
    out: Option<Result<Fed<Span>, Error>>,
}

impl ReadModes {
    const fn check(&mut self, byte: u8) {
        if self.stopped {
            return;
        }
        if self.argument != 0 {
            self.argument = self.argument.saturating_sub(1);
        } else if byte == 0 || byte >= 160 {
            self.stopped = true;
        } else {
            self.argument = 4;
        }
    }
}

impl Bytewise for ReadModes {
    fn full(&self) -> bool {
        self.done || self.out.is_some()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }
        if self.used >= 4 {
            self.check(byte);
        }
        self.used = self.used.saturating_add(1);
        self.octets.byte(byte);
        if let Some(found) = self.octets.next() {
            self.done = true;
            self.out = Some(found.and_then(|found| {
                if self.stopped {
                    Ok(found)
                } else {
                    Err(Flaw::Cut.into())
                }
            }));
        }
    }
}
impl SM<u8> for ReadModes {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<Span>, Error>> for ReadModes {
    fn next(&mut self) -> Option<Result<Fed<Span>, Error>> {
        self.out.take()
    }
}
impl Parse for ReadModes {
    type Out = Span;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        self.octets.end()
    }
    fn reset(&mut self) {
        *self = Modes::parser();
    }
    fn show<V: View>(&self, found: &Span, place: Place<'_>, view: &mut V) {
        Modes::show_fields(
            found,
            Name::Is("modes"),
            place.fed,
            rest(place.input, place.fed),
            view,
        );
    }
}

impl<'a> Layout<'a> for Modes {
    type Value = Span;
    type Error = Error;
    type Parser = ReadModes;
    type Emitter = <Octets as Layout<'a>>::Emitter;
    const EMPTY: Span = Span::EMPTY;

    fn parser() -> ReadModes {
        ReadModes {
            octets: Octets::parser(),
            used: 0,
            argument: 0,
            stopped: false,
            done: false,
            out: None,
        }
    }

    fn emitter(value: &Span, bytes: &'a [u8]) -> Result<Self::Emitter, Error> {
        let data = value.of(bytes).ok_or(Flaw::Span)?;
        let mut state = Self::parser();
        for &byte in data {
            state.check(byte);
        }
        if !state.stopped {
            return Err(Flaw::Cut.into());
        }
        Octets::emitter(value, bytes)
    }

    fn size(value: &Span) -> usize {
        Self::wire_size(value)
    }
    fn shifted(value: Span, by: usize) -> Result<Span, Flaw> {
        Octets::shifted(value, by)
    }
    fn show<V: View>(value: &Span, name: Name, at: usize, bytes: &[u8], view: &mut V) {
        Self::show_fields(value, name, at, bytes, view);
    }
}
impl Modes {
    fn wire_size(value: &Span) -> usize {
        Octets::size(value)
    }
    fn show_fields<V: View>(value: &Span, name: Name, at: usize, bytes: &[u8], view: &mut V) {
        view.open(name, span_at(at, Self::wire_size(value)));
        view.field(
            Name::Is("length"),
            span_at(at, 4),
            Value::Number(value.len() as u128),
        );
        let mut offset = 0usize;
        let Some(data) = value.of(bytes) else {
            view.field(
                Name::Is("modes"),
                span_at(at.saturating_add(4), value.len()),
                Value::Missing,
            );
            view.close();
            return;
        };
        while let Some(&opcode) = data.get(offset) {
            let here = at.saturating_add(4).saturating_add(offset);
            if opcode == 0 || opcode >= 160 {
                view.field(
                    Name::Is("stop"),
                    span_at(here, 1),
                    Value::Number(u128::from(opcode)),
                );
                offset = offset.saturating_add(1);
                let tail = rest(data, offset);
                view.field(
                    Name::Is("unread"),
                    span_at(here.saturating_add(1), tail.len()),
                    Value::Bytes(tail),
                );
                break;
            }
            let mut reader = TerminalMode::parser();
            let mut piece = Piece::new(rest(data, offset));
            reader.step(Time(0), &mut piece);
            let Some(Ok(Fed::Last(mode))) = reader.next() else {
                let tail = rest(data, offset);
                view.field(
                    Name::Is("incomplete"),
                    span_at(here, tail.len()),
                    Value::Bytes(tail),
                );
                break;
            };
            TerminalMode::show(&mode, Name::Is("mode"), here, bytes, view);
            offset = offset.saturating_add(piece.start());
        }
        view.close();
    }
}

layout! {
    /// Request to allocate a pseudo-terminal.
    pub struct Pty else Error {
        /// Value of the terminal type environment variable.
        terminal: Octets,
        /// Initial terminal dimensions.
        dimensions: Dimensions,
        /// Length-prefixed terminal modes.
        modes: Modes,
    }
}

// SSH places common fields between a string discriminator and its body.
// A bit per known name is kept while cut; bodies use their declared layouts.
macro_rules! named {
    (
        $(#[$message_doc:meta])* $message:ident,
        $(#[$choice_doc:meta])* $choice:ident, $prefix:ident;
        $( $(#[$variant_doc:meta])* $variant:ident($body:ty) = $name:literal ),+ $(,)?
    ) => {
        $(#[$choice_doc])*
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum $choice {
            $( $(#[$variant_doc])* $variant(<$body as Layout<'static>>::Value), )+
            /// Name and opaque payload of an unrecognized request.
            Other {
                /// Span of the request's name.
                name: Span,
                /// Span of the remaining request body.
                data: Span,
            },
        }

        $(#[$message_doc])*
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub struct $message {
            /// Fields present for all request names.
            pub head: $prefix,
            /// Request selected by the name and its body.
            pub request: $choice,
        }

        #[allow(non_local_definitions)]
        impl $message { #[allow(dead_code)] const CODEC: () = {
            enum ReadBody {
                $( $variant(<$body as Layout<'static>>::Parser), )+
                Other(<ToEnd as Layout<'static>>::Parser),
            }
            impl ReadBody {
                fn settle(&mut self, ending: bool, base: usize, name_used: usize) -> Result<Option<$choice>, Error> {
                    match self {
                        $( ReadBody::$variant(reader) => {
                            reader.step(Time(0), &mut Piece::new([]));
                            if ending {
                                reader.end().map_err(|error| Error::from(Into::<<$body as Layout<'static>>::Error>::into(error)))?;
                            }
                        }, )+
                        ReadBody::Other(reader) => {
                            if ending { reader.end()?; }
                        }
                    }
                    self.next_value(base, name_used)
                }
                fn next_value(&mut self, base: usize, name_used: usize) -> Result<Option<$choice>, Error> {
                    Ok(match self {
                        $( ReadBody::$variant(reader) => {
                            match reader.next() {
                                Some(Ok(Fed::Last(value))) =>
                                    Some($choice::$variant(<$body as Layout<'static>>::shifted(value, base)?)),
                                Some(Err(error)) =>
                                    return Err(Error::from(Into::<<$body as Layout<'static>>::Error>::into(error))),
                                _ => None,
                            }
                        }, )+
                        ReadBody::Other(reader) => {
                            match reader.next() {
                                Some(Ok(Fed::Last(data))) => Some($choice::Other {
                                    name: Span { start: 4, end: name_used },
                                    data: data.shifted(base).ok_or(Flaw::Long)?,
                                }),
                                Some(Err(error)) => return Err(error.into()),
                                _ => None,
                            }
                        }
                    })
                }
            }
            pub struct Reader {
                name: <ServiceName as Layout<'static>>::Parser,
                candidates: u64,
                name_used: usize,
                named: bool,
                head: <$prefix as Layout<'static>>::Parser,
                value: Option<$prefix>,
                body: Option<ReadBody>,
                base: usize,
                used: usize,
                done: bool,
                out: Option<Result<Fed<$message>, Error>>,
            }
            impl Reader {
                const fn matches_name(&self, bit: u64, length: usize) -> bool {
                    self.candidates & bit != 0 && length == self.name_used.saturating_sub(4)
                }
                fn choose(&self) -> ReadBody {
                    let mut bit = 1u64;
                    $(
                        if self.matches_name(bit, ($name as &[u8]).len()) {
                            return ReadBody::$variant(<$body as Layout<'static>>::parser());
                        }
                        bit = bit.saturating_mul(2);
                    )+
                    let _ = bit;
                    ReadBody::Other(ToEnd::parser())
                }
                fn settle_name(&mut self, ending: bool) -> Result<bool, Error> {
                    if !self.named {
                        if ending { self.name.end()?; }
                        match self.name.next() {
                            Some(Ok(Fed::Last(_))) => {
                                self.named = true;
                                self.name_used = self.used;
                            }
                            Some(Err(error)) => return Err(error),
                            _ => return if ending { Err(Flaw::Cut.into()) } else { Ok(false) },
                        }
                    }
                    Ok(true)
                }
                fn settle_head(&mut self, ending: bool) -> Result<bool, Error> {
                    if self.value.is_none() {
                        self.head.step(Time(0), &mut Piece::new([]));
                        if ending { self.head.end().map_err(|error| Error::from(error))?; }
                        match self.head.next() {
                            Some(Ok(Fed::Last(value))) => {
                                self.value = Some(<$prefix as Layout<'static>>::shifted(value, self.name_used)?);
                                self.base = self.used;
                                self.body = Some(self.choose());
                            }
                            Some(Err(error)) => return Err(Error::from(error)),
                            _ => return if ending { Err(Flaw::Cut.into()) } else { Ok(false) },
                        }
                    }
                    Ok(true)
                }
                fn settle(&mut self, ending: bool) -> Result<(), Error> {
                    if self.done || !self.settle_name(ending)? || !self.settle_head(ending)? {
                        return Ok(());
                    }
                    let Some(body) = self.body.as_mut() else { return Err(Flaw::Cut.into()); };
                    let request = body.settle(ending, self.base, self.name_used)?;
                    if let Some(request) = request {
                        self.done = true;
                        self.out = Some(Ok(Fed::Last($message {
                            head: self.value.take().ok_or(Flaw::Cut)?, request,
                        })));
                    } else if ending { return Err(Flaw::Cut.into()); }
                    Ok(())
                }
                fn advance_byte(&mut self, byte: u8) -> Result<(), Error> {
                    if !self.named {
                        if let Some(offset) = self.used.checked_sub(4) {
                            let mut bit = 1u64;
                            $(
                                if ($name as &[u8]).get(offset).copied() != Some(byte) {
                                    self.candidates &= !bit;
                                }
                                bit = bit.saturating_mul(2);
                            )+
                            let _ = bit;
                        }
                        self.name.byte(byte);
                    } else if self.value.is_none() {
                        self.head.byte(byte);
                    } else {
                        let Some(body) = self.body.as_mut() else { return Err(Flaw::Cut.into()); };
                        match body {
                            $( ReadBody::$variant(reader) => { reader.byte(byte); }, )+
                            ReadBody::Other(reader) => { reader.byte(byte); }
                        }
                    }
                    self.used = self.used.checked_add(1).ok_or(Error::Length)?;
                    if self.used >= MAX_PAYLOAD { return Err(Error::Length); }
                    self.settle(false)
                }
            }
            impl Bytewise for Reader {
    fn full(&self) -> bool { self.done || self.out.is_some() }

    fn byte(&mut self, byte: u8) {
        if self.full() { return; }
if let Err(error) = self.advance_byte(byte) {
                            self.done = true;
                            self.out = Some(Err(error));
                        }

    }
}
impl SM<u8> for Reader {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
            impl Source<Result<Fed<$message>, Error>> for Reader {
                fn next(&mut self) -> Option<Result<Fed<$message>, Error>> { self.out.take() }
            }
            impl Parse for Reader {
                type Out = $message;
                type Error = Error;
                fn end(&mut self) -> Result<(), Error> {
                    if self.used == 0 || self.done { Ok(()) } else { self.settle(true) }
                }
                fn reset(&mut self) { *self = $message::parser(); }
                fn show<V: View>(&self, found: &$message, place: Place<'_>, view: &mut V) {
                    $message::show_fields(found, Name::Is(stringify!($message)), place.fed, fictionet_codec::parse::rest(place.input, place.fed), view);
                }
            }

            pub enum Writer<'a> {
                $( $variant(Seq<Seq<PutUint<4, Be>, PutArray<{ $name.len() }>>,
                    Seq<<$prefix as Layout<'a>>::Emitter, <$body as Layout<'a>>::Emitter>>), )+
                Other(Seq<<ServiceName as Layout<'a>>::Emitter,
                    Seq<<$prefix as Layout<'a>>::Emitter, PutBytes<'a>>>),
            }
            impl Emit for Writer<'_> {
                fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
                    match self {
                        $( Self::$variant(writer) => writer.emit(out), )+
                        Self::Other(writer) => writer.emit(out),
                    }
                }
            }
            impl<'a> Layout<'a> for $message {
                type Value = Self;
                type Error = Error;
                type Parser = Reader;
                type Emitter = Writer<'a>;
                const EMPTY: Self = Self { head: <$prefix as Layout<'static>>::EMPTY,
                    request: $choice::Other { name: Span::EMPTY, data: Span::EMPTY } };
                fn parser() -> Reader {
                    Reader { name: ServiceName::parser(), candidates: u64::MAX,
                        name_used: 0, named: false, head: <$prefix as Layout<'static>>::parser(),
                        value: None, body: None, base: 0, used: 0, done: false, out: None }
                }
                fn emitter(value: &Self, bytes: &'a [u8]) -> Result<Writer<'a>, Error> {
                    if Self::size(value) >= MAX_PAYLOAD { return Err(Error::Length); }
                    match &value.request {
                        $( $choice::$variant(body) => {
                            let name = Seq::new(PutUint::new($name.len() as u64), PutArray::new(*$name));
                            let body = <$body as Layout<'a>>::emitter(body, bytes).map_err(|error| Error::from(error))?;
                            let head = <$prefix as Layout<'a>>::emitter(&value.head, bytes).map_err(|error| Error::from(error))?;
                            Ok(Writer::$variant(Seq::new(name, Seq::new(head, body))))
                        }, )+
                        $choice::Other { name, data } => {
                            let tag = name.of(bytes).ok_or(Flaw::Span)?;
                            let known = false $( || <[u8]>::eq(tag, $name) )+;
                            if known { return Err(Flaw::Tag.into()); }
                            let name = ServiceName::emitter(name, bytes)?;
                            let body = PutBytes::new(data.of(bytes).ok_or(Flaw::Span)?);
                            let head = <$prefix as Layout<'a>>::emitter(&value.head, bytes).map_err(|error| Error::from(error))?;
                            Ok(Writer::Other(Seq::new(name, Seq::new(head, body))))
                        }
                    }
                }
                fn size(value: &Self) -> usize { Self::wire_size(value) }
                fn shifted(mut value: Self, by: usize) -> Result<Self, Flaw> {
                    value.head = <$prefix as Layout<'static>>::shifted(value.head, by)?;
                    value.request = match value.request {
                        $( $choice::$variant(body) => $choice::$variant(<$body as Layout<'static>>::shifted(body, by)?), )+
                        $choice::Other { name, data } => $choice::Other {
                            name: name.shifted(by).ok_or(Flaw::Long)?, data: data.shifted(by).ok_or(Flaw::Long)?,
                        },
                    };
                    Ok(value)
                }
                fn show<V: View>(value: &Self, name: Name, at: usize, bytes: &[u8], view: &mut V) { Self::show_fields(value, name, at, bytes, view); }
            }
impl $message {
fn wire_size(value: &Self) -> usize {
                    let (name, body) = match &value.request {
                        $( $choice::$variant(body) => (($name as &[u8]).len(), <$body as Layout<'static>>::size(body)), )+
                        $choice::Other { name, data } => (name.len(), data.len()),
                    };
                    name.saturating_add(4).saturating_add(<$prefix as Layout<'static>>::size(&value.head)).saturating_add(body)
                }
fn show_fields<V: View>(value: &Self, name: Name, at: usize, bytes: &[u8], view: &mut V) {
                    view.open(name, span_at(at, Self::wire_size(value)));
                    let tag: &[u8] = match &value.request {
                        $( $choice::$variant(_) => $name, )+
                        $choice::Other { name, .. } => match name.of(bytes) { Some(tag) => tag, None => &[] },
                    };
                    view.field(Name::Is("name length"), span_at(at, 4), Value::Number(tag.len() as u128));
                    view.field(Name::Is("name"), span_at(at.saturating_add(4), tag.len()), Value::Bytes(tag));
                    let head_at = at.saturating_add(4).saturating_add(tag.len());
                    <$prefix as Layout<'static>>::show(&value.head, Name::Is("head"), head_at, bytes, view);
                    let body_at = head_at.saturating_add(<$prefix as Layout<'static>>::size(&value.head));
                    match &value.request {
                        $( $choice::$variant(body) => <$body as Layout<'static>>::show(body, Name::Is(stringify!($variant)), body_at, bytes, view), )+
                        $choice::Other { data, .. } => ToEnd::show(data, Name::Is("data"), body_at, bytes, view),
                    }
                    view.close();
                }
}

        }; }
    };
}

named! {
    /// Global request with its common fields.
    Global,
    /// Operation named by a global request.
    GlobalRequest, GlobalHead;
    /// Starts listening for forwarded TCP connections.
    TcpIpForward(Forward) = b"tcpip-forward",
    /// Stops listening for forwarded TCP connections.
    CancelTcpIpForward(Forward) = b"cancel-tcpip-forward",
}
named! {
    /// Request to open a channel with its common fields.
    ChannelOpen,
    /// The transport or session carried by a new channel.
    OpenKind, OpenHead;
    /// Interactive session or command channel.
    Session([u8; 0]) = b"session",
    /// Opens a direct connection to a TCP destination.
    DirectTcpIp(TcpIp) = b"direct-tcpip",
    /// Carries a connection accepted on a forwarded TCP port.
    ForwardedTcpIp(TcpIp) = b"forwarded-tcpip",
    /// Carries forwarded X11 traffic.
    X11(X11) = b"x11",
}
named! {
    /// Channel request with its common reply flag.
    Request,
    /// Operation named by a session request.
    SessionRequest, RequestHead;
    /// Allocates a pseudo-terminal.
    Pty(Pty) = b"pty-req",
    /// Starts an interactive shell.
    Shell([u8; 0]) = b"shell",
    /// Runs a command.
    Exec(Exec) = b"exec",
    /// Sets an environment variable.
    Env(Env) = b"env",
    /// Starts a named subsystem.
    Subsystem(Subsystem) = b"subsystem",
    /// Requests X11 forwarding.
    X11(X11Request) = b"x11-req",
    /// Reports a terminal resize.
    WindowChange(Dimensions) = b"window-change",
    /// Delivers a signal to a process.
    Signal(Signal) = b"signal",
    /// Reports terminal flow-control capability.
    XonXoff(XonXoff) = b"xon-xoff",
    /// Reports a process exit status.
    ExitStatus(ExitStatus) = b"exit-status",
    /// Reports termination by a signal.
    ExitSignal(ExitSignal) = b"exit-signal",
}

layout! {
    /// Named request directed to an existing channel.
    pub struct ChannelRequest else Error {
        /// Channel number allocated by the receiver.
        recipient: u32 be,
        /// Request name, common fields, and operation-specific body.
        request: Request
        where { Request::size(&request).saturating_add(5) <= MAX_PAYLOAD, else Error::Length }
        where {
            request.head.want_reply.value == 0 || !matches!(request.request,
                SessionRequest::WindowChange(_) | SessionRequest::Signal(_)
                | SessionRequest::XonXoff(_)
                | SessionRequest::ExitStatus(_) | SessionRequest::ExitSignal(_)),
            else Error::Reserved
        },
    }
}
layout! {
    /// Accepts a request to open a channel.
    pub struct ChannelOpenConfirmation else Error {
        /// Channel number allocated by the requester.
        recipient: u32 be,
        /// Channel number allocated by the receiver.
        sender: u32 be,
        /// Initial receive window in bytes.
        window: u32 be,
        /// Maximum data packet size in bytes.
        max_packet: u32 be,
        /// Additional channel-type data.
        data: bytes where { data.len().saturating_add(17) <= MAX_PAYLOAD, else Error::Length },
    }
}
layout! {
    /// Refuses a request to open a channel.
    pub struct ChannelOpenFailure else Error {
        /// Channel number allocated by the requester.
        recipient: u32 be,
        /// Reason code for refusing the channel.
        reason: u32 be,
        /// Human-readable diagnostic text.
        description: Utf8,
        /// Language tag for the description.
        language: Language where {
        description.len().saturating_add(language.len()).saturating_add(17) <= MAX_PAYLOAD,
        else Error::Length
    },
    }
}
layout! {
    /// Grants more sending credit on a channel.
    pub struct WindowAdjust {
        /// Channel number allocated by the receiver.
        recipient: u32 be,
        /// Number of bytes to add to the send window.
        bytes: u32 be,
    }
}
layout! {
    /// Payload carried on a channel.
    pub struct Data else Error {
        /// Channel number allocated by the receiver.
        recipient: u32 be,
        /// Length-prefixed payload bytes.
        data: Octets where { data.len().saturating_add(9) <= MAX_PAYLOAD, else Error::Length },
    }
}
layout! {
    /// Typed supplemental payload carried on a channel.
    pub struct ExtendedData else Error {
        /// Channel number allocated by the receiver.
        recipient: u32 be,
        /// Type of extended data, such as standard error.
        kind: u32 be,
        /// Length-prefixed supplemental bytes.
        data: Octets where { data.len().saturating_add(13) <= MAX_PAYLOAD, else Error::Length },
    }
}
layout! {
    /// Body shared by messages naming an existing channel.
    pub struct Channel {
        /// Channel number allocated by the receiver.
        recipient: u32 be,
    }
}
layout! {
    /// Successful response to a global request.
    pub struct Success else Error {
        /// Opaque data whose format depends on the request.
        data: bytes where { data.len() < MAX_PAYLOAD, else Error::Length },
    }
}
layout! {
    /// Successful response allocating a forwarding port.
    pub struct ForwardingSuccess {
        /// Port on which forwarding is listening.
        port: u32 be,
    }
}
layout! {
    /// Message bodies for the SSH connection protocol.
    pub enum Message: u8 else Error {
        /// Asks the peer for an operation outside any channel.
        GlobalRequest(Global) = 80,
        /// Reports success of a global request.
        RequestSuccess(Success) = 81,
        /// Reports failure of a global request.
        RequestFailure([u8; 0]) = 82,
        /// Requests a new channel.
        ChannelOpen(ChannelOpen) = 90,
        /// Confirms that a channel was opened.
        ChannelOpenConfirmation(ChannelOpenConfirmation) = 91,
        /// Declines to open a channel.
        ChannelOpenFailure(ChannelOpenFailure) = 92,
        /// Increases the peer's send window.
        WindowAdjust(WindowAdjust) = 93,
        /// Carries ordinary channel data.
        Data(Data) = 94,
        /// Carries typed supplemental channel data.
        ExtendedData(ExtendedData) = 95,
        /// Ends transmission from the sender on a channel.
        Eof(Channel) = 96,
        /// Closes a channel.
        Close(Channel) = 97,
        /// Asks for a channel-specific operation.
        ChannelRequest(ChannelRequest) = 98,
        /// Reports success of a channel request.
        ChannelSuccess(Channel) = 99,
        /// Reports failure of a channel request.
        ChannelFailure(Channel) = 100,
    }
}

#[cfg(test)]
mod tests {
    const SIGNALS: [&[u8]; 13] = [
        b"ABRT", b"ALRM", b"FPE", b"HUP", b"ILL", b"INT", b"KILL", b"PIPE", b"QUIT", b"SEGV",
        b"TERM", b"USR1", b"USR2",
    ];

    use super::*;
    use crate::drive;
    use crate::ssh::tests::{property, read, string};
    use ssh_packet::binrw::{BinRead, BinWrite};
    use ssh_packet::connect;
    use std::io::Cursor;
    use std::vec::Vec;
    #[test]
    fn messages_agree_with_an_independent_implementation() -> Result<(), Error> {
        macro_rules! agreement {
            ($ty:ty, $wire:expr, $message:expr) => {{
                let mut input = Cursor::new(&$wire);
                let other = <$ty>::read_be(&mut input).map_err(|_| Flaw::Tag)?;
                assert_eq!(
                    usize::try_from(input.position()).expect("test offset fits usize"),
                    $wire.len()
                );
                let mut output = Cursor::new(Vec::new());
                other.write_be(&mut output).map_err(|_| Flaw::Tag)?;
                assert_eq!(read(Message::parser(), &output.into_inner())?, $message);
            }};
        }
        for (message, source) in messages() {
            let wire = drive::emit_in(Message::emitter(&message, &source)?, 7);
            match message {
                Message::GlobalRequest(_) => agreement!(connect::GlobalRequest<'_>, wire, message),
                Message::RequestSuccess(value) if value.data.is_empty() => {
                    agreement!(connect::RequestSuccess, wire, message);
                }
                Message::RequestSuccess(_) => agreement!(connect::ForwardingSuccess, wire, message),
                Message::RequestFailure(_) => agreement!(connect::RequestFailure, wire, message),
                Message::ChannelOpen(_) => agreement!(connect::ChannelOpen<'_>, wire, message),
                Message::ChannelOpenConfirmation(_) => {
                    agreement!(connect::ChannelOpenConfirmation, wire, message);
                }
                Message::ChannelOpenFailure(_) => {
                    agreement!(connect::ChannelOpenFailure<'_>, wire, message);
                }
                Message::WindowAdjust(_) => agreement!(connect::ChannelWindowAdjust, wire, message),
                Message::Data(_) => agreement!(connect::ChannelData<'_>, wire, message),
                Message::ExtendedData(_) => {
                    agreement!(connect::ChannelExtendedData<'_>, wire, message);
                }
                Message::Eof(_) => agreement!(connect::ChannelEof, wire, message),
                Message::Close(_) => agreement!(connect::ChannelClose, wire, message),
                Message::ChannelRequest(_) => {
                    agreement!(connect::ChannelRequest<'_>, wire, message);
                }
                Message::ChannelSuccess(_) => agreement!(connect::ChannelSuccess, wire, message),
                Message::ChannelFailure(_) => agreement!(connect::ChannelFailure, wire, message),
            }
        }
        Ok(())
    }

    fn field(source: &mut Vec<u8>, data: &[u8]) -> Span {
        source.extend_from_slice(&[0; 4]);
        let start = source.len();
        source.extend_from_slice(data);
        Span {
            start,
            end: source.len(),
        }
    }

    fn messages() -> Vec<(Message, Vec<u8>)> {
        let mut messages = Vec::new();
        for (id, text, flag) in [
            (0, &b""[..], 0),
            (17, &b"hello\0\xff"[..], 1),
            (u32::MAX, &b"longer"[..], 0),
        ] {
            global_messages(&mut messages, id, text, flag);
            open_messages(&mut messages, id);
            data_messages(&mut messages, id, text);
            session_messages(&mut messages, id, text, flag);
        }
        messages
    }

    fn global_messages(messages: &mut Vec<(Message, Vec<u8>)>, id: u32, text: &[u8], flag: u8) {
        for name in ["tcpip-forward", "cancel-tcpip-forward"] {
            let mut source = vec![0; 6 + name.len()];
            let address = field(&mut source, text);
            let body = Forward { address, port: id };
            let request = if name == "tcpip-forward" {
                GlobalRequest::TcpIpForward(body)
            } else {
                GlobalRequest::CancelTcpIpForward(body)
            };
            messages.push((
                Message::GlobalRequest(Global {
                    head: GlobalHead {
                        want_reply: Boolean { value: flag },
                    },
                    request,
                }),
                source,
            ));
        }
        messages.push((
            Message::RequestSuccess(Success {
                data: Span { start: 1, end: 1 },
            }),
            vec![0],
        ));
        let mut source = vec![0];
        source.extend_from_slice(&id.to_be_bytes());
        messages.push((
            Message::RequestSuccess(Success {
                data: Span { start: 1, end: 5 },
            }),
            source,
        ));
        messages.push((Message::RequestFailure([]), vec![]));
    }

    fn open_messages(messages: &mut Vec<(Message, Vec<u8>)>, id: u32) {
        for name in ["session", "direct-tcpip", "forwarded-tcpip", "x11"] {
            let mut source = vec![0; 17 + name.len()];
            let kind = if name == "session" {
                OpenKind::Session([])
            } else if name == "x11" {
                OpenKind::X11(X11 {
                    originator: field(&mut source, b"192.0.2.9"),
                    originator_port: id,
                })
            } else {
                let host = field(&mut source, b"localhost");
                source.extend_from_slice(&[0; 4]);
                let originator = field(&mut source, b"127.0.0.1");
                let tcp = TcpIp {
                    host,
                    port: id,
                    originator,
                    originator_port: id,
                };
                if name == "direct-tcpip" {
                    OpenKind::DirectTcpIp(tcp)
                } else {
                    OpenKind::ForwardedTcpIp(tcp)
                }
            };
            messages.push((
                Message::ChannelOpen(ChannelOpen {
                    head: OpenHead {
                        sender: id,
                        window: id,
                        max_packet: id,
                    },
                    request: kind,
                }),
                source,
            ));
        }
        messages.push((
            Message::ChannelOpenConfirmation(ChannelOpenConfirmation {
                recipient: id,
                sender: id,
                window: id,
                max_packet: id,
                data: Span { start: 17, end: 17 },
            }),
            vec![0; 17],
        ));
        let mut source = vec![0; 9];
        let description = field(&mut source, "π description".as_bytes());
        let language = field(&mut source, b"en-US");
        messages.push((
            Message::ChannelOpenFailure(ChannelOpenFailure {
                recipient: id,
                reason: id,
                description,
                language,
            }),
            source,
        ));
    }

    fn data_messages(messages: &mut Vec<(Message, Vec<u8>)>, id: u32, text: &[u8]) {
        messages.push((
            Message::WindowAdjust(WindowAdjust {
                recipient: id,
                bytes: id,
            }),
            vec![],
        ));
        let mut source = vec![0; 5];
        let data = field(&mut source, text);
        messages.push((
            Message::Data(Data {
                recipient: id,
                data,
            }),
            source,
        ));
        let mut source = vec![0; 9];
        let data = field(&mut source, text);
        messages.push((
            Message::ExtendedData(ExtendedData {
                recipient: id,
                kind: STDERR,
                data,
            }),
            source,
        ));
        messages.extend([
            (Message::Eof(Channel { recipient: id }), vec![]),
            (Message::Close(Channel { recipient: id }), vec![]),
            (Message::ChannelSuccess(Channel { recipient: id }), vec![]),
            (Message::ChannelFailure(Channel { recipient: id }), vec![]),
        ]);
    }

    fn session_request(
        name: &str,
        id: u32,
        text: &[u8],
        flag: u8,
        source: &mut Vec<u8>,
    ) -> SessionRequest {
        let dimensions = Dimensions {
            columns: id,
            rows: id,
            pixel_width: id,
            pixel_height: id,
        };
        match name {
            "pty-req" => {
                let terminal = field(source, b"vt100");
                source.extend_from_slice(&[0; 16]);
                let mut settings = vec![53];
                settings.extend_from_slice(&id.to_be_bytes());
                settings.push(0);
                let modes = field(source, &settings);
                SessionRequest::Pty(Pty {
                    terminal,
                    dimensions,
                    modes,
                })
            }
            "x11-req" => {
                source.push(flag);
                let protocol = field(source, b"MIT-MAGIC-COOKIE-1");
                let cookie = field(source, b"0123456789abcdef");
                source.extend_from_slice(&id.to_be_bytes());
                SessionRequest::X11(X11Request {
                    single: Boolean { value: flag },
                    protocol,
                    cookie,
                    screen: id,
                })
            }
            "shell" => SessionRequest::Shell([]),
            "exec" => SessionRequest::Exec(Exec {
                command: field(source, text),
            }),
            "env" => SessionRequest::Env(Env {
                name: field(source, b"LANG"),
                value: field(source, text),
            }),
            "subsystem" => SessionRequest::Subsystem(Subsystem {
                name: field(source, b"sftp"),
            }),
            "window-change" => SessionRequest::WindowChange(dimensions),
            "signal" => SessionRequest::Signal(Signal {
                name: field(source, b"TERM"),
            }),
            "xon-xoff" => {
                source.push(flag);
                SessionRequest::XonXoff(XonXoff {
                    client: Boolean { value: flag },
                })
            }
            "exit-status" => SessionRequest::ExitStatus(ExitStatus { status: id }),
            _ => {
                let signal = field(source, b"ABRT");
                source.push(0);
                let message = field(source, "π exited".as_bytes());
                let language = field(source, b"en");
                SessionRequest::ExitSignal(ExitSignal {
                    signal,
                    core_dumped: Boolean { value: flag },
                    message,
                    language,
                })
            }
        }
    }

    fn session_messages(messages: &mut Vec<(Message, Vec<u8>)>, id: u32, text: &[u8], flag: u8) {
        for name in [
            "pty-req",
            "x11-req",
            "shell",
            "exec",
            "env",
            "subsystem",
            "window-change",
            "signal",
            "xon-xoff",
            "exit-status",
            "exit-signal",
        ] {
            let mut source = vec![0; 10 + name.len()];
            let request = session_request(name, id, text, flag, &mut source);
            let value = Message::ChannelRequest(ChannelRequest {
                recipient: id,
                request: Request {
                    head: RequestHead {
                        want_reply: Boolean { value: 0 },
                    },
                    request,
                },
            });
            messages.push((value, source));
        }
    }

    #[test]
    fn connection_messages_preserve_values_positions_and_views() -> Result<(), Error> {
        for (message, source) in messages() {
            property::<Message>(&message, &source)?;
        }
        Ok(())
    }

    #[test]
    fn unknown_names_are_spans_and_known_prefixes_are_not_misclassified() -> Result<(), Error> {
        for name in [
            &b"shell-extension"[..],
            b"shell@host",
            b"tcpip-forward-extension",
            b"exec-long",
            b"session-long",
            b"unknown",
            b"hostkeys-00@openssh.com",
        ] {
            let mut wire = string(name);
            wire.push(1);
            let body_at = wire.len();
            wire.extend_from_slice(b"opaque\0\xff");
            for cut in 0..=wire.len() {
                let chunks: [&[u8]; 2] = wire.split_at(cut).into();
                let values = drive::run(Request::parser(), &chunks)?;
                assert_eq!(values.len(), 1, "one named request per boundary");
                if let Some(Fed::Last(Request {
                    request: SessionRequest::Other { name: span, data },
                    ..
                })) = values.first()
                {
                    assert_eq!(
                        span.of(&wire),
                        Some(name),
                        "unknown names refer to their source"
                    );
                    assert_eq!(
                        data.start, body_at,
                        "the common header is excluded from the body"
                    );
                    assert_eq!(
                        data.end,
                        wire.len(),
                        "the unknown body runs to the boundary"
                    );
                } else {
                    panic!("an extended name remains unknown");
                }
            }
        }
        Ok(())
    }

    #[test]
    fn signal_names_are_standard_or_have_an_extension_domain() {
        for name in SIGNALS
            .iter()
            .copied()
            .chain([&b"TERM@host"[..], b"custom@domain"])
        {
            assert!(read(SignalName::parser(), &string(name)).is_ok());
        }
        for name in [
            &b"TERM-extra"[..],
            b"TERMx",
            b"term",
            b"SIGTERM",
            b"@host",
            b"TERM@",
            b"TERM@a@b",
            b"",
        ] {
            assert!(read(SignalName::parser(), &string(name)).is_err());
        }
    }

    #[test]
    fn signal_validation_requires_one_complete_domain_on_both_paths() {
        for local in [b"custom".as_slice(), b"TERM"] {
            for domain in [b"host".as_slice(), b"a.example"] {
                let mut name = local.to_vec();
                name.push(b'@');
                name.extend_from_slice(domain);
                assert!(signal_name(&name));
                assert!(read(SignalName::parser(), &string(&name)).is_ok());
                let span = Span {
                    start: 0,
                    end: name.len(),
                };
                assert!(SignalName::emitter(&span, &name).is_ok());
                for extra in [b"@".as_slice(), b"@other"] {
                    let mut invalid = name.clone();
                    invalid.extend_from_slice(extra);
                    assert!(!signal_name(&invalid));
                    assert!(read(SignalName::parser(), &string(&invalid)).is_err());
                    let span = Span {
                        start: 0,
                        end: invalid.len(),
                    };
                    assert!(SignalName::emitter(&span, &invalid).is_err());
                }
            }
            let mut missing = local.to_vec();
            missing.push(b'@');
            assert!(!signal_name(&missing));
        }
    }

    #[test]
    fn terminal_modes_require_complete_arguments_and_a_stop() -> Result<(), Error> {
        for opcode in [0u8, 160, 255] {
            let mut data = vec![53];
            data.extend_from_slice(&u32::MAX.to_be_bytes());
            data.extend_from_slice(&[opcode, 99, 1]);
            let wire = string(&data);
            drive::same_however_cut(Modes::parser, &wire)?;
        }
        for data in [&b""[..], &[53], &[53, 1, 2, 3], &[53, 1, 2, 3, 4]] {
            assert!(read(Modes::parser(), &string(data)).is_err());
        }
        Ok(())
    }

    #[test]
    fn notification_requests_refuse_reply_flags() -> Result<(), Error> {
        for (message, source) in messages() {
            if let Message::ChannelRequest(mut request) = message
                && matches!(
                    request.request.request,
                    SessionRequest::WindowChange(_)
                        | SessionRequest::Signal(_)
                        | SessionRequest::XonXoff(_)
                        | SessionRequest::ExitStatus(_)
                        | SessionRequest::ExitSignal(_)
                )
            {
                let mut wire = drive::emit_in(Message::emitter(&message, &source)?, 7);
                let flag_at = 9usize.saturating_add(match request.request.request {
                    SessionRequest::WindowChange(_) => b"window-change".len(),
                    SessionRequest::Signal(_) => b"signal".len(),
                    SessionRequest::XonXoff(_) => b"xon-xoff".len(),
                    SessionRequest::ExitStatus(_) => b"exit-status".len(),
                    _ => b"exit-signal".len(),
                });
                *wire.get_mut(flag_at).ok_or(Flaw::Span)? = 1;
                assert!(read(Message::parser(), &wire).is_err());
                request.request.head.want_reply.value = 1;
                assert!(Message::emitter(&Message::ChannelRequest(request), &source).is_err());
            }
        }
        Ok(())
    }

    #[test]
    fn data_limit_counts_headers_and_extended_codes_are_preserved() -> Result<(), Error> {
        for kind in [0, STDERR, 33, u32::MAX] {
            let source = vec![0x80; MAX_PAYLOAD.saturating_sub(13)];
            let mut data = ExtendedData {
                recipient: 19,
                kind,
                data: Span {
                    start: 0,
                    end: source.len(),
                },
            };
            let wire = drive::emit_in(Message::emitter(&Message::ExtendedData(data), &source)?, 7);
            if let Message::ExtendedData(found) = read(Message::parser(), &wire)? {
                assert_eq!(
                    found.kind, kind,
                    "unspecified extended codes retain their meaning"
                );
                assert_eq!(found.data.of(&wire), Some(source.as_slice()));
            } else {
                panic!("extended data remains extended data");
            }
            data.data.end = data.data.end.saturating_add(1);
            let larger = vec![0; source.len().saturating_add(1)];
            assert!(Message::emitter(&Message::ExtendedData(data), &larger).is_err());
        }
        Ok(())
    }

    #[test]
    fn named_size_limits_include_names_headers_and_channel_numbers() {
        for prefix in [b"exec".as_slice(), b"unknown"] {
            for extra in [0usize, 1] {
                let size = MAX_PAYLOAD.saturating_sub(10).saturating_sub(prefix.len());
                let mut wire = vec![98, 0, 0, 0, 1];
                wire.extend_from_slice(&string(prefix));
                wire.push(0);
                let overhead = if prefix == b"exec" { 4 } else { 0 };
                let len = size.saturating_sub(overhead).saturating_add(extra);
                if overhead > 0 {
                    wire.extend_from_slice(
                        &(u32::try_from(len).expect("test packet length fits u32")).to_be_bytes(),
                    );
                }
                wire.resize(wire.len().saturating_add(len), 0);
                assert_eq!(
                    read(Message::parser(), &wire).is_ok(),
                    extra == 0,
                    "the whole channel request fits the transport payload"
                );
            }
        }
    }
}

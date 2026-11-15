//! GLOBAL_REQUEST, REQUEST_SUCCESS, REQUEST_FAILURE, CHANNEL_OPEN,
//! CHANNEL_OPEN_CONFIRMATION, CHANNEL_OPEN_FAILURE, CHANNEL_WINDOW_ADJUST,
//! CHANNEL_DATA, CHANNEL_EXTENDED_DATA, CHANNEL_EOF, CHANNEL_CLOSE,
//! CHANNEL_REQUEST, CHANNEL_SUCCESS and CHANNEL_FAILURE; RFC 4254 sections
//! 4 through 8. Named requests cover forwarding, terminal allocation,
//! environment, shell, command, subsystem, window changes, signals and exits.
//!
//! Input ends at the transport payload boundary. Unknown named requests
//! retain spans through that boundary. The caller owns channels, windows,
//! authorization and process execution. Names need at most 68 scratch bytes;
//! payloads stay in the caller's input.

use crate::ssh::{Boolean, Error, Language, MAX_NAME, MAX_PAYLOAD, Octets, ServiceName, Utf8};
use fictionet_codec::emit::{PutBytes, room};
use fictionet_codec::layout::{Layout, ToEnd, span_at};
use fictionet_codec::parse::{Span, rest};
use fictionet_codec::view::{Name, Place, Show, Value, View};
use fictionet_codec::{Emit, Fed, Flaw, Parse, layout};

pub const STDERR: u32 = 1;
/// For extras: OpenSSH host key announcements, outside RFC 4254.
pub const HOSTKEYS: &str = "hostkeys-00@openssh.com";
/// For extras: OpenSSH host key proofs, outside RFC 4254.
pub const HOSTKEYS_PROVE: &str = "hostkeys-prove-00@openssh.com";

layout! { pub struct Dimensions {
    columns: u32 be, rows: u32 be, pixel_width: u32 be, pixel_height: u32 be,
} }
layout! { pub struct TcpIp else Error {
    host: Octets, port: u32 be, originator: Octets, originator_port: u32 be,
} }
layout! { pub struct Forward else Error { address: Octets, port: u32 be, } }
layout! { pub struct GlobalHead else Error { want_reply: Boolean, } }
layout! { pub struct OpenHead {
    sender: u32 be, window: u32 be, max_packet: u32 be,
} }
layout! { pub struct RequestHead else Error { want_reply: Boolean, } }
layout! { pub struct Env else Error { name: Octets, value: Octets, } }
layout! { pub struct Exec else Error { command: Octets, } }
layout! { pub struct Subsystem else Error { name: ServiceName, } }
layout! { pub struct Signal else Error { name: SignalName, } }
layout! { pub struct ExitStatus { status: u32 be, } }
layout! { pub struct ExitSignal else Error {
    signal: SignalName, core_dumped: Boolean, message: Utf8, language: Language,
} }

fn signal_name(bytes: &[u8]) -> bool {
    matches!(
        bytes,
        b"ABRT"
            | b"ALRM"
            | b"FPE"
            | b"HUP"
            | b"ILL"
            | b"INT"
            | b"KILL"
            | b"PIPE"
            | b"QUIT"
            | b"SEGV"
            | b"TERM"
            | b"USR1"
            | b"USR2"
    ) || bytes.contains(&b'@')
}

pub struct SignalName;
pub struct ReadSignalName {
    name: <ServiceName as Layout>::Parser,
    bytes: [u8; MAX_NAME + 4],
    used: usize,
}

impl Parse for ReadSignalName {
    type Out<'a> = Span;
    type Error = Error;
    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<Span>), Error> {
        let (count, found) = self.name.feed(input)?;
        let end = self.used.checked_add(count).ok_or(Error::Length)?;
        let target = self.bytes.get_mut(self.used..end).ok_or(Error::Length)?;
        target.copy_from_slice(input.get(..count).ok_or(Flaw::Short)?);
        self.used = end;
        if let Fed::Last(span) = found
            && !signal_name(span.of(&self.bytes).ok_or(Flaw::Span)?)
        {
            return Err(Error::Name);
        }
        Ok((count, found))
    }
    fn end(&mut self) -> Result<Option<Span>, Error> {
        self.name.end()
    }
    fn reset(&mut self) {
        *self = SignalName::parser();
    }
}

impl Show for ReadSignalName {
    fn show<V: View>(&self, found: &Span, place: Place<'_>, view: &mut V) {
        self.name.show(found, place, view);
    }
}

impl Layout for SignalName {
    type Value = Span;
    type Error = Error;
    type Parser = ReadSignalName;
    type Emitter<'a> = <ServiceName as Layout>::Emitter<'a>;
    const EMPTY: Span = Span::EMPTY;
    fn parser() -> ReadSignalName {
        ReadSignalName {
            name: ServiceName::parser(),
            bytes: [0; MAX_NAME + 4],
            used: 0,
        }
    }
    fn emitter<'a>(value: &Span, bytes: &'a [u8]) -> Result<Self::Emitter<'a>, Error> {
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

layout! { pub struct TerminalMode else Error {
    opcode: u8 where (1..=159, else Error::Name), value: u32 be,
} }

/// Terminal settings stop at zero or an unknown encoding, as section 8
/// requires. Bytes after that opcode remain available to packet views.
pub struct Modes;

pub struct ReadModes {
    octets: <Octets as Layout>::Parser,
    used: usize,
    argument: u8,
    stopped: bool,
}

impl ReadModes {
    fn check(&mut self, byte: u8) {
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

impl Parse for ReadModes {
    type Out<'a> = Span;
    type Error = Error;

    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<Span>), Error> {
        let (used, found) = self.octets.feed(input)?;
        for (offset, &byte) in input.iter().take(used).enumerate() {
            if self.used.saturating_add(offset) >= 4 {
                self.check(byte);
            }
        }
        self.used = self.used.checked_add(used).ok_or(Error::Length)?;
        if found.is_last() && !self.stopped {
            return Err(Flaw::Cut.into());
        }
        Ok((used, found))
    }

    fn end(&mut self) -> Result<Option<Span>, Error> {
        self.octets.end()
    }

    fn reset(&mut self) {
        *self = Modes::parser();
    }
}

impl Show for ReadModes {
    fn show<V: View>(&self, found: &Span, place: Place<'_>, view: &mut V) {
        fictionet_codec::view::laid_out::<Modes, V>(found, Name::Is("modes"), place, view);
    }
}

impl Layout for Modes {
    type Value = Span;
    type Error = Error;
    type Parser = ReadModes;
    type Emitter<'a> = <Octets as Layout>::Emitter<'a>;
    const EMPTY: Span = Span::EMPTY;

    fn parser() -> ReadModes {
        ReadModes {
            octets: Octets::parser(),
            used: 0,
            argument: 0,
            stopped: false,
        }
    }

    fn emitter<'a>(value: &Span, bytes: &'a [u8]) -> Result<Self::Emitter<'a>, Error> {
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
        Octets::size(value)
    }
    fn shifted(value: Span, by: usize) -> Result<Span, Flaw> {
        Octets::shifted(value, by)
    }
    fn show<V: View>(value: &Span, name: Name, at: usize, bytes: &[u8], view: &mut V) {
        view.open(name, span_at(at, Self::size(value)));
        view.field(
            Name::Is("length"),
            span_at(at, 4),
            Value::Number(value.len() as u128),
        );
        let mut offset = 0usize;
        let data = match value.of(bytes) {
            Some(data) => data,
            None => {
                view.field(
                    Name::Is("modes"),
                    span_at(at.saturating_add(4), value.len()),
                    Value::Missing,
                );
                view.close();
                return;
            }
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
            let Ok((count, Fed::Last(mode))) = reader.feed(rest(data, offset)) else {
                let tail = rest(data, offset);
                view.field(
                    Name::Is("incomplete"),
                    span_at(here, tail.len()),
                    Value::Bytes(tail),
                );
                break;
            };
            TerminalMode::show(&mode, Name::Is("mode"), here, bytes, view);
            offset = offset.saturating_add(count);
        }
        view.close();
    }
}

layout! { pub struct Pty else Error {
    terminal: Octets, dimensions: Dimensions, modes: Modes,
} }

// SSH places common fields between a string discriminator and its body.
// The name alone is kept while cut; each body uses its declared layout.
macro_rules! named {
    ($message:ident, $choice:ident, $prefix:ident; $( $variant:ident($body:ty) = $name:literal ),+ $(,)?) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum $choice {
            $( $variant(<$body as Layout>::Value), )+
            Other { name: Span, data: Span },
        }
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub struct $message { pub head: $prefix, pub request: $choice }

        const _: () = {
            enum ReadBody {
                $( $variant(<$body as Layout>::Parser), )+
                Other(<ToEnd as Layout>::Parser),
            }
            enum PutBody<'a> {
                $( $variant(<$body as Layout>::Emitter<'a>), )+
                Other(PutBytes<'a>),
            }
            pub struct Reader {
                name: <ServiceName as Layout>::Parser,
                scratch: [u8; MAX_NAME + 4],
                name_used: usize,
                named: bool,
                head: <$prefix as Layout>::Parser,
                value: Option<$prefix>,
                body: Option<ReadBody>,
                base: usize,
                used: usize,
                done: bool,
            }
            impl Reader {
                fn found(&mut self, request: $choice) -> Result<$message, Error> {
                    self.done = true;
                    Ok($message { head: self.value.take().ok_or(Flaw::Cut)?, request })
                }
                fn unknown(&self, data: Span) -> Result<$choice, Error> {
                    Ok($choice::Other {
                        name: Span { start: 4, end: self.name_used },
                        data: data.shifted(self.base).ok_or(Flaw::Long)?,
                    })
                }
            }
            impl Parse for Reader {
                type Out<'a> = $message;
                type Error = Error;
                fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<$message>), Error> {
                    if self.done { return Ok((0, Fed::Nothing)); }
                    let mut used = 0usize;
                    if !self.named {
                        let (count, found) = self.name.feed(input)?;
                        let end = self.name_used.checked_add(count).ok_or(Error::Length)?;
                        let target = self.scratch.get_mut(self.name_used..end).ok_or(Error::Length)?;
                        target.copy_from_slice(input.get(..count).ok_or(Flaw::Short)?);
                        self.name_used = end;
                        self.used = end;
                        used = count;
                        if !found.is_last() { return Ok((used, Fed::Nothing)); }
                        self.named = true;
                    }
                    if self.value.is_none() {
                        let (count, found) = self.head.feed(rest(input, used)).map_err(Error::from)?;
                        used = used.checked_add(count).ok_or(Error::Length)?;
                        self.used = self.used.checked_add(count).ok_or(Error::Length)?;
                        let Fed::Last(value) = found else { return Ok((used, Fed::Nothing)); };
                        self.value = Some(<$prefix as Layout>::shifted(value, self.name_used)?);
                        self.base = self.used;
                        self.body = Some(match self.scratch.get(4..self.name_used).ok_or(Flaw::Short)? {
                            $( $name => ReadBody::$variant(<$body as Layout>::parser()), )+
                            _ => ReadBody::Other(ToEnd::parser()),
                        });
                    }
                    let body = self.body.as_mut().ok_or(Flaw::Cut)?;
                    let (count, found) = match body {
                        $( ReadBody::$variant(reader) => {
                            let (count, found) = reader.feed(rest(input, used))
                                .map_err(|error| Error::from(Into::<<$body as Layout>::Error>::into(error)))?;
                            let found = match found {
                                Fed::Last(value) => Some($choice::$variant(<$body as Layout>::shifted(value, self.base)?)),
                                _ => None,
                            };
                            (count, found)
                        }, )+
                        ReadBody::Other(reader) => {
                            let (count, _) = reader.feed(rest(input, used))?;
                            (count, None)
                        }
                    };
                    used = used.checked_add(count).ok_or(Error::Length)?;
                    self.used = self.used.checked_add(count).ok_or(Error::Length)?;
                    if self.used >= MAX_PAYLOAD { return Err(Error::Length); }
                    Ok((used, match found {
                        Some(request) => Fed::Last(self.found(request)?),
                        None => Fed::Nothing,
                    }))
                }
                fn end(&mut self) -> Result<Option<$message>, Error> {
                    if self.done || self.used == 0 { return Ok(None); }
                    let body = self.body.as_mut().ok_or(Flaw::Cut)?;
                    let request = match body {
                        $( ReadBody::$variant(reader) => {
                            let value = reader.end()
                                .map_err(|error| Error::from(Into::<<$body as Layout>::Error>::into(error)))?
                                .ok_or(Flaw::Cut)?;
                            $choice::$variant(<$body as Layout>::shifted(value, self.base)?)
                        }, )+
                        ReadBody::Other(reader) => {
                            let data = reader.end()?.ok_or(Flaw::Cut)?;
                            self.unknown(data)?
                        }
                    };
                    Ok(Some(self.found(request)?))
                }
                fn reset(&mut self) { *self = $message::parser(); }
            }
            impl Show for Reader {
                fn show<V: View>(&self, found: &$message, place: Place<'_>, view: &mut V) {
                    fictionet_codec::view::laid_out::<$message, V>(found, Name::Is(stringify!($message)), place, view);
                }
            }
            pub struct Writer<'a> {
                name: <ServiceName as Layout>::Emitter<'a>,
                head: <$prefix as Layout>::Emitter<'a>,
                body: PutBody<'a>,
            }
            impl Emit for Writer<'_> {
                fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
                    let (name, done) = self.name.emit(out);
                    if !done { return (name, false); }
                    let (head, done) = self.head.emit(room(out, name));
                    let used = name.saturating_add(head);
                    if !done { return (used, false); }
                    let (body, done) = match &mut self.body {
                        $( PutBody::$variant(writer) => writer.emit(room(out, used)), )+
                        PutBody::Other(writer) => writer.emit(room(out, used)),
                    };
                    (used.saturating_add(body), done)
                }
            }
            impl Layout for $message {
                type Value = Self;
                type Error = Error;
                type Parser = Reader;
                type Emitter<'a> = Writer<'a>;
                const EMPTY: Self = Self { head: <$prefix as Layout>::EMPTY,
                    request: $choice::Other { name: Span::EMPTY, data: Span::EMPTY } };
                fn parser() -> Reader {
                    Reader { name: ServiceName::parser(), scratch: [0; MAX_NAME + 4],
                        name_used: 0, named: false, head: <$prefix as Layout>::parser(),
                        value: None, body: None, base: 0, used: 0, done: false }
                }
                fn emitter<'a>(value: &Self, bytes: &'a [u8]) -> Result<Writer<'a>, Error> {
                    if Self::size(value) >= MAX_PAYLOAD { return Err(Error::Length); }
                    let (name, body) = match &value.request {
                        $( $choice::$variant(body) => {
                            let tag: &[u8] = $name;
                            (ServiceName::emitter(&Span { start: 0, end: tag.len() }, tag)?,
                             PutBody::$variant(<$body as Layout>::emitter(body, bytes).map_err(Error::from)?))
                        }, )+
                        $choice::Other { name, data } => {
                            let tag = name.of(bytes).ok_or(Flaw::Span)?;
                            if matches!(tag, $( $name )|+) { return Err(Flaw::Tag.into()); }
                            (ServiceName::emitter(name, bytes)?, PutBody::Other(PutBytes::new(data.of(bytes).ok_or(Flaw::Span)?)))
                        }
                    };
                    Ok(Writer { name, head: <$prefix as Layout>::emitter(&value.head, bytes).map_err(Error::from)?, body })
                }
                fn size(value: &Self) -> usize {
                    let (name, body) = match &value.request {
                        $( $choice::$variant(body) => (($name as &[u8]).len(), <$body as Layout>::size(body)), )+
                        $choice::Other { name, data } => (name.len(), data.len()),
                    };
                    name.saturating_add(4).saturating_add(<$prefix as Layout>::size(&value.head)).saturating_add(body)
                }
                fn shifted(mut value: Self, by: usize) -> Result<Self, Flaw> {
                    value.head = <$prefix as Layout>::shifted(value.head, by)?;
                    value.request = match value.request {
                        $( $choice::$variant(body) => $choice::$variant(<$body as Layout>::shifted(body, by)?), )+
                        $choice::Other { name, data } => $choice::Other {
                            name: name.shifted(by).ok_or(Flaw::Long)?, data: data.shifted(by).ok_or(Flaw::Long)?,
                        },
                    };
                    Ok(value)
                }
                fn show<V: View>(value: &Self, name: Name, at: usize, bytes: &[u8], view: &mut V) {
                    view.open(name, span_at(at, Self::size(value)));
                    let tag: &[u8] = match &value.request {
                        $( $choice::$variant(_) => $name, )+
                        $choice::Other { name, .. } => match name.of(bytes) { Some(tag) => tag, None => &[] },
                    };
                    view.field(Name::Is("name length"), span_at(at, 4), Value::Number(tag.len() as u128));
                    view.field(Name::Is("name"), span_at(at.saturating_add(4), tag.len()), Value::Bytes(tag));
                    let head_at = at.saturating_add(4).saturating_add(tag.len());
                    <$prefix as Layout>::show(&value.head, Name::Is("head"), head_at, bytes, view);
                    let body_at = head_at.saturating_add(<$prefix as Layout>::size(&value.head));
                    match &value.request {
                        $( $choice::$variant(body) => <$body as Layout>::show(body, Name::Is(stringify!($variant)), body_at, bytes, view), )+
                        $choice::Other { data, .. } => ToEnd::show(data, Name::Is("data"), body_at, bytes, view),
                    }
                    view.close();
                }
            }
        };
    };
}

named! { Global, GlobalRequest, GlobalHead;
    TcpIpForward(Forward) = b"tcpip-forward",
    CancelTcpIpForward(Forward) = b"cancel-tcpip-forward",
}
named! { ChannelOpen, OpenKind, OpenHead;
    Session([u8; 0]) = b"session",
    DirectTcpIp(TcpIp) = b"direct-tcpip",
    ForwardedTcpIp(TcpIp) = b"forwarded-tcpip",
}
named! { Request, SessionRequest, RequestHead;
    Pty(Pty) = b"pty-req", Shell([u8; 0]) = b"shell", Exec(Exec) = b"exec",
    Env(Env) = b"env", Subsystem(Subsystem) = b"subsystem",
    WindowChange(Dimensions) = b"window-change", Signal(Signal) = b"signal",
    ExitStatus(ExitStatus) = b"exit-status", ExitSignal(ExitSignal) = b"exit-signal",
}

layout! { pub struct ChannelRequest else Error {
    recipient: u32 be,
    request: Request
        where { Request::size(&request).saturating_add(5) <= MAX_PAYLOAD, else Error::Length }
        where {
            request.head.want_reply.value == 0 || !matches!(request.request,
                SessionRequest::WindowChange(_) | SessionRequest::Signal(_)
                | SessionRequest::ExitStatus(_) | SessionRequest::ExitSignal(_)),
            else Error::Reserved
        },
} }
layout! { pub struct ChannelOpenConfirmation else Error {
    recipient: u32 be, sender: u32 be, window: u32 be, max_packet: u32 be,
    data: bytes where { data.len().saturating_add(17) <= MAX_PAYLOAD, else Error::Length },
} }
layout! { pub struct ChannelOpenFailure else Error {
    recipient: u32 be, reason: u32 be, description: Utf8,
    language: Language where {
        description.len().saturating_add(language.len()).saturating_add(17) <= MAX_PAYLOAD,
        else Error::Length
    },
} }
layout! { pub struct WindowAdjust { recipient: u32 be, bytes: u32 be, } }
layout! { pub struct Data else Error {
    recipient: u32 be,
    data: Octets where { data.len().saturating_add(9) <= MAX_PAYLOAD, else Error::Length },
} }
layout! { pub struct ExtendedData else Error {
    recipient: u32 be, kind: u32 be,
    data: Octets where { data.len().saturating_add(13) <= MAX_PAYLOAD, else Error::Length },
} }
layout! { pub struct Channel { recipient: u32 be, } }
layout! { pub struct Success else Error {
    data: bytes where { data.len() < MAX_PAYLOAD, else Error::Length },
} }
layout! { pub struct ForwardingSuccess { port: u32 be, } }
layout! { pub enum Message: u8 else Error {
    GlobalRequest(Global) = 80, RequestSuccess(Success) = 81,
    RequestFailure([u8; 0]) = 82, ChannelOpen(ChannelOpen) = 90,
    ChannelOpenConfirmation(ChannelOpenConfirmation) = 91,
    ChannelOpenFailure(ChannelOpenFailure) = 92,
    WindowAdjust(WindowAdjust) = 93, Data(Data) = 94, ExtendedData(ExtendedData) = 95,
    Eof(Channel) = 96, Close(Channel) = 97, ChannelRequest(ChannelRequest) = 98,
    ChannelSuccess(Channel) = 99, ChannelFailure(Channel) = 100,
} }

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::{self, Kept, Token, Tree};
    use ssh_packet::binrw::{BinRead, BinWrite};
    use ssh_packet::connect;
    use std::io::Cursor;
    use std::vec::Vec;

    fn parse<L: Layout>(wire: &[u8]) -> Result<L::Value, L::Error> {
        let mut reader = L::parser();
        let (used, found) = reader.feed(wire).map_err(Into::into)?;
        assert_eq!(used, wire.len());
        match found {
            Fed::Last(value) => Ok(value),
            _ => reader.end().map_err(Into::into)?.ok_or(Flaw::Cut.into()),
        }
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

    fn properties<L>(value: &L::Value, source: &[u8]) -> Result<Vec<u8>, L::Error>
    where
        L: Layout,
        L::Value: core::fmt::Debug + PartialEq,
        L::Error: core::fmt::Debug,
        <L::Parser as Parse>::Error: core::fmt::Debug + PartialEq,
    {
        let wire = drive::emit_in(L::emitter(value, source)?, 4096);
        for size in [1, 2, 7, 4096] {
            assert_eq!(drive::emit_in(L::emitter(value, source)?, size), wire);
        }
        assert_eq!(parse::<L>(&wire)?, *value);
        drive::same_however_cut(L::parser, &wire, |_, _, found, last, notes| {
            assert!(last);
            notes.push(Token::Mark(format!("{found:?}")));
        })
        .map_err(Into::into)?;
        let mut tree = Tree::default();
        L::show(value, Name::Is("message"), 0, source, &mut tree);
        tree.closed();
        tree.covers(Span {
            start: 0,
            end: wire.len(),
        });
        for pair in tree.leaves.windows(2) {
            if matches!(
                pair[0].path.last(),
                Some(Name::Is("length" | "name length"))
            ) {
                let Kept::Number(length) = pair[0].value else {
                    panic!("length field");
                };
                let Kept::Bytes(ref bytes) = pair[1].value else {
                    continue;
                };
                assert_eq!(length, bytes.len() as u128);
            }
        }
        Ok(wire)
    }

    fn messages() -> Vec<(Message, Vec<u8>)> {
        let mut messages = Vec::new();
        for (id, text, flag) in [
            (0, &b""[..], 0),
            (17, &b"hello\0\xff"[..], 1),
            (u32::MAX, &b"longer"[..], 0),
        ] {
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
            for name in ["session", "direct-tcpip", "forwarded-tcpip"] {
                let mut source = vec![0; 17 + name.len()];
                let kind = if name == "session" {
                    OpenKind::Session([])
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
            for name in [
                "pty-req",
                "shell",
                "exec",
                "env",
                "subsystem",
                "window-change",
                "signal",
                "exit-status",
                "exit-signal",
            ] {
                let mut source = vec![0; 10 + name.len()];
                let dimensions = Dimensions {
                    columns: id,
                    rows: id,
                    pixel_width: id,
                    pixel_height: id,
                };
                let request = match name {
                    "pty-req" => {
                        let terminal = field(&mut source, b"vt100");
                        source.extend_from_slice(&[0; 16]);
                        let mut settings = vec![53];
                        settings.extend_from_slice(&id.to_be_bytes());
                        settings.push(0);
                        let modes = field(&mut source, &settings);
                        SessionRequest::Pty(Pty {
                            terminal,
                            dimensions,
                            modes,
                        })
                    }
                    "shell" => SessionRequest::Shell([]),
                    "exec" => SessionRequest::Exec(Exec {
                        command: field(&mut source, text),
                    }),
                    "env" => SessionRequest::Env(Env {
                        name: field(&mut source, b"LANG"),
                        value: field(&mut source, text),
                    }),
                    "subsystem" => SessionRequest::Subsystem(Subsystem {
                        name: field(&mut source, b"sftp"),
                    }),
                    "window-change" => SessionRequest::WindowChange(dimensions),
                    "signal" => SessionRequest::Signal(Signal {
                        name: field(&mut source, b"TERM"),
                    }),
                    "exit-status" => SessionRequest::ExitStatus(ExitStatus { status: id }),
                    _ => {
                        let signal = field(&mut source, b"ABRT");
                        source.push(0);
                        let message = field(&mut source, "π exited".as_bytes());
                        let language = field(&mut source, b"en");
                        SessionRequest::ExitSignal(ExitSignal {
                            signal,
                            core_dumped: Boolean { value: flag },
                            message,
                            language,
                        })
                    }
                };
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
        messages
    }

    #[test]
    fn messages_roundtrip_and_ignore_input_and_output_boundaries() -> Result<(), Error> {
        for (message, source) in messages() {
            properties::<Message>(&message, &source)?;
        }
        Ok(())
    }

    #[test]
    fn messages_agree_with_an_independent_implementation() -> Result<(), Error> {
        macro_rules! agreement {
            ($ty:ty, $wire:expr, $message:expr) => {{
                let mut input = Cursor::new(&$wire);
                let other = <$ty>::read_be(&mut input).expect("independent message reader");
                assert_eq!(input.position() as usize, $wire.len());
                let mut output = Cursor::new(Vec::new());
                other
                    .write_be(&mut output)
                    .expect("independent message emitter");
                assert_eq!(parse::<Message>(&output.into_inner())?, $message);
            }};
        }
        for (message, source) in messages() {
            let wire = drive::emit_in(Message::emitter(&message, &source)?, 7);
            match message {
                Message::GlobalRequest(_) => agreement!(connect::GlobalRequest<'_>, wire, message),
                Message::RequestSuccess(value) if value.data.is_empty() => {
                    agreement!(connect::RequestSuccess, wire, message)
                }
                Message::RequestSuccess(_) => agreement!(connect::ForwardingSuccess, wire, message),
                Message::RequestFailure(_) => agreement!(connect::RequestFailure, wire, message),
                Message::ChannelOpen(_) => agreement!(connect::ChannelOpen<'_>, wire, message),
                Message::ChannelOpenConfirmation(_) => {
                    agreement!(connect::ChannelOpenConfirmation, wire, message)
                }
                Message::ChannelOpenFailure(_) => {
                    agreement!(connect::ChannelOpenFailure<'_>, wire, message)
                }
                Message::WindowAdjust(_) => agreement!(connect::ChannelWindowAdjust, wire, message),
                Message::Data(_) => agreement!(connect::ChannelData<'_>, wire, message),
                Message::ExtendedData(_) => {
                    agreement!(connect::ChannelExtendedData<'_>, wire, message)
                }
                Message::Eof(_) => agreement!(connect::ChannelEof, wire, message),
                Message::Close(_) => agreement!(connect::ChannelClose, wire, message),
                Message::ChannelRequest(_) => {
                    agreement!(connect::ChannelRequest<'_>, wire, message)
                }
                Message::ChannelSuccess(_) => agreement!(connect::ChannelSuccess, wire, message),
                Message::ChannelFailure(_) => agreement!(connect::ChannelFailure, wire, message),
            }
        }
        Ok(())
    }

    #[test]
    fn unknown_named_bodies_keep_their_names_and_every_byte() -> Result<(), Error> {
        for body in [&b""[..], &b"opaque\0\xff"[..], &b"extension data"[..]] {
            let tag = b"extension@example.com";
            let mut source = vec![0];
            let name = field(&mut source, tag);
            source.push(0);
            let data = Span {
                start: source.len(),
                end: source.len() + body.len(),
            };
            source.extend_from_slice(body);
            let message = Message::GlobalRequest(Global {
                head: GlobalHead {
                    want_reply: Boolean { value: 0 },
                },
                request: GlobalRequest::Other { name, data },
            });
            properties::<Message>(&message, &source)?;
            let mut source = vec![0];
            let name = field(&mut source, tag);
            source.extend_from_slice(&[0; 12]);
            let data = Span {
                start: source.len(),
                end: source.len() + body.len(),
            };
            source.extend_from_slice(body);
            let message = Message::ChannelOpen(ChannelOpen {
                head: OpenHead {
                    sender: 3,
                    window: 4,
                    max_packet: 5,
                },
                request: OpenKind::Other { name, data },
            });
            properties::<Message>(&message, &source)?;
            let mut source = vec![0; 5];
            let name = field(&mut source, tag);
            source.push(0);
            let data = Span {
                start: source.len(),
                end: source.len() + body.len(),
            };
            source.extend_from_slice(body);
            let message = Message::ChannelRequest(ChannelRequest {
                recipient: 7,
                request: Request {
                    head: RequestHead {
                        want_reply: Boolean { value: 0 },
                    },
                    request: SessionRequest::Other { name, data },
                },
            });
            properties::<Message>(&message, &source)?;
        }
        Ok(())
    }

    #[test]
    fn notification_requests_have_false_reply_flags() -> Result<(), Error> {
        for (message, source) in messages() {
            let Message::ChannelRequest(mut value) = message else {
                continue;
            };
            if !matches!(
                value.request.request,
                SessionRequest::WindowChange(_)
                    | SessionRequest::Signal(_)
                    | SessionRequest::ExitStatus(_)
                    | SessionRequest::ExitSignal(_)
            ) {
                continue;
            }
            let mut wire = drive::emit_in(Message::emitter(&message, &source)?, 7);
            value.request.head.want_reply.value = 1;
            assert!(matches!(
                Message::emitter(&Message::ChannelRequest(value), &source),
                Err(Error::Reserved)
            ));
            let length = u32::from_be_bytes(wire[5..9].try_into().unwrap()) as usize;
            wire[9 + length] = 1;
            assert_eq!(parse::<Message>(&wire), Err(Error::Reserved));
        }
        Ok(())
    }

    #[test]
    fn terminal_modes_have_complete_arguments_and_a_stop_opcode() -> Result<(), Error> {
        for (content, allowed) in [
            (&b""[..], false),
            (&b"\0"[..], true),
            (&b"\x01\0\0\0\x03\0"[..], true),
            (&b"\x9f\xff\xff\xff\xff\0"[..], true),
            (&b"\x01\0\0\0"[..], false),
            (&b"\x01\0\0\0\0"[..], false),
            (&b"\xa0"[..], true),
            (&b"\xff\x01\0"[..], true),
            (&b"\0\x01"[..], true),
        ] {
            let mut source = Vec::new();
            let value = field(&mut source, content);
            let emitted = Modes::emitter(&value, &source);
            assert_eq!(emitted.is_ok(), allowed);
            let mut wire = (content.len() as u32).to_be_bytes().to_vec();
            wire.extend_from_slice(content);
            assert_eq!(parse::<Modes>(&wire).is_ok(), allowed);
            if allowed {
                let wire = properties::<Modes>(&value, &source)?;
                assert_eq!(
                    u32::from_be_bytes(wire[..4].try_into().unwrap()) as usize,
                    content.len()
                );
            }
        }
        Ok(())
    }

    #[test]
    fn message_data_fits_the_transport_payload_limit() {
        for (overhead, extended) in [(9, false), (13, true)] {
            for extra in [0, 1] {
                let source = vec![0; MAX_PAYLOAD + extra];
                let data = Span {
                    start: overhead,
                    end: source.len(),
                };
                let value = if extended {
                    Message::ExtendedData(ExtendedData {
                        recipient: 0,
                        kind: STDERR,
                        data,
                    })
                } else {
                    Message::Data(Data { recipient: 0, data })
                };
                assert_eq!(Message::emitter(&value, &source).is_ok(), extra == 0);
                let mut wire = vec![if extended { 95 } else { 94 }];
                wire.extend_from_slice(&0u32.to_be_bytes());
                if extended {
                    wire.extend_from_slice(&STDERR.to_be_bytes());
                }
                wire.extend_from_slice(&(data.len() as u32).to_be_bytes());
                wire.resize(source.len(), 0);
                assert_eq!(parse::<Message>(&wire).is_ok(), extra == 0);
            }
        }
    }

    #[test]
    fn cut_fields_are_errors_and_readers_stay_finished() -> Result<(), Error> {
        for (message, source) in messages() {
            if matches!(
                message,
                Message::RequestSuccess(_) | Message::ChannelOpenConfirmation(_)
            ) {
                continue;
            }
            let wire = drive::emit_in(Message::emitter(&message, &source)?, 7);
            for cut in 1..wire.len() {
                let mut reader = Message::parser();
                assert!(!reader.feed(&wire[..cut])?.1.is_last());
                assert!(reader.end().is_err());
            }
            let mut reader = Message::parser();
            assert!(reader.feed(&wire)?.1.is_last());
            assert_eq!(reader.feed(&wire)?, (0, Fed::Nothing));
            assert_eq!(reader.end()?, None);
            reader.reset();
            assert_eq!(reader.feed(&wire)?.1, Fed::Last(message));
        }
        Ok(())
    }

    #[test]
    fn signal_names_are_standard_or_use_the_extension_convention() -> Result<(), Error> {
        for (name, allowed) in [
            (&b"ABRT"[..], true),
            (b"TERM", true),
            (b"USR2", true),
            (b"RTMIN@example.org", true),
            (b"", false),
            (b"term", false),
            (b"SIGTERM", false),
            (b"UNKNOWN", false),
            (b"@domain", false),
            (b"TERM@", false),
            (b"TERM@a@b", false),
        ] {
            let mut source = Vec::new();
            let value = field(&mut source, name);
            assert_eq!(SignalName::emitter(&value, &source).is_ok(), allowed);
            let mut wire = (name.len() as u32).to_be_bytes().to_vec();
            wire.extend_from_slice(name);
            for cut in 0..=wire.len() {
                let mut reader = SignalName::parser();
                let result = reader
                    .feed(&wire[..cut])
                    .and_then(|_| reader.feed(&wire[cut..]));
                assert_eq!(result.is_ok(), allowed);
            }
            if allowed {
                properties::<SignalName>(&value, &source)?;
            }
        }
        Ok(())
    }

    #[test]
    fn named_payload_limits_include_the_name_prefix_and_channel_number() -> Result<(), Error> {
        for extra in [0, 1] {
            let mut source = vec![0; 10 + b"exec".len()];
            let command = field(&mut source, &vec![0; MAX_PAYLOAD - 18 + extra]);
            let value = Message::ChannelRequest(ChannelRequest {
                recipient: 0,
                request: Request {
                    head: RequestHead {
                        want_reply: Boolean { value: 1 },
                    },
                    request: SessionRequest::Exec(Exec { command }),
                },
            });
            assert_eq!(Message::emitter(&value, &source).is_ok(), extra == 0);
            let mut wire = vec![98];
            wire.extend_from_slice(&0u32.to_be_bytes());
            wire.extend_from_slice(&4u32.to_be_bytes());
            wire.extend_from_slice(b"exec");
            wire.push(1);
            wire.extend_from_slice(&(command.len() as u32).to_be_bytes());
            wire.resize(source.len(), 0);
            assert_eq!(parse::<Message>(&wire).is_ok(), extra == 0);
        }
        let source = b"tcpip-forward";
        let fake = Global {
            head: GlobalHead {
                want_reply: Boolean { value: 0 },
            },
            request: GlobalRequest::Other {
                name: Span {
                    start: 0,
                    end: source.len(),
                },
                data: Span::EMPTY,
            },
        };
        assert!(matches!(
            Global::emitter(&fake, source),
            Err(Error::Shape(Flaw::Tag))
        ));
        Ok(())
    }

    #[test]
    fn unspecified_extended_data_codes_are_preserved() -> Result<(), Error> {
        for kind in [0, 2, 0xfe00_0000, u32::MAX] {
            let value = Message::ExtendedData(ExtendedData {
                recipient: 4,
                kind,
                data: Span { start: 13, end: 13 },
            });
            properties::<Message>(&value, &[0; 13])?;
        }
        Ok(())
    }

    #[test]
    fn views_cover_fields_and_terminal_modes_at_any_offset() -> Result<(), Error> {
        for (message, source) in messages() {
            let wire = drive::emit_in(Message::emitter(&message, &source)?, 7);
            let mut tree = Tree::default();
            assert_eq!(
                fictionet_codec::view::read(&mut Message::parser(), &wire, 0, &mut tree)?,
                wire.len()
            );
            tree.closed();
            tree.covers(Span {
                start: 0,
                end: wire.len(),
            });
            assert!(
                tree.leaves
                    .iter()
                    .all(|leaf| !matches!(leaf.value, Kept::Missing))
            );
        }
        let mut source = vec![0; 4];
        let modes = field(&mut source, b"\x35\0\0\0\x01\0");
        let wire = drive::emit_in(Modes::emitter(&modes, &source)?, 7);
        let mut bytes = vec![0; 11];
        bytes.extend_from_slice(&wire);
        let mut tree = Tree::default();
        assert_eq!(
            fictionet_codec::view::read(&mut Modes::parser(), &bytes, 11, &mut tree)?,
            bytes.len()
        );
        tree.closed();
        tree.covers(Span {
            start: 11,
            end: bytes.len(),
        });
        for leaf in &tree.leaves {
            if leaf.path.last() == Some(&Name::Is("value")) {
                let encoded = u32::from_be_bytes(leaf.span.of(&bytes).unwrap().try_into().unwrap());
                assert_eq!(leaf.value, Kept::Number(u128::from(encoded)));
            }
        }
        Ok(())
    }
}

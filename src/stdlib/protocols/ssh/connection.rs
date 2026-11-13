//! Connection payloads for channels, forwarding and session requests.
//!
//! These codecs perform no I/O and grant no access. The caller owns channel
//! identifiers, window accounting and permission to execute or forward.

use super::auth::{Payload, reader, rest};
use super::{Error, Reader, Strings};
use fictionet::stdlib::codec::{Heap, HeapBound, Wire, most_list_places};

/// Extended channel data type for standard error.
pub const STDERR: u32 = 1;

/// A TCP endpoint pair carried by a forwarding channel open.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TcpIp {
    /// Destination or listening address.
    pub host: String,
    /// Destination or listening port.
    pub port: u32,
    /// Originating address.
    pub originator: String,
    /// Originating port.
    pub originator_port: u32,
}

/// Channel type and its opening fields.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OpenKind {
    /// A shell, command or subsystem session.
    Session,
    /// A client requests a connection through the server.
    DirectTcpIp(TcpIp),
    /// A server reports a connection to a forwarded listener.
    ForwardedTcpIp(TcpIp),
    /// An extension interpreted by the caller.
    Other {
        /// Channel type name.
        name: String,
        /// Type specific fields.
        data: Vec<u8>,
    },
}

/// The global request in which an OpenSSH server announces all its host
/// keys once a client has authenticated, asking for no reply (OpenSSH's
/// PROTOCOL file, section 2.5).
pub const HOSTKEYS: &str = "hostkeys-00@openssh.com";
/// The global request in which a client asks the server to prove it holds
/// the private halves of host keys it announced (PROTOCOL, section 2.5).
pub const HOSTKEYS_PROVE: &str = "hostkeys-prove-00@openssh.com";

/// Appends a GLOBAL_REQUEST (80) for [`HOSTKEYS`] that asks for no reply
/// and carries each of `keys`, a public key blob, as a string, written
/// from blobs it does not own. `out` is unchanged on error.
pub fn write_host_keys<'a>(
    keys: impl Iterator<Item = &'a [u8]>,
    out: &mut Vec<u8>,
) -> Result<(), Error> {
    let mut w = Payload::new(out, 80)?;
    w.name(HOSTKEYS)?;
    w.byte(0)?;
    for key in keys {
        w.string(key)?;
    }
    w.finish();
    Ok(())
}

/// A request outside any channel.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GlobalRequest {
    /// Start listening on the requested address and port.
    TcpIpForward {
        /// Address to bind.
        address: String,
        /// Port, or zero to allocate one.
        port: u32,
    },
    /// Stop listening on a previously forwarded address and port.
    CancelTcpIpForward {
        /// Previously bound address.
        address: String,
        /// Previously bound port.
        port: u32,
    },
    /// An extension interpreted by the caller.
    Other {
        /// Request name.
        name: String,
        /// Request specific fields.
        data: Vec<u8>,
    },
}

/// A terminal mode opcode and its value. Opcodes one through one hundred
/// fifty nine carry values; zero terminates the mode list.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TerminalMode {
    /// Terminal mode opcode.
    pub opcode: u8,
    /// Mode setting or baud rate.
    pub value: u32,
}

/// Terminal dimensions shared by allocation and resize requests.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Dimensions {
    /// Character columns.
    pub columns: u32,
    /// Character rows.
    pub rows: u32,
    /// Pixel width, or zero if unknown.
    pub pixel_width: u32,
    /// Pixel height, or zero if unknown.
    pub pixel_height: u32,
}

/// A typed session request.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SessionRequest {
    /// Allocate a pseudo terminal.
    Pty {
        /// Terminal type.
        terminal: String,
        /// Initial terminal dimensions.
        dimensions: Dimensions,
        /// Terminal settings in wire order. Decoding stops at a terminator,
        /// an opcode whose encoding is not defined by the base protocol, or
        /// the end of the encoded modes.
        modes: Vec<TerminalMode>,
    },
    /// Start the user's shell.
    Shell,
    /// Execute command bytes.
    Exec(Vec<u8>),
    /// Set an environment variable.
    Env {
        /// Variable name.
        name: Vec<u8>,
        /// Variable value.
        value: Vec<u8>,
    },
    /// Start a named subsystem.
    Subsystem(String),
    /// Resize the terminal.
    WindowChange(Dimensions),
    /// Deliver a signal, without a `SIG` prefix.
    Signal(String),
    /// Report process exit status.
    ExitStatus(u32),
    /// Report termination by signal.
    ExitSignal {
        /// Signal name without `SIG`.
        signal: String,
        /// Whether a core dump was produced.
        core_dumped: bool,
        /// Human readable detail.
        message: String,
        /// Language tag.
        language: String,
    },
    /// An extension interpreted by the caller.
    Other {
        /// Request name.
        name: String,
        /// Request specific fields.
        data: Vec<u8>,
    },
}

/// Connection messages represented as transport payloads.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Message {
    /// A connection wide request.
    GlobalRequest {
        /// Whether a success or failure reply is required.
        want_reply: bool,
        /// Request fields.
        request: GlobalRequest,
    },
    /// A successful global request, with request specific response fields.
    RequestSuccess(Vec<u8>),
    /// A failed global request.
    RequestFailure,
    /// Ask to open a channel.
    ChannelOpen {
        /// Sender's channel identifier.
        sender: u32,
        /// Initial receive window.
        window: u32,
        /// Maximum received data packet length.
        max_packet: u32,
        /// Channel type and fields.
        kind: OpenKind,
    },
    /// Accept a channel.
    ChannelOpenConfirmation {
        /// Peer's channel identifier.
        recipient: u32,
        /// Sender's channel identifier.
        sender: u32,
        /// Initial receive window.
        window: u32,
        /// Maximum received data packet length.
        max_packet: u32,
        /// Channel type specific fields.
        data: Vec<u8>,
    },
    /// Refuse a channel.
    ChannelOpenFailure {
        /// Peer's channel identifier.
        recipient: u32,
        /// Reason code, including extension values.
        reason: u32,
        /// Human readable description.
        description: String,
        /// Language tag.
        language: String,
    },
    /// Add credit to a channel's send window.
    WindowAdjust {
        /// Peer's channel identifier.
        recipient: u32,
        /// Additional credit.
        bytes: u32,
    },
    /// Ordinary channel data.
    Data {
        /// Peer's channel identifier.
        recipient: u32,
        /// Data bytes.
        data: Vec<u8>,
    },
    /// Extended data, with kind one denoting standard error.
    ExtendedData {
        /// Peer's channel identifier.
        recipient: u32,
        /// Extended data type code.
        kind: u32,
        /// Data bytes.
        data: Vec<u8>,
    },
    /// No more data will be sent to this channel.
    Eof(u32),
    /// Close this channel, acknowledging a peer close if one arrived.
    Close(u32),
    /// A request within a channel.
    ChannelRequest {
        /// Peer's channel identifier.
        recipient: u32,
        /// Whether a success or failure reply is required.
        want_reply: bool,
        /// Request fields.
        request: SessionRequest,
    },
    /// Successful channel request for this recipient.
    ChannelSuccess(u32),
    /// Failed channel request for this recipient.
    ChannelFailure(u32),
}

fictionet::heap_of! {
    TcpIp { host, port, originator, originator_port }
    TerminalMode { opcode, value }
    Dimensions { columns, rows, pixel_width, pixel_height }
}

impl Heap for OpenKind {
    fn heap(&self) -> usize {
        match self {
            Self::Session => 0,
            Self::DirectTcpIp(ends) | Self::ForwardedTcpIp(ends) => ends.heap(),
            Self::Other { name, data } => name.heap() + data.heap(),
        }
    }
}

impl Heap for GlobalRequest {
    fn heap(&self) -> usize {
        match self {
            Self::TcpIpForward { address, port: _ }
            | Self::CancelTcpIpForward { address, port: _ } => address.heap(),
            Self::Other { name, data } => name.heap() + data.heap(),
        }
    }
}

impl Heap for SessionRequest {
    fn heap(&self) -> usize {
        match self {
            Self::Pty {
                terminal,
                dimensions,
                modes,
            } => terminal.heap() + dimensions.heap() + modes.heap(),
            Self::Shell | Self::WindowChange(_) | Self::ExitStatus(_) => 0,
            Self::Exec(command) => command.heap(),
            Self::Env { name, value } => name.heap() + value.heap(),
            Self::Subsystem(name) | Self::Signal(name) => name.heap(),
            Self::ExitSignal {
                signal,
                core_dumped: _,
                message,
                language,
            } => signal.heap() + message.heap() + language.heap(),
            Self::Other { name, data } => name.heap() + data.heap(),
        }
    }
}

impl Heap for Message {
    fn heap(&self) -> usize {
        match self {
            Self::GlobalRequest {
                want_reply: _,
                request,
            } => request.heap(),
            Self::RequestSuccess(data) => data.heap(),
            Self::ChannelOpen { kind, .. } => kind.heap(),
            Self::ChannelOpenConfirmation { data, .. } => data.heap(),
            Self::ChannelOpenFailure {
                description,
                language,
                ..
            } => description.heap() + language.heap(),
            Self::Data { data, .. } | Self::ExtendedData { data, .. } => data.heap(),
            Self::ChannelRequest { request, .. } => request.heap(),
            Self::RequestFailure
            | Self::WindowAdjust { .. }
            | Self::Eof(_)
            | Self::Close(_)
            | Self::ChannelSuccess(_)
            | Self::ChannelFailure(_) => 0,
        }
    }
}

/// Every string of a message, the request or channel type's name among
/// them while it is read, copies distinct bytes of the payload, made
/// whole: together at most the payload's length. A terminal request also
/// has places for its modes, each taking five bytes, in a vector grown by
/// pushes. Channel data holds only its bytes.
impl HeapBound for Message {
    fn most_heap(len: usize) -> usize {
        len + most_list_places::<TerminalMode>(len, 5)
    }
    fn most_heap_of(payload: &[u8]) -> usize {
        match payload.first() {
            Some(98) => Self::most_heap(payload.len()),
            Some(82 | 93 | 96 | 97 | 99 | 100) => 0,
            _ => payload.len(),
        }
    }
}

impl Dimensions {
    fn read(r: &mut Reader<'_>) -> Result<Self, Error> {
        Ok(Self {
            columns: r.uint32()?,
            rows: r.uint32()?,
            pixel_width: r.uint32()?,
            pixel_height: r.uint32()?,
        })
    }
    fn write(&self, w: &mut Payload<'_>) -> Result<(), Error> {
        w.uint32(self.columns)?;
        w.uint32(self.rows)?;
        w.uint32(self.pixel_width)?;
        w.uint32(self.pixel_height)
    }
}

impl TcpIp {
    fn read(r: &mut Reader<'_>, strings: Strings) -> Result<Self, Error> {
        Ok(Self {
            host: r.text_as(strings)?,
            port: r.uint32()?,
            originator: r.text_as(strings)?,
            originator_port: r.uint32()?,
        })
    }
    fn write(&self, w: &mut Payload<'_>) -> Result<(), Error> {
        w.string(self.host.as_bytes())?;
        w.uint32(self.port)?;
        w.string(self.originator.as_bytes())?;
        w.uint32(self.originator_port)
    }
}

impl SessionRequest {
    fn name(&self) -> &str {
        match self {
            Self::Pty { .. } => "pty-req",
            Self::Shell => "shell",
            Self::Exec(_) => "exec",
            Self::Env { .. } => "env",
            Self::Subsystem(_) => "subsystem",
            Self::WindowChange(_) => "window-change",
            Self::Signal(_) => "signal",
            Self::ExitStatus(_) => "exit-status",
            Self::ExitSignal { .. } => "exit-signal",
            Self::Other { name, .. } => name,
        }
    }

    fn read(request: String, r: &mut Reader<'_>, strings: Strings) -> Result<Self, Error> {
        Ok(match request.as_str() {
            "pty-req" => {
                let terminal = r.text_as(strings)?;
                let dimensions = Dimensions::read(r)?;
                let mut modes_reader = Reader::new(r.string()?);
                let mut modes = Vec::new();
                // The modes end at TTY_OP_END, at an opcode RFC 4254
                // section 8 leaves undefined, or where the string ends:
                // paramiko and libssh2 send an empty string for no modes.
                while !modes_reader.remaining().is_empty() {
                    let opcode = modes_reader.byte()?;
                    if opcode == 0 || opcode >= 160 {
                        break;
                    }
                    modes.push(TerminalMode {
                        opcode,
                        value: modes_reader.uint32()?,
                    });
                }
                Self::Pty {
                    terminal,
                    dimensions,
                    modes,
                }
            }
            "shell" => Self::Shell,
            "exec" => Self::Exec(r.string_as(strings)?.to_vec()),
            "env" => Self::Env {
                name: r.string_as(strings)?.to_vec(),
                value: r.string_as(strings)?.to_vec(),
            },
            "subsystem" => Self::Subsystem(r.text_as(strings)?),
            "window-change" => Self::WindowChange(Dimensions::read(r)?),
            "signal" => Self::Signal(r.name_as(strings)?),
            "exit-status" => Self::ExitStatus(r.uint32()?),
            "exit-signal" => Self::ExitSignal {
                signal: r.name_as(strings)?,
                core_dumped: r.boolean()?,
                message: r.text_as(strings)?,
                language: r.text_as(strings)?,
            },
            _ => Self::Other {
                name: request,
                data: rest(r),
            },
        })
    }

    fn write(&self, w: &mut Payload<'_>) -> Result<(), Error> {
        match self {
            Self::Pty {
                terminal,
                dimensions,
                modes,
            } => {
                w.string(terminal.as_bytes())?;
                dimensions.write(w)?;
                if modes
                    .iter()
                    .any(|mode| mode.opcode == 0 || mode.opcode >= 160)
                {
                    return Err(Error::Unwritable);
                }
                // The modes as one string, written in place: each opcode
                // and its value, then the terminator. The payload's limit
                // bounds how many there may be.
                let length = modes
                    .len()
                    .checked_mul(5)
                    .and_then(|length| u32::try_from(length + 1).ok())
                    .ok_or(Error::Unwritable)?;
                w.uint32(length)?;
                for mode in modes {
                    w.byte(mode.opcode)?;
                    w.uint32(mode.value)?;
                }
                w.byte(0)?;
            }
            Self::Shell => (),
            Self::Exec(command) => w.string(command)?,
            Self::Env { name, value } => {
                w.string(name)?;
                w.string(value)?;
            }
            Self::Subsystem(subsystem) => w.string(subsystem.as_bytes())?,
            Self::WindowChange(dimensions) => dimensions.write(w)?,
            Self::Signal(signal) => w.name(signal)?,
            Self::ExitStatus(status) => w.uint32(*status)?,
            Self::ExitSignal {
                signal,
                core_dumped,
                message,
                language,
            } => {
                w.name(signal)?;
                w.byte(u8::from(*core_dumped))?;
                w.string(message.as_bytes())?;
                w.string(language.as_bytes())?;
            }
            Self::Other { name, data } => {
                if matches!(
                    name.as_str(),
                    "pty-req"
                        | "shell"
                        | "exec"
                        | "env"
                        | "subsystem"
                        | "window-change"
                        | "signal"
                        | "exit-status"
                        | "exit-signal"
                ) {
                    return Err(Error::Unwritable);
                }
                w.raw(data)?;
            }
        }
        Ok(())
    }
}

impl Wire for Message {
    type ParseError = Error;
    type WriteError = Error;

    fn parse(payload: &[u8]) -> Result<Self, Error> {
        Self::parse_as(payload, Strings::Rfc4251)
    }

    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        self.write_as(out, false)
    }
}

impl Message {
    /// Reads the message in `payload` as [`Wire::parse`] does, its names
    /// and text as `strings` reads them.
    pub fn parse_as(payload: &[u8], strings: Strings) -> Result<Self, Error> {
        let mut r = reader(payload)?;
        let message = match r.byte()? {
            80 => {
                let request = r.name_as(strings)?;
                let want_reply = r.boolean()?;
                let request = match request.as_str() {
                    "tcpip-forward" => GlobalRequest::TcpIpForward {
                        address: r.text_as(strings)?,
                        port: r.uint32()?,
                    },
                    "cancel-tcpip-forward" => GlobalRequest::CancelTcpIpForward {
                        address: r.text_as(strings)?,
                        port: r.uint32()?,
                    },
                    _ => GlobalRequest::Other {
                        name: request,
                        data: rest(&mut r),
                    },
                };
                Self::GlobalRequest {
                    want_reply,
                    request,
                }
            }
            81 => Self::RequestSuccess(rest(&mut r)),
            82 => Self::RequestFailure,
            90 => {
                let kind = r.name_as(strings)?;
                let sender = r.uint32()?;
                let window = r.uint32()?;
                let max_packet = r.uint32()?;
                let kind = match kind.as_str() {
                    "session" => OpenKind::Session,
                    "direct-tcpip" => OpenKind::DirectTcpIp(TcpIp::read(&mut r, strings)?),
                    "forwarded-tcpip" => OpenKind::ForwardedTcpIp(TcpIp::read(&mut r, strings)?),
                    _ => OpenKind::Other {
                        name: kind,
                        data: rest(&mut r),
                    },
                };
                Self::ChannelOpen {
                    sender,
                    window,
                    max_packet,
                    kind,
                }
            }
            91 => Self::ChannelOpenConfirmation {
                recipient: r.uint32()?,
                sender: r.uint32()?,
                window: r.uint32()?,
                max_packet: r.uint32()?,
                data: rest(&mut r),
            },
            92 => Self::ChannelOpenFailure {
                recipient: r.uint32()?,
                reason: r.uint32()?,
                description: r.text_as(strings)?,
                language: r.text_as(strings)?,
            },
            93 => Self::WindowAdjust {
                recipient: r.uint32()?,
                bytes: r.uint32()?,
            },
            94 => Self::Data {
                recipient: r.uint32()?,
                data: r.string()?.to_vec(),
            },
            95 => Self::ExtendedData {
                recipient: r.uint32()?,
                kind: r.uint32()?,
                data: r.string()?.to_vec(),
            },
            96 => Self::Eof(r.uint32()?),
            97 => Self::Close(r.uint32()?),
            98 => {
                let recipient = r.uint32()?;
                let request = r.name_as(strings)?;
                let want_reply = r.boolean()?;
                Self::ChannelRequest {
                    recipient,
                    want_reply,
                    request: SessionRequest::read(request, &mut r, strings)?,
                }
            }
            99 => Self::ChannelSuccess(r.uint32()?),
            100 => Self::ChannelFailure(r.uint32()?),
            _ => return Err(Error::Unwritable),
        };
        r.finish()?;
        Ok(message)
    }

    /// The payload as the server read the message, with no limit on its
    /// length and no rule on its names, so a message read under a
    /// transport's larger [`Limits`](super::transport::Limits), or with
    /// [`Strings::Cstrings`], is written back whole. [`Wire::write`]
    /// writes at most [`MAX_PAYLOAD`](super::MAX_PAYLOAD) bytes, as every peer reads (RFC 4253
    /// section 6.1), and only names RFC 4251 allows.
    pub fn read_payload(&self) -> Result<Vec<u8>, Error> {
        let mut out = Vec::new();
        self.write_as(&mut out, true)?;
        Ok(out)
    }

    /// [`Wire::write`], or [`read_payload`](Self::read_payload) when
    /// `read_back`.
    fn write_as(&self, out: &mut Vec<u8>, read_back: bool) -> Result<(), Error> {
        let number = match self {
            Self::GlobalRequest { .. } => 80,
            Self::RequestSuccess(_) => 81,
            Self::RequestFailure => 82,
            Self::ChannelOpen { .. } => 90,
            Self::ChannelOpenConfirmation { .. } => 91,
            Self::ChannelOpenFailure { .. } => 92,
            Self::WindowAdjust { .. } => 93,
            Self::Data { .. } => 94,
            Self::ExtendedData { .. } => 95,
            Self::Eof(_) => 96,
            Self::Close(_) => 97,
            Self::ChannelRequest { .. } => 98,
            Self::ChannelSuccess(_) => 99,
            Self::ChannelFailure(_) => 100,
        };
        let mut w = if read_back {
            Payload::read_back(out, number)?
        } else {
            Payload::new(out, number)?
        };
        match self {
            Self::GlobalRequest {
                want_reply,
                request,
            } => {
                w.name(match request {
                    GlobalRequest::TcpIpForward { .. } => "tcpip-forward",
                    GlobalRequest::CancelTcpIpForward { .. } => "cancel-tcpip-forward",
                    GlobalRequest::Other { name, .. } => name,
                })?;
                w.byte(u8::from(*want_reply))?;
                match request {
                    GlobalRequest::TcpIpForward { address, port }
                    | GlobalRequest::CancelTcpIpForward { address, port } => {
                        w.string(address.as_bytes())?;
                        w.uint32(*port)?;
                    }
                    GlobalRequest::Other { name, data } => {
                        if matches!(name.as_str(), "tcpip-forward" | "cancel-tcpip-forward") {
                            return Err(Error::Unwritable);
                        }
                        w.raw(data)?;
                    }
                }
            }
            Self::RequestSuccess(data) => w.raw(data)?,
            Self::RequestFailure => (),
            Self::ChannelOpen {
                sender,
                window,
                max_packet,
                kind,
            } => {
                w.name(match kind {
                    OpenKind::Session => "session",
                    OpenKind::DirectTcpIp(_) => "direct-tcpip",
                    OpenKind::ForwardedTcpIp(_) => "forwarded-tcpip",
                    OpenKind::Other { name, .. } => name,
                })?;
                w.uint32(*sender)?;
                w.uint32(*window)?;
                w.uint32(*max_packet)?;
                match kind {
                    OpenKind::Session => (),
                    OpenKind::DirectTcpIp(tcp) | OpenKind::ForwardedTcpIp(tcp) => {
                        tcp.write(&mut w)?
                    }
                    OpenKind::Other { name, data } => {
                        if matches!(
                            name.as_str(),
                            "session" | "direct-tcpip" | "forwarded-tcpip"
                        ) {
                            return Err(Error::Unwritable);
                        }
                        w.raw(data)?;
                    }
                }
            }
            Self::ChannelOpenConfirmation {
                recipient,
                sender,
                window,
                max_packet,
                data,
            } => {
                w.uint32(*recipient)?;
                w.uint32(*sender)?;
                w.uint32(*window)?;
                w.uint32(*max_packet)?;
                w.raw(data)?;
            }
            Self::ChannelOpenFailure {
                recipient,
                reason,
                description,
                language,
            } => {
                w.uint32(*recipient)?;
                w.uint32(*reason)?;
                w.string(description.as_bytes())?;
                w.string(language.as_bytes())?;
            }
            Self::WindowAdjust { recipient, bytes } => {
                w.uint32(*recipient)?;
                w.uint32(*bytes)?;
            }
            Self::Data { recipient, data } => {
                w.uint32(*recipient)?;
                w.string(data)?;
            }
            Self::ExtendedData {
                recipient,
                kind,
                data,
            } => {
                w.uint32(*recipient)?;
                w.uint32(*kind)?;
                w.string(data)?;
            }
            Self::Eof(recipient)
            | Self::Close(recipient)
            | Self::ChannelSuccess(recipient)
            | Self::ChannelFailure(recipient) => w.uint32(*recipient)?,
            Self::ChannelRequest {
                recipient,
                want_reply,
                request,
            } => {
                w.uint32(*recipient)?;
                w.name(request.name())?;
                w.byte(u8::from(*want_reply))?;
                request.write(&mut w)?;
            }
        }
        w.finish();
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::stdlib::protocols::ssh::MAX_PAYLOAD;
    use fictionet::stdlib::{
        codec::{Lcg, assert_heap_bound},
        test_support::{assert_write, mutate, rounds},
    };

    fn dimensions(g: &mut Lcg) -> Dimensions {
        Dimensions {
            columns: g.next() as u32,
            rows: g.next() as u32,
            pixel_width: g.next() as u32,
            pixel_height: g.next() as u32,
        }
    }

    #[test]
    fn randomized_connection_roundtrips() {
        let mut g = Lcg::new(0x636f6e6e);
        for _ in 0..rounds(1000) {
            for message in messages(&mut g) {
                assert_write(&message).unwrap();
                let mut bytes = message.to_bytes().unwrap();
                mutate(&mut g, &mut bytes);
                if let Ok(parsed) = Message::parse(&bytes) {
                    assert_write(&parsed).unwrap();
                }
            }
        }
    }

    /// A terminal request read with its modes as `modes` sends them.
    fn pty_request(modes: &[u8]) -> Result<Message, Error> {
        let string = |payload: &mut Vec<u8>, bytes: &[u8]| {
            payload.extend_from_slice(&(bytes.len() as u32).to_be_bytes());
            payload.extend_from_slice(bytes);
        };
        // CHANNEL_REQUEST to channel 7, wanting a reply.
        let mut payload = vec![98, 0, 0, 0, 7];
        string(&mut payload, b"pty-req");
        payload.push(1);
        string(&mut payload, b"xterm");
        for dimension in [80u32, 24, 0, 0] {
            payload.extend_from_slice(&dimension.to_be_bytes());
        }
        string(&mut payload, modes);
        Message::parse(&payload)
    }

    /// The modes end at TTY_OP_END, at an undefined opcode, or where the
    /// string ends: paramiko's `get_pty` and libssh2's
    /// `channel_request_pty` send an empty string, and a list may stop
    /// after a whole mode. A value cut short is still refused.
    #[test]
    fn terminal_modes_end_where_their_string_ends() {
        let modes = |request: Result<Message, Error>| match request {
            Ok(Message::ChannelRequest {
                request: SessionRequest::Pty { modes, .. },
                ..
            }) => Ok(modes
                .iter()
                .map(|m| (m.opcode, m.value))
                .collect::<Vec<_>>()),
            Ok(other) => panic!("{other:?}"),
            Err(error) => Err(error),
        };
        let speed = [128, 0, 0, 0x96, 0];
        assert_eq!(modes(pty_request(b"")), Ok(vec![]));
        assert_eq!(modes(pty_request(&[0])), Ok(vec![]));
        assert_eq!(modes(pty_request(&speed)), Ok(vec![(128, 38400)]));
        assert_eq!(
            modes(pty_request(&[&speed[..], &[0]].concat())),
            Ok(vec![(128, 38400)])
        );
        assert_eq!(
            modes(pty_request(&[&speed[..], &[200, 1, 2]].concat())),
            Ok(vec![(128, 38400)])
        );
        assert!(modes(pty_request(&speed[..3])).is_err());
    }

    /// Each parsed message holds at most its type's bound: random ones of
    /// every kind, and terminal requests with as many modes as a payload
    /// holds and fewer, the shortest items there are.
    #[test]
    fn parsed_connection_messages_hold_at_most_their_bound() {
        let mut g = Lcg::new(0x68656170);
        let mut payloads = Vec::new();
        for _ in 0..200 {
            payloads.extend(messages(&mut g).iter().map(|m| m.to_bytes().unwrap()));
        }
        let most_modes = (MAX_PAYLOAD - 64) / 5;
        for count in [0, 1, 2, 3, 4, 5, 100, 1000, most_modes] {
            let request = Message::ChannelRequest {
                recipient: 0,
                want_reply: false,
                request: SessionRequest::Pty {
                    terminal: String::new(),
                    dimensions: Dimensions::default(),
                    modes: vec![
                        TerminalMode {
                            opcode: 1,
                            value: 0,
                        };
                        count
                    ],
                },
            };
            payloads.push(request.to_bytes().unwrap());
        }
        payloads.push(
            Message::Data {
                recipient: 0,
                data: vec![7; MAX_PAYLOAD - 9],
            }
            .to_bytes()
            .unwrap(),
        );
        assert_heap_bound(&payloads, Message::parse);
    }

    /// One of each message, with random fields.
    fn messages(g: &mut Lcg) -> Vec<Message> {
        let recipient = g.next() as u32;
        let requests = [
            SessionRequest::Pty {
                terminal: g.text(50),
                dimensions: dimensions(g),
                modes: (0..g.index(30))
                    .map(|_| TerminalMode {
                        opcode: (1 + g.index(159)) as u8,
                        value: g.next() as u32,
                    })
                    .collect(),
            },
            SessionRequest::Shell,
            SessionRequest::Exec(g.bytes(300)),
            SessionRequest::Env {
                name: g.bytes(50),
                value: g.bytes(200),
            },
            SessionRequest::Subsystem(g.text(50)),
            SessionRequest::WindowChange(dimensions(g)),
            SessionRequest::Signal("TERM".into()),
            SessionRequest::ExitStatus(g.next() as u32),
            SessionRequest::ExitSignal {
                signal: "HUP".into(),
                core_dumped: g.coin(),
                message: g.text(100),
                language: g.text(20),
            },
            SessionRequest::Other {
                name: "extension@example.com".into(),
                data: g.bytes(200),
            },
        ];
        let tcp = TcpIp {
            host: g.text(100),
            port: g.next() as u32,
            originator: g.text(100),
            originator_port: g.next() as u32,
        };
        let mut messages = vec![
            Message::RequestSuccess(g.bytes(200)),
            Message::RequestFailure,
            Message::ChannelOpenConfirmation {
                recipient,
                sender: g.next() as u32,
                window: g.next() as u32,
                max_packet: g.next() as u32,
                data: g.bytes(200),
            },
            Message::ChannelOpenFailure {
                recipient,
                reason: g.next() as u32,
                description: g.text(100),
                language: g.text(20),
            },
            Message::WindowAdjust {
                recipient,
                bytes: g.next() as u32,
            },
            Message::Data {
                recipient,
                data: g.bytes(400),
            },
            Message::ExtendedData {
                recipient,
                kind: g.next() as u32,
                data: g.bytes(400),
            },
            Message::Eof(recipient),
            Message::Close(recipient),
            Message::ChannelSuccess(recipient),
            Message::ChannelFailure(recipient),
        ];
        for kind in [
            OpenKind::Session,
            OpenKind::DirectTcpIp(tcp.clone()),
            OpenKind::ForwardedTcpIp(tcp),
            OpenKind::Other {
                name: "extension@example.com".into(),
                data: g.bytes(200),
            },
        ] {
            messages.push(Message::ChannelOpen {
                sender: g.next() as u32,
                window: g.next() as u32,
                max_packet: g.next() as u32,
                kind,
            });
        }
        for request in requests {
            messages.push(Message::ChannelRequest {
                recipient,
                want_reply: g.coin(),
                request,
            });
        }
        for request in [
            GlobalRequest::TcpIpForward {
                address: g.text(100),
                port: g.next() as u32,
            },
            GlobalRequest::CancelTcpIpForward {
                address: g.text(100),
                port: g.next() as u32,
            },
            GlobalRequest::Other {
                name: "extension@example.com".into(),
                data: g.bytes(200),
            },
        ] {
            messages.push(Message::GlobalRequest {
                want_reply: g.coin(),
                request,
            });
        }
        messages
    }
    /// Read as C strings, a channel of type `session` with a NUL after it
    /// is a session, a terminal that is not UTF-8 is held as long as it
    /// came, and a request named with a space is one this module does not
    /// know. Read as RFC 4251 has them, each is refused. A terminal
    /// request with more modes than RFC 4253's payload holds is written
    /// back whole.
    #[test]
    fn names_and_text_are_read_as_the_strings_say() {
        let string = |bytes: &[u8]| [&(bytes.len() as u32).to_be_bytes()[..], bytes].concat();
        let open = [vec![90], string(b"session\0"), vec![0; 12]].concat();
        let pty = |name: &[u8], terminal: &[u8], modes: &[u8]| {
            [
                vec![98, 0, 0, 0, 0],
                string(name),
                vec![1],
                string(terminal),
                vec![0; 16],
                string(modes),
            ]
            .concat()
        };
        let global = [vec![80], string(b"foo bar"), vec![1]].concat();
        let odd = [
            open,
            pty(b"pty-req", b"xterm\xff", &[0]),
            pty(b"pty-req\0", b"xterm", &[0]),
            global,
        ];
        // A name of one byte that is not UTF-8 holds no more than its
        // bound.
        let short = [vec![80], string(b"\xff"), vec![1]].concat();
        let message = Message::parse_as(&short, Strings::Cstrings).unwrap();
        assert!(message.heap() <= Message::most_heap_of(&short));
        // A command and an environment variable are C strings: one NUL at
        // the end is dropped, one inside is refused.
        let request = |name: &[u8], fields: &[&[u8]]| {
            let mut payload = [vec![98, 0, 0, 0, 0], string(name), vec![1]].concat();
            for field in fields {
                payload.extend(string(field));
            }
            Message::parse_as(&payload, Strings::Cstrings)
        };
        assert!(matches!(
            request(b"exec", &[b"true\0"]),
            Ok(Message::ChannelRequest { request: SessionRequest::Exec(ref command), .. })
                if command == b"true"
        ));
        assert!(request(b"exec", &[b"tru\0e"]).is_err());
        assert!(request(b"env", &[b"LA\0NG", b"C"]).is_err());
        assert!(request(b"env", &[b"LANG", b"C\0.UTF-8"]).is_err());
        for payload in &odd {
            assert!(Message::parse_as(payload, Strings::Rfc4251).is_err());
        }
        let read = odd
            .iter()
            .map(|payload| Message::parse_as(payload, Strings::Cstrings).unwrap())
            .collect::<Vec<_>>();
        assert!(matches!(
            read[0],
            Message::ChannelOpen {
                kind: OpenKind::Session,
                ..
            }
        ));
        assert!(matches!(
            &read[1],
            Message::ChannelRequest {
                request: SessionRequest::Pty { terminal, .. },
                ..
            } if terminal == "xterm?"
        ));
        assert!(matches!(
            read[2],
            Message::ChannelRequest {
                request: SessionRequest::Pty { .. },
                ..
            }
        ));
        assert!(matches!(
            &read[3],
            Message::GlobalRequest {
                request: GlobalRequest::Other { name, .. },
                ..
            } if name == "foo bar"
        ));
        let modes = [[0x80, 0, 0, 0x96, 0].repeat(7000), vec![0]].concat();
        let long = pty(b"pty-req", b"xterm", &modes);
        let message = Message::parse_as(&long, Strings::Cstrings).unwrap();
        assert!(message.to_bytes().is_err());
        assert_eq!(message.read_payload().unwrap(), long);
    }
}

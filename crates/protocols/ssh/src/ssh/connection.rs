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
//! keep spans of their name and of the rest of the payload. The caller owns
//! channels, windows, authorization and process execution. Payloads stay
//! in the caller's input.

use crate::ssh::{
    Boolean, Content, Error, MAX_PAYLOAD, byte, field, fits, fixed, part, put, put_byte, put_field,
    put_string, put_uint32, same, to_end, uint32, whole,
};
use fictionet_codec::error::Flaw;
use fictionet_codec::parse::{Span, byte_at};
use fictionet_pz::byteorder::U32;
use fictionet_pz::{FromBytes, Immutable, IntoBytes, KnownLayout, Unaligned};

/// Extended data type for channel standard error.
pub const STDERR: u32 = 1;
/// For extras: OpenSSH host key announcements, outside RFC 4254.
pub const HOSTKEYS: &str = "hostkeys-00@openssh.com";
/// For extras: OpenSSH host key proofs, outside RFC 4254.
pub const HOSTKEYS_PROVE: &str = "hostkeys-prove-00@openssh.com";

/// Terminal size in character cells and pixels.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct Dimensions {
    /// Width in character columns.
    pub columns: U32,
    /// Height in character rows.
    pub rows: U32,
    /// Width in pixels.
    pub pixel_width: U32,
    /// Height in pixels.
    pub pixel_height: U32,
}

/// Common fields of a global request.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GlobalHead {
    /// Whether the sender requests a reply.
    pub want_reply: Boolean,
}

/// Common fields of a channel open request.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct OpenHead {
    /// Channel identifier allocated by the sender.
    pub sender: U32,
    /// Initial receive window in bytes.
    pub window: U32,
    /// Largest data packet the sender accepts in bytes.
    pub max_packet: U32,
}

/// Common fields of a channel request.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RequestHead {
    /// Whether the sender requests a reply.
    pub want_reply: Boolean,
}

/// Notification of the peer responsible for terminal flow control.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct XonXoff {
    /// Whether the client may perform flow control.
    pub client: Boolean,
}

/// Exit status of the remote process.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct ExitStatus {
    /// Process exit status.
    pub status: U32,
}

/// One encoded terminal mode with an argument (RFC 4254 section 8): an
/// opcode from 1 through 159, then a uint32.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct TerminalMode {
    /// Mode opcode from 1 through 159.
    pub opcode: u8,
    /// Argument interpreted according to the opcode.
    pub value: U32,
}

/// Grants more sending credit on a channel.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct WindowAdjust {
    /// Channel number allocated by the receiver.
    pub recipient: U32,
    /// Number of bytes to add to the send window.
    pub bytes_to_add: U32,
}

/// Body shared by messages naming an existing channel.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct Channel {
    /// Channel number allocated by the receiver.
    pub recipient: U32,
}

/// Successful response allocating a forwarding port.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct ForwardingSuccess {
    /// Port on which forwarding is listening.
    pub port: U32,
}

/// Addresses carried when opening a TCP forwarding channel.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TcpIp {
    /// Target host name or address.
    pub host: Span,
    /// Target TCP port.
    pub port: u32,
    /// Originator host address.
    pub originator: Span,
    /// Originator TCP port.
    pub originator_port: u32,
}

impl TcpIp {
    /// Reads the body at `at`, after the channel type and head.
    ///
    /// # Errors
    ///
    /// The errors of each field.
    pub fn parse(source: &[u8], at: usize) -> Result<(Self, usize), Error> {
        let (host, at) = field(source, at, Content::Binary)?;
        let (port, at) = uint32(source, at)?;
        let (originator, at) = field(source, at, Content::Binary)?;
        let (originator_port, at) = uint32(source, at)?;
        let value = Self {
            host,
            port,
            originator,
            originator_port,
        };
        Ok((value, at))
    }

    /// Writes the body at `at`, its spans read from `input`; the offset
    /// after it.
    ///
    /// # Errors
    ///
    /// The errors of [`Self::parse`], `Shape(Span)`, and `Room`.
    pub fn write(self, input: &[u8], out: &mut [u8], at: usize) -> Result<usize, Error> {
        let at = put_field(input, self.host, out, at, Content::Binary)?;
        let at = put_uint32(out, at, self.port)?;
        let at = put_field(input, self.originator, out, at, Content::Binary)?;
        put_uint32(out, at, self.originator_port)
    }
}

/// Address on which the peer should listen for forwarding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Forward {
    /// Bind address.
    pub address: Span,
    /// Bind port, with zero requesting an allocated port.
    pub port: u32,
}

impl Forward {
    /// Reads the body at `at`, after the request name and head.
    ///
    /// # Errors
    ///
    /// The errors of each field.
    pub fn parse(source: &[u8], at: usize) -> Result<(Self, usize), Error> {
        let (address, at) = field(source, at, Content::Binary)?;
        let (port, at) = uint32(source, at)?;
        Ok((Self { address, port }, at))
    }

    /// Writes the body at `at`, its span read from `input`; the offset
    /// after it.
    ///
    /// # Errors
    ///
    /// The errors of [`Self::parse`], `Shape(Span)`, and `Room`.
    pub fn write(self, input: &[u8], out: &mut [u8], at: usize) -> Result<usize, Error> {
        let at = put_field(input, self.address, out, at, Content::Binary)?;
        put_uint32(out, at, self.port)
    }
}

/// Originator of a forwarded X11 channel.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct X11 {
    /// Originator host address.
    pub originator: Span,
    /// Originator TCP port.
    pub originator_port: u32,
}

impl X11 {
    /// Reads the body at `at`, after the channel type and head.
    ///
    /// # Errors
    ///
    /// The errors of each field.
    pub fn parse(source: &[u8], at: usize) -> Result<(Self, usize), Error> {
        let (originator, at) = field(source, at, Content::Binary)?;
        let (originator_port, at) = uint32(source, at)?;
        let value = Self {
            originator,
            originator_port,
        };
        Ok((value, at))
    }

    /// Writes the body at `at`, its span read from `input`; the offset
    /// after it.
    ///
    /// # Errors
    ///
    /// The errors of [`Self::parse`], `Shape(Span)`, and `Room`.
    pub fn write(self, input: &[u8], out: &mut [u8], at: usize) -> Result<usize, Error> {
        let at = put_field(input, self.originator, out, at, Content::Binary)?;
        put_uint32(out, at, self.originator_port)
    }
}

/// Request to forward X11 connections.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct X11Request {
    /// Whether to forward a single connection only.
    pub single: Boolean,
    /// Authentication protocol name.
    pub protocol: Span,
    /// Hexadecimal authentication cookie.
    pub cookie: Span,
    /// X11 screen number.
    pub screen: u32,
}

impl X11Request {
    /// Reads the body at `at`, after the request name and head.
    ///
    /// # Errors
    ///
    /// The errors of each field.
    pub fn parse(source: &[u8], at: usize) -> Result<(Self, usize), Error> {
        let (single, at) = Boolean::parse(source, at)?;
        let (protocol, at) = field(source, at, Content::Binary)?;
        let (cookie, at) = field(source, at, Content::Binary)?;
        let (screen, at) = uint32(source, at)?;
        let value = Self {
            single,
            protocol,
            cookie,
            screen,
        };
        Ok((value, at))
    }

    /// Writes the body at `at`, its spans read from `input`; the offset
    /// after it.
    ///
    /// # Errors
    ///
    /// The errors of [`Self::parse`], `Shape(Span)`, and `Room`.
    pub fn write(self, input: &[u8], out: &mut [u8], at: usize) -> Result<usize, Error> {
        let at = self.single.write(out, at)?;
        let at = put_field(input, self.protocol, out, at, Content::Binary)?;
        let at = put_field(input, self.cookie, out, at, Content::Binary)?;
        put_uint32(out, at, self.screen)
    }
}

/// Request to set an environment variable for a session.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Env {
    /// Environment variable name.
    pub name: Span,
    /// Value of the variable.
    pub value: Span,
}

impl Env {
    /// Reads the body at `at`, after the request name and head.
    ///
    /// # Errors
    ///
    /// The errors of each field.
    pub fn parse(source: &[u8], at: usize) -> Result<(Self, usize), Error> {
        let (name, at) = field(source, at, Content::Binary)?;
        let (value, at) = field(source, at, Content::Binary)?;
        Ok((Self { name, value }, at))
    }

    /// Writes the body at `at`, its spans read from `input`; the offset
    /// after it.
    ///
    /// # Errors
    ///
    /// The errors of [`Self::parse`], `Shape(Span)`, and `Room`.
    pub fn write(self, input: &[u8], out: &mut [u8], at: usize) -> Result<usize, Error> {
        let at = put_field(input, self.name, out, at, Content::Binary)?;
        put_field(input, self.value, out, at, Content::Binary)
    }
}

/// Request to run a command in a session.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Exec {
    /// Command bytes supplied by the client.
    pub command: Span,
}

impl Exec {
    /// Reads the body at `at`, after the request name and head.
    ///
    /// # Errors
    ///
    /// The errors of the string.
    pub fn parse(source: &[u8], at: usize) -> Result<(Self, usize), Error> {
        let (command, at) = field(source, at, Content::Binary)?;
        Ok((Self { command }, at))
    }

    /// Writes the body at `at`, its span read from `input`; the offset
    /// after it.
    ///
    /// # Errors
    ///
    /// The errors of [`Self::parse`], `Shape(Span)`, and `Room`.
    pub fn write(self, input: &[u8], out: &mut [u8], at: usize) -> Result<usize, Error> {
        put_field(input, self.command, out, at, Content::Binary)
    }
}

/// Request to start a named subsystem.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Subsystem {
    /// Subsystem name.
    pub name: Span,
}

impl Subsystem {
    /// Reads the body at `at`, after the request name and head.
    ///
    /// # Errors
    ///
    /// The errors of a [`Content::Name`] field.
    pub fn parse(source: &[u8], at: usize) -> Result<(Self, usize), Error> {
        let (name, at) = field(source, at, Content::Name)?;
        Ok((Self { name }, at))
    }

    /// Writes the body at `at`, its span read from `input`; the offset
    /// after it.
    ///
    /// # Errors
    ///
    /// The errors of [`Self::parse`], `Shape(Span)`, and `Room`.
    pub fn write(self, input: &[u8], out: &mut [u8], at: usize) -> Result<usize, Error> {
        put_field(input, self.name, out, at, Content::Name)
    }
}

fn signal_byte(index: u32, offset: usize) -> Option<u8> {
    match index {
        0 => byte_at(b"ABRT", offset),
        1 => byte_at(b"ALRM", offset),
        2 => byte_at(b"FPE", offset),
        3 => byte_at(b"HUP", offset),
        4 => byte_at(b"ILL", offset),
        5 => byte_at(b"INT", offset),
        6 => byte_at(b"KILL", offset),
        7 => byte_at(b"PIPE", offset),
        8 => byte_at(b"QUIT", offset),
        9 => byte_at(b"SEGV", offset),
        10 => byte_at(b"TERM", offset),
        11 => byte_at(b"USR1", offset),
        12 => byte_at(b"USR2", offset),
        _ => None,
    }
}

/// Whether standard signal name `index` holds `byte` at `offset`.
fn signal_byte_is(index: u32, offset: usize, byte: u8) -> bool {
    match signal_byte(index, offset) {
        Some(want) => want == byte,
        None => false,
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
                same &= signal_byte_is(index, offset, *byte);
                offset = offset.saturating_add(1);
            }
            found |= same;
            index += 1;
        }
    }
    found
}

/// A signal name field at `at`: a standard name without the SIG prefix,
/// or a name with an extension domain (RFC 4254 section 6.10).
fn signal(source: &[u8], at: usize) -> Result<(Span, usize), Error> {
    let (name, at) = field(source, at, Content::Name)?;
    if !signal_name(part(source, name)?) {
        return Err(Error::Name);
    }
    Ok((name, at))
}

fn put_signal(input: &[u8], name: Span, out: &mut [u8], at: usize) -> Result<usize, Error> {
    let data = part(input, name)?;
    if !signal_name(data) {
        return Err(Error::Name);
    }
    put_string(out, at, data, Content::Name)
}

/// Request to deliver a signal to the remote process.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Signal {
    /// Signal name without the SIG prefix.
    pub name: Span,
}

impl Signal {
    /// Reads the body at `at`, after the request name and head.
    ///
    /// # Errors
    ///
    /// The errors of a [`Content::Name`] field, and `Name` for a name that
    /// is neither standard nor an extension.
    pub fn parse(source: &[u8], at: usize) -> Result<(Self, usize), Error> {
        let (name, at) = signal(source, at)?;
        Ok((Self { name }, at))
    }

    /// Writes the body at `at`, its span read from `input`; the offset
    /// after it.
    ///
    /// # Errors
    ///
    /// The errors of [`Self::parse`], `Shape(Span)`, and `Room`.
    pub fn write(self, input: &[u8], out: &mut [u8], at: usize) -> Result<usize, Error> {
        put_signal(input, self.name, out, at)
    }
}

/// Reports that a signal terminated the remote process.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExitSignal {
    /// Signal that terminated the process.
    pub signal: Span,
    /// Whether the process dumped core.
    pub core_dumped: Boolean,
    /// Diagnostic message.
    pub message: Span,
    /// Language tag for the message.
    pub language: Span,
}

impl ExitSignal {
    /// Reads the body at `at`, after the request name and head.
    ///
    /// # Errors
    ///
    /// The errors of each field.
    pub fn parse(source: &[u8], at: usize) -> Result<(Self, usize), Error> {
        let (signal, at) = signal(source, at)?;
        let (core_dumped, at) = Boolean::parse(source, at)?;
        let (message, at) = field(source, at, Content::Utf8)?;
        let (language, at) = field(source, at, Content::Language)?;
        let value = Self {
            signal,
            core_dumped,
            message,
            language,
        };
        Ok((value, at))
    }

    /// Writes the body at `at`, its spans read from `input`; the offset
    /// after it.
    ///
    /// # Errors
    ///
    /// The errors of [`Self::parse`], `Shape(Span)`, and `Room`.
    pub fn write(self, input: &[u8], out: &mut [u8], at: usize) -> Result<usize, Error> {
        let at = put_signal(input, self.signal, out, at)?;
        let at = self.core_dumped.write(out, at)?;
        let at = put_field(input, self.message, out, at, Content::Utf8)?;
        put_field(input, self.language, out, at, Content::Language)
    }
}

/// Checks encoded terminal modes (RFC 4254 section 8); the offset where
/// they end.
///
/// The modes are [`TerminalMode`]s up to an opcode of 0 or of 160 and
/// above. They end after an opcode of 0, `TTY_OP_END`; octets after it are
/// not read. An opcode of 160 and above stops the parsing, so the octets
/// from it to the end of `data` are part of the modes and they end at the
/// end of `data`.
///
/// # Errors
///
/// `Shape(Cut)` when the modes end inside a mode or before that opcode.
pub fn check_modes(data: &[u8]) -> Result<usize, Error> {
    let mut at = 0usize;
    loop {
        let (opcode, next) = byte(data, at)?;
        if opcode == 0 {
            return Ok(next);
        }
        if opcode >= 160 {
            return Ok(data.len());
        }
        let (_, after) = fixed::<TerminalMode>(data, at)?;
        at = after;
    }
}

/// Request to allocate a pseudo-terminal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pty {
    /// Value of the terminal type environment variable.
    pub terminal: Span,
    /// Initial terminal dimensions.
    pub dimensions: Dimensions,
    /// Encoded terminal modes, as [`check_modes`] reads them.
    pub modes: Span,
}

impl Pty {
    /// Reads the body at `at`, after the request name and head.
    ///
    /// # Errors
    ///
    /// The errors of each field and of [`check_modes`].
    pub fn parse(source: &[u8], at: usize) -> Result<(Self, usize), Error> {
        let (terminal, at) = field(source, at, Content::Binary)?;
        let (dimensions, at) = fixed::<Dimensions>(source, at)?;
        let (modes, at) = field(source, at, Content::Binary)?;
        check_modes(part(source, modes)?)?;
        let value = Self {
            terminal,
            dimensions,
            modes,
        };
        Ok((value, at))
    }

    /// Writes the body at `at`, its spans read from `input`; the offset
    /// after it.
    ///
    /// # Errors
    ///
    /// The errors of [`Self::parse`], `Shape(Span)`, `Shape(Spare)` for
    /// modes with octets after `TTY_OP_END`, and `Room`.
    pub fn write(self, input: &[u8], out: &mut [u8], at: usize) -> Result<usize, Error> {
        let modes = part(input, self.modes)?;
        if check_modes(modes)? != modes.len() {
            return Err(Error::Shape(Flaw::Spare));
        }
        let at = put_field(input, self.terminal, out, at, Content::Binary)?;
        let at = put(out, at, &self.dimensions.pz_write())?;
        put_string(out, at, modes, Content::Binary)
    }
}

// A named request is a name, the fields every request of its message
// carries, then the body the name selects. An unknown name keeps the rest
// of the payload as its body. The whole request is shorter than a payload.

/// The name of a named request at `at`: its octets, its span and the
/// offset after it.
fn named(source: &[u8], at: usize) -> Result<(&[u8], Span, usize), Error> {
    let (name, at) = field(source, at, Content::Name)?;
    Ok((part(source, name)?, name, at))
}

/// `Ok` when a named request from `start` to `end` is shorter than a
/// payload.
const fn named_fits(start: usize, end: usize) -> Result<(), Error> {
    if end - start < MAX_PAYLOAD {
        Ok(())
    } else {
        Err(Error::Length)
    }
}

/// Writes a named request's name and head; the offset after them.
fn put_named(out: &mut [u8], at: usize, name: &[u8], head: &[u8]) -> Result<usize, Error> {
    let at = put_string(out, at, name, Content::Name)?;
    put(out, at, head)
}

/// Writes an unknown request: its name, the head, and the rest of the
/// payload from `input`. A name its message knows is refused.
fn put_other(
    input: &[u8],
    (name, known): (&[u8], bool),
    data: Span,
    head: &[u8],
    out: &mut [u8],
    at: usize,
) -> Result<usize, Error> {
    if known {
        return Err(Error::Shape(Flaw::Tag));
    }
    let at = put_named(out, at, name, head)?;
    put(out, at, part(input, data)?)
}

const TCPIP_FORWARD: &[u8] = b"tcpip-forward";
const CANCEL_TCPIP_FORWARD: &[u8] = b"cancel-tcpip-forward";

/// Operation named by a global request.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GlobalRequest {
    /// Starts listening for forwarded TCP connections.
    TcpIpForward(Forward),
    /// Stops listening for forwarded TCP connections.
    CancelTcpIpForward(Forward),
    /// Name and opaque payload of an unrecognized request.
    Other {
        /// Span of the request's name.
        name: Span,
        /// Span of the rest of the payload.
        data: Span,
    },
}

impl GlobalRequest {
    const fn known(name: &[u8]) -> bool {
        same(name, TCPIP_FORWARD) | same(name, CANCEL_TCPIP_FORWARD)
    }
}

/// Global request with its common fields.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Global {
    /// Fields present for all request names.
    pub head: GlobalHead,
    /// Request selected by the name and its body.
    pub request: GlobalRequest,
}

impl Global {
    /// Reads the body at `at`, after the message number.
    ///
    /// # Errors
    ///
    /// The errors of each field, and `Length` when the request is not
    /// shorter than a payload.
    pub fn parse(source: &[u8], start: usize) -> Result<(Self, usize), Error> {
        let (name, span, at) = named(source, start)?;
        let (want_reply, at) = Boolean::parse(source, at)?;
        let head = GlobalHead { want_reply };
        let (request, at) = if same(name, TCPIP_FORWARD) {
            let (body, at) = Forward::parse(source, at)?;
            (GlobalRequest::TcpIpForward(body), at)
        } else if same(name, CANCEL_TCPIP_FORWARD) {
            let (body, at) = Forward::parse(source, at)?;
            (GlobalRequest::CancelTcpIpForward(body), at)
        } else {
            let (data, at) = to_end(source, at);
            (GlobalRequest::Other { name: span, data }, at)
        };
        named_fits(start, at)?;
        Ok((Self { head, request }, at))
    }

    /// Writes the body at `at`, its spans read from `input`; the offset
    /// after it.
    ///
    /// # Errors
    ///
    /// The errors of [`Self::parse`], `Shape(Tag)` for an `Other` with a
    /// known name, `Shape(Span)`, and `Room`.
    pub fn write(self, input: &[u8], out: &mut [u8], start: usize) -> Result<usize, Error> {
        let head = [self.head.want_reply.value];
        let end = match self.request {
            GlobalRequest::TcpIpForward(body) => {
                let at = put_named(out, start, TCPIP_FORWARD, &head)?;
                body.write(input, out, at)?
            }
            GlobalRequest::CancelTcpIpForward(body) => {
                let at = put_named(out, start, CANCEL_TCPIP_FORWARD, &head)?;
                body.write(input, out, at)?
            }
            GlobalRequest::Other { name, data } => {
                let name = part(input, name)?;
                put_other(
                    input,
                    (name, GlobalRequest::known(name)),
                    data,
                    &head,
                    out,
                    start,
                )?
            }
        };
        named_fits(start, end)?;
        Ok(end)
    }
}

const SESSION: &[u8] = b"session";
const DIRECT_TCPIP: &[u8] = b"direct-tcpip";
const FORWARDED_TCPIP: &[u8] = b"forwarded-tcpip";
const X11_CHANNEL: &[u8] = b"x11";

/// The transport or session carried by a new channel.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OpenKind {
    /// Interactive session or command channel.
    Session,
    /// Opens a direct connection to a TCP destination.
    DirectTcpIp(TcpIp),
    /// Carries a connection accepted on a forwarded TCP port.
    ForwardedTcpIp(TcpIp),
    /// Carries forwarded X11 traffic.
    X11(X11),
    /// Name and opaque payload of an unrecognized channel type.
    Other {
        /// Span of the channel type's name.
        name: Span,
        /// Span of the rest of the payload.
        data: Span,
    },
}

impl OpenKind {
    const fn known(name: &[u8]) -> bool {
        same(name, SESSION)
            | same(name, DIRECT_TCPIP)
            | same(name, FORWARDED_TCPIP)
            | same(name, X11_CHANNEL)
    }

    fn parse(source: &[u8], name: &[u8], span: Span, at: usize) -> Result<(Self, usize), Error> {
        if same(name, SESSION) {
            Ok((Self::Session, at))
        } else if same(name, DIRECT_TCPIP) {
            let (body, at) = TcpIp::parse(source, at)?;
            Ok((Self::DirectTcpIp(body), at))
        } else if same(name, FORWARDED_TCPIP) {
            let (body, at) = TcpIp::parse(source, at)?;
            Ok((Self::ForwardedTcpIp(body), at))
        } else if same(name, X11_CHANNEL) {
            let (body, at) = X11::parse(source, at)?;
            Ok((Self::X11(body), at))
        } else {
            let (data, at) = to_end(source, at);
            Ok((Self::Other { name: span, data }, at))
        }
    }

    fn write(self, input: &[u8], head: &[u8], out: &mut [u8], at: usize) -> Result<usize, Error> {
        match self {
            Self::Session => put_named(out, at, SESSION, head),
            Self::DirectTcpIp(body) => {
                let at = put_named(out, at, DIRECT_TCPIP, head)?;
                body.write(input, out, at)
            }
            Self::ForwardedTcpIp(body) => {
                let at = put_named(out, at, FORWARDED_TCPIP, head)?;
                body.write(input, out, at)
            }
            Self::X11(body) => {
                let at = put_named(out, at, X11_CHANNEL, head)?;
                body.write(input, out, at)
            }
            Self::Other { name, data } => {
                let name = part(input, name)?;
                put_other(input, (name, Self::known(name)), data, head, out, at)
            }
        }
    }
}

/// Request to open a channel with its common fields.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChannelOpen {
    /// Fields present for all channel types.
    pub head: OpenHead,
    /// Channel type selected by the name and its body.
    pub request: OpenKind,
}

impl ChannelOpen {
    /// Reads the body at `start`, after the message number.
    ///
    /// # Errors
    ///
    /// The errors of each field, and `Length` when the request is not
    /// shorter than a payload.
    pub fn parse(source: &[u8], start: usize) -> Result<(Self, usize), Error> {
        let (name, span, at) = named(source, start)?;
        let (head, at) = fixed::<OpenHead>(source, at)?;
        let (request, at) = OpenKind::parse(source, name, span, at)?;
        named_fits(start, at)?;
        Ok((Self { head, request }, at))
    }

    /// Writes the body at `start`, its spans read from `input`; the offset
    /// after it.
    ///
    /// # Errors
    ///
    /// The errors of [`Self::parse`], `Shape(Tag)` for an `Other` with a
    /// known name, `Shape(Span)`, and `Room`.
    pub fn write(self, input: &[u8], out: &mut [u8], start: usize) -> Result<usize, Error> {
        let end = self
            .request
            .write(input, &self.head.pz_write(), out, start)?;
        named_fits(start, end)?;
        Ok(end)
    }
}

const PTY_REQ: &[u8] = b"pty-req";
const SHELL: &[u8] = b"shell";
const EXEC: &[u8] = b"exec";
const ENV: &[u8] = b"env";
const SUBSYSTEM: &[u8] = b"subsystem";
const X11_REQ: &[u8] = b"x11-req";
const WINDOW_CHANGE: &[u8] = b"window-change";
const SIGNAL: &[u8] = b"signal";
const XON_XOFF: &[u8] = b"xon-xoff";
const EXIT_STATUS: &[u8] = b"exit-status";
const EXIT_SIGNAL: &[u8] = b"exit-signal";

/// Operation named by a session request.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SessionRequest {
    /// Allocates a pseudo-terminal.
    Pty(Pty),
    /// Starts an interactive shell.
    Shell,
    /// Runs a command.
    Exec(Exec),
    /// Sets an environment variable.
    Env(Env),
    /// Starts a named subsystem.
    Subsystem(Subsystem),
    /// Requests X11 forwarding.
    X11(X11Request),
    /// Reports a terminal resize.
    WindowChange(Dimensions),
    /// Delivers a signal to a process.
    Signal(Signal),
    /// Reports terminal flow-control capability.
    XonXoff(XonXoff),
    /// Reports a process exit status.
    ExitStatus(ExitStatus),
    /// Reports termination by a signal.
    ExitSignal(ExitSignal),
    /// Name and opaque payload of an unrecognized request.
    Other {
        /// Span of the request's name.
        name: Span,
        /// Span of the rest of the payload.
        data: Span,
    },
}

impl SessionRequest {
    const fn known(name: &[u8]) -> bool {
        same(name, PTY_REQ)
            | same(name, SHELL)
            | same(name, EXEC)
            | same(name, ENV)
            | same(name, SUBSYSTEM)
            | same(name, X11_REQ)
            | Self::notification_name(name)
    }

    /// Whether `name` names a notification, which asks for no reply (RFC
    /// 4254 sections 6.7 through 6.10).
    const fn notification_name(name: &[u8]) -> bool {
        same(name, WINDOW_CHANGE)
            | same(name, SIGNAL)
            | same(name, XON_XOFF)
            | same(name, EXIT_STATUS)
            | same(name, EXIT_SIGNAL)
    }

    /// Whether the request is a notification, which asks for no reply (RFC
    /// 4254 sections 6.7 through 6.10).
    #[must_use]
    pub const fn notification(self) -> bool {
        matches!(
            self,
            Self::WindowChange(_)
                | Self::Signal(_)
                | Self::XonXoff(_)
                | Self::ExitStatus(_)
                | Self::ExitSignal(_)
        )
    }

    fn parse(source: &[u8], name: &[u8], span: Span, at: usize) -> Result<(Self, usize), Error> {
        if same(name, PTY_REQ) {
            let (body, at) = Pty::parse(source, at)?;
            Ok((Self::Pty(body), at))
        } else if same(name, SHELL) {
            Ok((Self::Shell, at))
        } else if same(name, EXEC) {
            let (body, at) = Exec::parse(source, at)?;
            Ok((Self::Exec(body), at))
        } else if same(name, ENV) {
            let (body, at) = Env::parse(source, at)?;
            Ok((Self::Env(body), at))
        } else if same(name, SUBSYSTEM) {
            let (body, at) = Subsystem::parse(source, at)?;
            Ok((Self::Subsystem(body), at))
        } else if same(name, X11_REQ) {
            let (body, at) = X11Request::parse(source, at)?;
            Ok((Self::X11(body), at))
        } else if Self::notification_name(name) {
            Self::parse_notification(source, name, at)
        } else {
            let (data, at) = to_end(source, at);
            Ok((Self::Other { name: span, data }, at))
        }
    }

    /// The notifications; `name` is one of their names.
    fn parse_notification(source: &[u8], name: &[u8], at: usize) -> Result<(Self, usize), Error> {
        if same(name, WINDOW_CHANGE) {
            let (body, at) = fixed::<Dimensions>(source, at)?;
            Ok((Self::WindowChange(body), at))
        } else if same(name, SIGNAL) {
            let (body, at) = Signal::parse(source, at)?;
            Ok((Self::Signal(body), at))
        } else if same(name, XON_XOFF) {
            let (client, at) = Boolean::parse(source, at)?;
            Ok((Self::XonXoff(XonXoff { client }), at))
        } else if same(name, EXIT_STATUS) {
            let (body, at) = fixed::<ExitStatus>(source, at)?;
            Ok((Self::ExitStatus(body), at))
        } else {
            let (body, at) = ExitSignal::parse(source, at)?;
            Ok((Self::ExitSignal(body), at))
        }
    }

    fn write(self, input: &[u8], head: &[u8], out: &mut [u8], at: usize) -> Result<usize, Error> {
        match self {
            Self::Pty(body) => {
                let at = put_named(out, at, PTY_REQ, head)?;
                body.write(input, out, at)
            }
            Self::Shell => put_named(out, at, SHELL, head),
            Self::Exec(body) => {
                let at = put_named(out, at, EXEC, head)?;
                body.write(input, out, at)
            }
            Self::Env(body) => {
                let at = put_named(out, at, ENV, head)?;
                body.write(input, out, at)
            }
            Self::Subsystem(body) => {
                let at = put_named(out, at, SUBSYSTEM, head)?;
                body.write(input, out, at)
            }
            Self::X11(body) => {
                let at = put_named(out, at, X11_REQ, head)?;
                body.write(input, out, at)
            }
            Self::Other { name, data } => {
                let name = part(input, name)?;
                put_other(input, (name, Self::known(name)), data, head, out, at)
            }
            notification => notification.write_notification(input, head, out, at),
        }
    }

    fn write_notification(
        self,
        input: &[u8],
        head: &[u8],
        out: &mut [u8],
        at: usize,
    ) -> Result<usize, Error> {
        match self {
            Self::WindowChange(body) => {
                let at = put_named(out, at, WINDOW_CHANGE, head)?;
                put(out, at, &body.pz_write())
            }
            Self::Signal(body) => {
                let at = put_named(out, at, SIGNAL, head)?;
                body.write(input, out, at)
            }
            Self::XonXoff(body) => {
                let at = put_named(out, at, XON_XOFF, head)?;
                body.client.write(out, at)
            }
            Self::ExitStatus(body) => {
                let at = put_named(out, at, EXIT_STATUS, head)?;
                put(out, at, &body.pz_write())
            }
            Self::ExitSignal(body) => {
                let at = put_named(out, at, EXIT_SIGNAL, head)?;
                body.write(input, out, at)
            }
            _ => Err(Error::Shape(Flaw::Tag)),
        }
    }
}

/// Channel request with its common reply flag.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Request {
    /// Fields present for all request names.
    pub head: RequestHead,
    /// Request selected by the name and its body.
    pub request: SessionRequest,
}

impl Request {
    /// Reads the request at `start`.
    ///
    /// # Errors
    ///
    /// The errors of each field, and `Length` when the request is not
    /// shorter than a payload.
    pub fn parse(source: &[u8], start: usize) -> Result<(Self, usize), Error> {
        let (name, span, at) = named(source, start)?;
        let (want_reply, at) = Boolean::parse(source, at)?;
        let head = RequestHead { want_reply };
        let (request, at) = SessionRequest::parse(source, name, span, at)?;
        named_fits(start, at)?;
        Ok((Self { head, request }, at))
    }

    /// Writes the request at `start`, its spans read from `input`; the
    /// offset after it.
    ///
    /// # Errors
    ///
    /// The errors of [`Self::parse`], `Shape(Tag)` for an `Other` with a
    /// known name, `Shape(Span)`, and `Room`.
    pub fn write(self, input: &[u8], out: &mut [u8], start: usize) -> Result<usize, Error> {
        let end = self
            .request
            .write(input, &[self.head.want_reply.value], out, start)?;
        named_fits(start, end)?;
        Ok(end)
    }
}

/// Named request directed to an existing channel.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChannelRequest {
    /// Channel number allocated by the receiver.
    pub recipient: u32,
    /// Request name, common fields, and operation-specific body.
    pub request: Request,
}

impl ChannelRequest {
    /// `Reserved` when a notification asks for a reply.
    const fn check(request: Request) -> Result<(), Error> {
        if request.head.want_reply.is_true() & request.request.notification() {
            return Err(Error::Reserved);
        }
        Ok(())
    }

    /// Reads the body at `at`, after the message number.
    ///
    /// # Errors
    ///
    /// The errors of each field, `Length` when the message is longer than a
    /// payload, and `Reserved` when a notification asks for a reply.
    pub fn parse(source: &[u8], at: usize) -> Result<(Self, usize), Error> {
        let (recipient, start) = uint32(source, at)?;
        let (request, end) = Request::parse(source, start)?;
        fits((end - start).saturating_add(5))?;
        Self::check(request)?;
        Ok((Self { recipient, request }, end))
    }

    /// Writes the body at `at`, its spans read from `input`; the offset
    /// after it.
    ///
    /// # Errors
    ///
    /// The errors of [`Self::parse`], `Shape(Span)`, and `Room`.
    pub fn write(self, input: &[u8], out: &mut [u8], at: usize) -> Result<usize, Error> {
        Self::check(self.request)?;
        let start = put_uint32(out, at, self.recipient)?;
        let end = self.request.write(input, out, start)?;
        fits((end - start).saturating_add(5))?;
        Ok(end)
    }
}

/// Accepts a request to open a channel.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChannelOpenConfirmation {
    /// Channel number allocated by the requester.
    pub recipient: u32,
    /// The receiver's channel, window and largest packet, laid out as in
    /// the request.
    pub head: OpenHead,
    /// Additional channel-type data: the rest of the payload.
    pub data: Span,
}

impl ChannelOpenConfirmation {
    /// Reads the body at `at`, after the message number.
    ///
    /// # Errors
    ///
    /// The errors of each field, and `Length` when the message is longer
    /// than a payload.
    pub fn parse(source: &[u8], at: usize) -> Result<(Self, usize), Error> {
        let (recipient, at) = uint32(source, at)?;
        let (head, at) = fixed::<OpenHead>(source, at)?;
        let (data, at) = to_end(source, at);
        fits(data.len().saturating_add(17))?;
        let value = Self {
            recipient,
            head,
            data,
        };
        Ok((value, at))
    }

    /// Writes the body at `at`, its span read from `input`; the offset
    /// after it.
    ///
    /// # Errors
    ///
    /// The errors of [`Self::parse`], `Shape(Span)`, and `Room`.
    pub fn write(self, input: &[u8], out: &mut [u8], at: usize) -> Result<usize, Error> {
        fits(self.data.len().saturating_add(17))?;
        let at = put_uint32(out, at, self.recipient)?;
        let at = put(out, at, &self.head.pz_write())?;
        put(out, at, part(input, self.data)?)
    }
}

/// Refuses a request to open a channel.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChannelOpenFailure {
    /// Channel number allocated by the requester.
    pub recipient: u32,
    /// Reason code for refusing the channel.
    pub reason: u32,
    /// Human-readable diagnostic text.
    pub description: Span,
    /// Language tag for the description.
    pub language: Span,
}

impl ChannelOpenFailure {
    /// Reads the body at `at`, after the message number.
    ///
    /// # Errors
    ///
    /// The errors of each field, and `Length` when the message is longer
    /// than a payload.
    pub fn parse(source: &[u8], at: usize) -> Result<(Self, usize), Error> {
        let (recipient, at) = uint32(source, at)?;
        let (reason, at) = uint32(source, at)?;
        let (description, at) = field(source, at, Content::Utf8)?;
        let (language, at) = field(source, at, Content::Language)?;
        let value = Self {
            recipient,
            reason,
            description,
            language,
        };
        value.fits()?;
        Ok((value, at))
    }

    const fn fits(self) -> Result<(), Error> {
        fits(
            self.description
                .len()
                .saturating_add(self.language.len())
                .saturating_add(17),
        )
    }

    /// Writes the body at `at`, its spans read from `input`; the offset
    /// after it.
    ///
    /// # Errors
    ///
    /// The errors of [`Self::parse`], `Shape(Span)`, and `Room`.
    pub fn write(self, input: &[u8], out: &mut [u8], at: usize) -> Result<usize, Error> {
        self.fits()?;
        let at = put_uint32(out, at, self.recipient)?;
        let at = put_uint32(out, at, self.reason)?;
        let at = put_field(input, self.description, out, at, Content::Utf8)?;
        put_field(input, self.language, out, at, Content::Language)
    }
}

/// Payload carried on a channel.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Data {
    /// Channel number allocated by the receiver.
    pub recipient: u32,
    /// Payload bytes.
    pub data: Span,
}

impl Data {
    /// Reads the body at `at`, after the message number.
    ///
    /// # Errors
    ///
    /// The errors of each field, and `Length` when the message is longer
    /// than a payload.
    pub fn parse(source: &[u8], at: usize) -> Result<(Self, usize), Error> {
        let (recipient, at) = uint32(source, at)?;
        let (data, at) = field(source, at, Content::Binary)?;
        fits(data.len().saturating_add(9))?;
        Ok((Self { recipient, data }, at))
    }

    /// Writes the body at `at`, its span read from `input`; the offset
    /// after it.
    ///
    /// # Errors
    ///
    /// The errors of [`Self::parse`], `Shape(Span)`, and `Room`.
    pub fn write(self, input: &[u8], out: &mut [u8], at: usize) -> Result<usize, Error> {
        fits(self.data.len().saturating_add(9))?;
        let at = put_uint32(out, at, self.recipient)?;
        put_field(input, self.data, out, at, Content::Binary)
    }
}

/// Typed supplemental payload carried on a channel.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExtendedData {
    /// Channel number allocated by the receiver.
    pub recipient: u32,
    /// Type of extended data, such as standard error.
    pub kind: u32,
    /// Supplemental bytes.
    pub data: Span,
}

impl ExtendedData {
    /// Reads the body at `at`, after the message number.
    ///
    /// # Errors
    ///
    /// The errors of each field, and `Length` when the message is longer
    /// than a payload.
    pub fn parse(source: &[u8], at: usize) -> Result<(Self, usize), Error> {
        let (recipient, at) = uint32(source, at)?;
        let (kind, at) = uint32(source, at)?;
        let (data, at) = field(source, at, Content::Binary)?;
        fits(data.len().saturating_add(13))?;
        let value = Self {
            recipient,
            kind,
            data,
        };
        Ok((value, at))
    }

    /// Writes the body at `at`, its span read from `input`; the offset
    /// after it.
    ///
    /// # Errors
    ///
    /// The errors of [`Self::parse`], `Shape(Span)`, and `Room`.
    pub fn write(self, input: &[u8], out: &mut [u8], at: usize) -> Result<usize, Error> {
        fits(self.data.len().saturating_add(13))?;
        let at = put_uint32(out, at, self.recipient)?;
        let at = put_uint32(out, at, self.kind)?;
        put_field(input, self.data, out, at, Content::Binary)
    }
}

/// Successful response to a global request.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Success {
    /// Opaque data whose format depends on the request: the rest of the
    /// payload.
    pub data: Span,
}

impl Success {
    /// Reads the body at `at`, after the message number: the rest of
    /// `source`.
    ///
    /// # Errors
    ///
    /// `Length` when the message is longer than a payload.
    pub const fn parse(source: &[u8], at: usize) -> Result<(Self, usize), Error> {
        let (data, at) = to_end(source, at);
        match fits(data.len().saturating_add(1)) {
            Ok(()) => Ok((Self { data }, at)),
            Err(error) => Err(error),
        }
    }

    /// Writes the body at `at`, its span read from `input`; the offset
    /// after it.
    ///
    /// # Errors
    ///
    /// The errors of [`Self::parse`], `Shape(Span)`, and `Room`.
    pub fn write(self, input: &[u8], out: &mut [u8], at: usize) -> Result<usize, Error> {
        fits(self.data.len().saturating_add(1))?;
        put(out, at, part(input, self.data)?)
    }
}

/// Message bodies for the SSH connection protocol.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Message {
    /// Asks the peer for an operation outside any channel.
    GlobalRequest(Global),
    /// Reports success of a global request.
    RequestSuccess(Success),
    /// Reports failure of a global request.
    RequestFailure,
    /// Requests a new channel.
    ChannelOpen(ChannelOpen),
    /// Confirms that a channel was opened.
    ChannelOpenConfirmation(ChannelOpenConfirmation),
    /// Declines to open a channel.
    ChannelOpenFailure(ChannelOpenFailure),
    /// Increases the peer's send window.
    WindowAdjust(WindowAdjust),
    /// Carries ordinary channel data.
    Data(Data),
    /// Carries typed supplemental channel data.
    ExtendedData(ExtendedData),
    /// Ends transmission from the sender on a channel.
    Eof(Channel),
    /// Closes a channel.
    Close(Channel),
    /// Asks for a channel-specific operation.
    ChannelRequest(ChannelRequest),
    /// Reports success of a channel request.
    ChannelSuccess(Channel),
    /// Reports failure of a channel request.
    ChannelFailure(Channel),
}

impl Message {
    /// Reads the message that makes up a payload; the message and the
    /// offset after it, the end of the payload.
    ///
    /// # Errors
    ///
    /// `Shape(Cut)` for an empty payload, `Shape(Tag)` for a number with no
    /// message here, the errors of the message's body, and `Shape(Spare)`
    /// when octets follow a message whose format lists every field.
    pub fn parse(source: &[u8]) -> Result<(Self, usize), Error> {
        let (message, at) = Self::read(source)?;
        let at = whole(source, at)?;
        Ok((message, at))
    }

    /// Reads the message at the start of `source`; the message and the
    /// offset after it.
    fn read(source: &[u8]) -> Result<(Self, usize), Error> {
        let (number, at) = byte(source, 0)?;
        match number {
            80 => {
                let (body, at) = Global::parse(source, at)?;
                Ok((Self::GlobalRequest(body), at))
            }
            81 => {
                let (body, at) = Success::parse(source, at)?;
                Ok((Self::RequestSuccess(body), at))
            }
            82 => Ok((Self::RequestFailure, at)),
            90 => {
                let (body, at) = ChannelOpen::parse(source, at)?;
                Ok((Self::ChannelOpen(body), at))
            }
            91 => {
                let (body, at) = ChannelOpenConfirmation::parse(source, at)?;
                Ok((Self::ChannelOpenConfirmation(body), at))
            }
            92 => {
                let (body, at) = ChannelOpenFailure::parse(source, at)?;
                Ok((Self::ChannelOpenFailure(body), at))
            }
            93 => {
                let (body, at) = fixed::<WindowAdjust>(source, at)?;
                Ok((Self::WindowAdjust(body), at))
            }
            94 => {
                let (body, at) = Data::parse(source, at)?;
                Ok((Self::Data(body), at))
            }
            95 => {
                let (body, at) = ExtendedData::parse(source, at)?;
                Ok((Self::ExtendedData(body), at))
            }
            96..=100 => Self::channel(source, number, at),
            _ => Err(Error::Shape(Flaw::Tag)),
        }
    }

    /// The messages from 96 through 100: a [`Channel`] body, or the request.
    fn channel(source: &[u8], number: u8, at: usize) -> Result<(Self, usize), Error> {
        if number == 98 {
            let (body, at) = ChannelRequest::parse(source, at)?;
            return Ok((Self::ChannelRequest(body), at));
        }
        let (body, at) = fixed::<Channel>(source, at)?;
        let message = match number {
            96 => Self::Eof(body),
            97 => Self::Close(body),
            99 => Self::ChannelSuccess(body),
            _ => Self::ChannelFailure(body),
        };
        Ok((message, at))
    }

    /// The message number.
    #[must_use]
    pub const fn number(self) -> u8 {
        match self {
            Self::GlobalRequest(_) => 80,
            Self::RequestSuccess(_) => 81,
            Self::RequestFailure => 82,
            Self::ChannelOpen(_) => 90,
            Self::ChannelOpenConfirmation(_) => 91,
            Self::ChannelOpenFailure(_) => 92,
            Self::WindowAdjust(_) => 93,
            Self::Data(_) => 94,
            Self::ExtendedData(_) => 95,
            Self::Eof(_) => 96,
            Self::Close(_) => 97,
            Self::ChannelRequest(_) => 98,
            Self::ChannelSuccess(_) => 99,
            Self::ChannelFailure(_) => 100,
        }
    }

    /// Writes the message, its number first, at `at`, its spans read from
    /// `input`; the offset after it.
    ///
    /// # Errors
    ///
    /// The errors of the body's `write`, and `Room`.
    pub fn write(self, input: &[u8], out: &mut [u8], at: usize) -> Result<usize, Error> {
        let at = put_byte(out, at, self.number())?;
        match self {
            Self::GlobalRequest(body) => body.write(input, out, at),
            Self::RequestSuccess(body) => body.write(input, out, at),
            Self::RequestFailure => Ok(at),
            Self::ChannelOpen(body) => body.write(input, out, at),
            Self::ChannelOpenConfirmation(body) => body.write(input, out, at),
            Self::ChannelOpenFailure(body) => body.write(input, out, at),
            Self::WindowAdjust(body) => put(out, at, &body.pz_write()),
            Self::Data(body) => body.write(input, out, at),
            Self::ExtendedData(body) => body.write(input, out, at),
            Self::Eof(body)
            | Self::Close(body)
            | Self::ChannelSuccess(body)
            | Self::ChannelFailure(body) => put(out, at, &body.pz_write()),
            Self::ChannelRequest(body) => body.write(input, out, at),
        }
    }
}

#[cfg(test)]
mod tests {
    const SIGNALS: [&[u8]; 13] = [
        b"ABRT", b"ALRM", b"FPE", b"HUP", b"ILL", b"INT", b"KILL", b"PIPE", b"QUIT", b"SEGV",
        b"TERM", b"USR1", b"USR2",
    ];

    use super::*;
    use crate::ssh::tests::{reads_back, string, written};
    use Boolean;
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
                let output = output.into_inner();
                assert_eq!(Message::parse(&output)?, ($message, output.len()));
            }};
        }
        for (message, source) in messages() {
            let wire = written(|out, at| message.write(&source, out, at));
            match message {
                Message::GlobalRequest(_) => agreement!(connect::GlobalRequest<'_>, wire, message),
                Message::RequestSuccess(value) if value.data.is_empty() => {
                    agreement!(connect::RequestSuccess, wire, message);
                }
                Message::RequestSuccess(_) => agreement!(connect::ForwardingSuccess, wire, message),
                Message::RequestFailure => agreement!(connect::RequestFailure, wire, message),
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
        crate::ssh::tests::field(source, 4, data)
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
        messages.push((Message::RequestFailure, vec![]));
    }

    fn open_head(id: u32) -> OpenHead {
        OpenHead {
            sender: U32::new(id),
            window: U32::new(id),
            max_packet: U32::new(id),
        }
    }

    fn open_messages(messages: &mut Vec<(Message, Vec<u8>)>, id: u32) {
        for name in ["session", "direct-tcpip", "forwarded-tcpip", "x11"] {
            let mut source = vec![0; 17 + name.len()];
            let kind = if name == "session" {
                OpenKind::Session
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
                    head: open_head(id),
                    request: kind,
                }),
                source,
            ));
        }
        messages.push((
            Message::ChannelOpenConfirmation(ChannelOpenConfirmation {
                recipient: id,
                head: open_head(id),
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
                recipient: U32::new(id),
                bytes_to_add: U32::new(id),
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
        let channel = Channel {
            recipient: U32::new(id),
        };
        messages.extend([
            (Message::Eof(channel), vec![]),
            (Message::Close(channel), vec![]),
            (Message::ChannelSuccess(channel), vec![]),
            (Message::ChannelFailure(channel), vec![]),
        ]);
    }

    fn session_request(
        name: &str,
        id: u32,
        (text, flag): (&[u8], u8),
        source: &mut Vec<u8>,
    ) -> SessionRequest {
        let dimensions = Dimensions {
            columns: U32::new(id),
            rows: U32::new(id),
            pixel_width: U32::new(id),
            pixel_height: U32::new(id),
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
                SessionRequest::X11(X11Request {
                    single: Boolean { value: flag },
                    protocol,
                    cookie,
                    screen: id,
                })
            }
            "shell" => SessionRequest::Shell,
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
            "xon-xoff" => SessionRequest::XonXoff(XonXoff {
                client: Boolean { value: flag },
            }),
            "exit-status" => SessionRequest::ExitStatus(ExitStatus {
                status: U32::new(id),
            }),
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

    const SESSION_REQUESTS: [&str; 11] = [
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
    ];

    fn session_messages(messages: &mut Vec<(Message, Vec<u8>)>, id: u32, text: &[u8], flag: u8) {
        for name in SESSION_REQUESTS {
            let mut source = vec![0; 10 + name.len()];
            let request = session_request(name, id, (text, flag), &mut source);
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
    fn connection_messages_read_back_and_bounded_ones_refuse_every_cut() {
        for (message, source) in messages() {
            let wire = written(|out, at| message.write(&source, out, at));
            let bounded = !matches!(
                message,
                Message::RequestSuccess(_) | Message::ChannelOpenConfirmation(_)
            );
            reads_back(Message::parse, &wire, &message, bounded);
        }
    }

    #[test]
    fn unknown_names_are_spans_and_known_prefixes_are_not_misclassified() {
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
            let (found, end) = Request::parse(&wire, 0).expect("an unknown request reads");
            assert_eq!(end, wire.len());
            assert_eq!(found.head.want_reply, Boolean { value: 1 });
            assert_eq!(
                found.request,
                SessionRequest::Other {
                    name: Span {
                        start: 4,
                        end: 4 + name.len()
                    },
                    data: Span {
                        start: body_at,
                        end: wire.len()
                    },
                },
                "an extended name stays unknown and keeps the rest"
            );
            assert_eq!(written(|out, at| found.write(&wire, out, at)), wire);
        }
        let mut wire = string(b"shell");
        wire.push(0);
        let known = Request {
            head: RequestHead {
                want_reply: Boolean { value: 0 },
            },
            request: SessionRequest::Other {
                name: Span { start: 4, end: 9 },
                data: Span { start: 10, end: 10 },
            },
        };
        assert_eq!(
            known.write(&wire, &mut [0; 64], 0),
            Err(Error::Shape(Flaw::Tag))
        );
    }

    #[test]
    fn signal_names_are_standard_or_have_an_extension_domain() {
        for name in SIGNALS
            .iter()
            .copied()
            .chain([&b"TERM@host"[..], b"custom@domain"])
        {
            assert!(Signal::parse(&string(name), 0).is_ok());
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
            assert!(Signal::parse(&string(name), 0).is_err());
            let span = Span {
                start: 0,
                end: name.len(),
            };
            assert!(Signal { name: span }.write(name, &mut [0; 64], 0).is_err());
        }
    }

    #[test]
    fn signal_validation_requires_one_complete_domain() {
        for local in [b"custom".as_slice(), b"TERM"] {
            for domain in [b"host".as_slice(), b"a.example"] {
                let mut name = local.to_vec();
                name.push(b'@');
                name.extend_from_slice(domain);
                assert!(signal_name(&name));
                assert!(Signal::parse(&string(&name), 0).is_ok());
                for extra in [b"@".as_slice(), b"@other"] {
                    let mut invalid = name.clone();
                    invalid.extend_from_slice(extra);
                    assert!(!signal_name(&invalid));
                    assert!(Signal::parse(&string(&invalid), 0).is_err());
                }
            }
            let mut missing = local.to_vec();
            missing.push(b'@');
            assert!(!signal_name(&missing));
        }
    }

    #[test]
    fn terminal_modes_require_complete_arguments_and_a_stop() {
        for opcode in [0u8, 160, 255] {
            let mut data = vec![53];
            data.extend_from_slice(&u32::MAX.to_be_bytes());
            data.extend_from_slice(&[opcode, 99, 1]);
            let end = if opcode == 0 { 6 } else { data.len() };
            assert_eq!(check_modes(&data), Ok(end));
        }
        for data in [&b""[..], &[53], &[53, 1, 2, 3], &[53, 1, 2, 3, 4]] {
            assert_eq!(check_modes(data), Err(Error::Shape(Flaw::Cut)));
        }
    }

    /// RFC 4254 section 8: "The stream is terminated by opcode `TTY_OP_END`
    /// (0x00)", so a pty request is not written with octets after it; after
    /// an opcode of 160 and above the octets are not parsed and may follow.
    #[test]
    fn pty_modes_are_written_only_up_to_their_end() {
        for (settings, sendable) in [
            (&[0u8][..], true),
            (&[0, 99][..], false),
            (&[53, 0, 0, 0, 1, 0][..], true),
            (&[53, 0, 0, 0, 1, 0, 7][..], false),
            (&[160, 1, 2][..], true),
        ] {
            let mut source = Vec::new();
            let terminal = field(&mut source, b"vt100");
            let modes = field(&mut source, settings);
            let pty = Pty {
                terminal,
                dimensions: Dimensions {
                    columns: U32::new(80),
                    rows: U32::new(24),
                    pixel_width: U32::new(0),
                    pixel_height: U32::new(0),
                },
                modes,
            };
            let written = pty.write(&source, &mut [0; 64], 0);
            if sendable {
                assert!(written.is_ok());
            } else {
                assert_eq!(written, Err(Error::Shape(Flaw::Spare)));
            }
        }
    }

    #[test]
    fn notification_requests_refuse_reply_flags() {
        for (message, source) in messages() {
            let Message::ChannelRequest(mut request) = message else {
                continue;
            };
            if !request.request.request.notification() {
                continue;
            }
            let mut wire = written(|out, at| message.write(&source, out, at));
            let name_len = u32::from_be_bytes([wire[5], wire[6], wire[7], wire[8]]) as usize;
            wire[9 + name_len] = 1;
            assert_eq!(Message::parse(&wire), Err(Error::Reserved));
            request.request.head.want_reply.value = 1;
            assert_eq!(
                Message::ChannelRequest(request).write(&source, &mut [0; 256], 0),
                Err(Error::Reserved)
            );
        }
    }

    #[test]
    fn data_limit_counts_headers_and_extended_codes_are_preserved() -> Result<(), Error> {
        for kind in [0, STDERR, 33, u32::MAX] {
            let mut source = vec![0; 13];
            source.resize(MAX_PAYLOAD, 0x80);
            let data = ExtendedData {
                recipient: 19,
                kind,
                data: Span {
                    start: 13,
                    end: source.len(),
                },
            };
            let wire = written(|out, at| Message::ExtendedData(data).write(&source, out, at));
            assert_eq!(
                Message::parse(&wire)?,
                (Message::ExtendedData(data), wire.len())
            );
            source.push(0);
            let larger = ExtendedData {
                data: Span {
                    start: 13,
                    end: source.len(),
                },
                ..data
            };
            assert_eq!(
                Message::ExtendedData(larger).write(&source, &mut vec![0; 2 * MAX_PAYLOAD], 0),
                Err(Error::Length)
            );
        }
        Ok(())
    }

    #[test]
    fn named_size_limits_include_names_headers_and_channel_numbers() {
        for prefix in [b"exec".as_slice(), b"unknown"] {
            for extra in [0usize, 1] {
                let size = MAX_PAYLOAD - 10 - prefix.len();
                let mut wire = vec![98, 0, 0, 0, 1];
                wire.extend_from_slice(&string(prefix));
                wire.push(0);
                let overhead = if prefix == b"exec" { 4 } else { 0 };
                let len = size - overhead + extra;
                if overhead > 0 {
                    wire.extend_from_slice(
                        &(u32::try_from(len).expect("test packet length fits u32")).to_be_bytes(),
                    );
                }
                wire.resize(wire.len() + len, 0);
                assert_eq!(
                    Message::parse(&wire).is_ok(),
                    extra == 0,
                    "the whole channel request fits the transport payload"
                );
            }
        }
    }

    #[test]
    fn unknown_message_numbers_are_refused() {
        for number in [0, 79, 83, 89, 101, 255] {
            assert_eq!(
                Message::parse(&[number, 0, 0, 0, 0]),
                Err(Error::Shape(Flaw::Tag))
            );
        }
    }
}

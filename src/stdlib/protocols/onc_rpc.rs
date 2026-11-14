//! ONC RPC and XDR: reading and writing calls, replies, and TCP records
//! with no I/O. [`portmap`](fictionet::stdlib::protocols::portmap) handles portmap procedures.
//!
//! `Message`, `Fragment`, and `Record` implement `Wire`. `Fragments`,
//! `records`, and `messages` decode and assemble TCP records. There is no
//! client or server call session, server layer, authentication verification, or
//! live transport. Procedure dispatch belongs to the caller.
//!
//! ONC RPC (Open Network Computing Remote Procedure Call, first Sun RPC)
//! is how NFS, NIS and the network lock manager talk. A client calls a
//! procedure of a program by number, and the server answers with a reply
//! that carries the results or says why there are none. Every message is
//! written in XDR (External Data Representation): big-endian 4-byte units,
//! with opaque data and strings padded to a multiple of 4. Over UDP each
//! datagram holds one message. Over TCP each message is a record, sent as
//! one or more fragments behind a 4-byte record mark. A client finds which
//! port a program listens on by asking the portmapper (version 2) or
//! rpcbind (versions 3 and 4) on port 111. This module follows RFC 4506
//! for XDR and RFC 5531 for ONC RPC and record marking. The
//! [`portmap`](fictionet::stdlib::protocols::portmap) module follows RFC 1833 for
//! portmap and rpcbind.
//!
//! For TCP, [`Stream<Fragments>`](fictionet::stdlib::codec::Stream) reads record
//! fragments; [`records`] joins them and [`messages`] reads each RPC header.
//! UDP datagrams contain one [`Message`]. [`Reader`] and [`Writer`] handle
//! XDR arguments and results.
//! [`Writer::finish`] reports values that exceed its record budget.
//! World code selects the program, procedure, and reply.
//! The example below wraps a NULL call and its empty result in RPC envelopes.
//! See [`portmap`](fictionet::stdlib::protocols::portmap) for procedure dispatch,
//! including RPC-version checks and silent failures for unforwarded CALLITs.
//!
//! ```
//! use fictionet::stdlib::codec::{Stream, Assembled, Wire};
//! use fictionet::stdlib::protocols::onc_rpc::{
//!     records, Body, Call, Record, Message, MAX_RECORD, Reply,
//! };
//!
//! // NFS version 3's NULL procedure takes no arguments and returns no results.
//! let request = Message {
//!     xid: 7,
//!     body: Body::Call(Call::new(100_003, 3, 0, Vec::new())),
//! };
//! // Over TCP, the RPC envelope travels inside a record.
//! let mut decoder = Stream::new(records(MAX_RECORD));
//! let bytes = Record::from_message(&request).unwrap().to_bytes().unwrap();
//! assert_eq!(decoder.push(&bytes), bytes.len());
//! let Assembled::Message(record) = decoder.next().unwrap().unwrap();
//! let message = Message::parse(&record).unwrap();
//! assert_eq!(message, request);
//!
//! // After dispatching this NULL call, the server wraps its empty result.
//! // The reply keeps the call's transaction ID.
//! let reply = message.reply(Reply::success(Vec::new()));
//! assert_eq!(reply.xid, 7);
//! let bytes = Record::from_message(&reply).unwrap().to_bytes().unwrap();
//! assert_eq!(decoder.push(&bytes), bytes.len());
//! let Assembled::Message(record) = decoder.next().unwrap().unwrap();
//! assert_eq!(Message::parse(&record).unwrap(), reply);
//! ```

use core::convert::Infallible;
use fictionet::stdlib::codec::{
    self, Assemble, AssembleError, Assembled, Decode, Reader as ByteReader, Step, Truncated, Wire,
};

/// The ONC RPC version every call names (RFC 5531).
pub const RPC_VERSION: u32 = 2;

/// The longest body of a credential or verifier (RFC 5531, section 8.2).
pub const MAX_AUTH_BODY: usize = 400;
/// The longest machine name in AUTH_SYS credentials.
pub const MAX_MACHINE_NAME: usize = 255;
/// The most supplementary group IDs in AUTH_SYS credentials.
pub const MAX_GIDS: usize = 16;
/// The most items [`Reader::array`] makes room for before it reads them.
/// A longer array grows as its items read, so a count alone never sizes
/// an allocation. It is also the most items an array may have when they
/// take fewer than 4 bytes each, such as fixed opaque data of length 0.
pub const MAX_ARRAY_RESERVE: usize = 1024;
/// The most bytes [`Reader::array`] makes room for before it reads its
/// items, however large each item is in memory.
pub const MAX_RESERVE_BYTES: usize = 1 << 16;

/// The longest record [`records`] assembles. A caller may choose a lower
/// limit, never a higher one.
pub const MAX_RECORD: usize = 1 << 21;
/// The longest fragment a record mark can describe: its low 31 bits.
pub const MAX_FRAGMENT: u32 = 0x7fff_ffff;
/// The record mark's high bit, set on a record's last fragment.
pub const LAST_FRAGMENT: u32 = 0x8000_0000;
/// The length of a TCP record mark, in bytes.
pub const RECORD_MARK_LEN: usize = 4;

/// Authentication flavors (RFC 5531, section 8.2, and the IANA registry).
pub mod flavor {
    #![allow(missing_docs)]
    pub const NONE: u32 = 0;
    pub const SYS: u32 = 1;
    pub const SHORT: u32 = 2;
    pub const DH: u32 = 3;
    pub const RPCSEC_GSS: u32 = 6;
}

/// Why bytes are not the XDR a reader expected or a TCP record, or why a
/// value cannot be written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The bytes ended before the value did, or before a complete TCP
    /// record mark or payload arrived.
    Short,
    /// A padding byte after opaque data or a string was not zero.
    Padding,
    /// A boolean was neither 0 nor 1.
    Bool(u32),
    /// An enum or union discriminant had a value the type does not have.
    Discriminant(u32),
    /// The field length, item count, or attempted total buffer length that
    /// exceeded its limit. Values above `u32::MAX` are reported as `u32::MAX`.
    TooLong(u32),
    /// A string was not UTF-8.
    Utf8,
    /// A value would read back differently.
    Unwritable,
    /// Bytes were left over after the value, the fragment or the record:
    /// this many.
    Trailing(usize),
    /// A message or authentication field to write exceeds its named limit.
    FieldTooLong {
        /// The maximum bytes or entries for that field.
        limit: usize,
    },
    /// The fragments of one record add up to more than the limit, which
    /// is given. A real server closes the connection.
    RecordTooLong(usize),
    /// Storage for a record could not be allocated.
    Allocation,
    /// The input ended before a record's final fragment, even for an
    /// empty record.
    Incomplete {
        /// Payload bytes awaiting a final fragment.
        held: usize,
    },
}

fictionet::error_display!(Error, f, {
    Error::Short => f.write_str("XDR ended early"),
    Error::Padding => f.write_str("XDR padding byte not zero"),
    Error::Bool(n) => write!(f, "XDR boolean {n}, not 0 or 1"),
    Error::Discriminant(n) => write!(f, "XDR discriminant {n} not known"),
    Error::TooLong(n) => write!(f, "XDR length or count {n} over the limit"),
    Error::Unwritable => f.write_str("value cannot be written without changing it"),
    Error::Utf8 => f.write_str("XDR string not UTF-8"),
    Error::Trailing(n) => write!(f, "{n} bytes after the XDR value or RPC record"),
    Error::FieldTooLong { limit } => write!(f, "RPC message field exceeds {limit}"),
    Error::RecordTooLong(limit) => write!(f, "RPC record over the limit of {limit} bytes"),
    Error::Allocation => f.write_str("RPC record allocation failed"),
    Error::Incomplete { held } => write!(f, "incomplete RPC record of {held} bytes"),
});

/// Reads XDR values from bytes, in order. Each method reads one value and
/// moves past it. After an error the reader's position is unspecified, so
/// a caller stops there.
#[derive(Clone, Debug)]
pub struct Reader<'a> {
    cursor: ByteReader<'a>,
}

impl<'a> Reader<'a> {
    /// A reader at the start of `buf`.
    pub fn new(buf: &'a [u8]) -> Reader<'a> {
        Reader {
            cursor: ByteReader::new(buf),
        }
    }

    /// How many bytes have been read.
    #[inline]
    pub fn position(&self) -> usize {
        self.cursor.position()
    }

    /// The bytes not yet read.
    #[inline]
    pub fn remaining(&self) -> &'a [u8] {
        self.cursor.clone().rest()
    }

    /// Takes every byte not yet read, such as a call's arguments.
    #[inline]
    pub fn rest(&mut self) -> &'a [u8] {
        self.cursor.rest()
    }

    /// Checks that every byte has been read.
    #[inline]
    pub fn finish(&self) -> Result<(), Error> {
        self.cursor.finish().map_err(|e| Error::Trailing(e.0))
    }

    #[inline]
    fn take(&mut self, n: usize) -> Result<&'a [u8], Error> {
        self.cursor.take(n).map_err(Error::from)
    }

    /// An unsigned integer: 4 bytes.
    #[inline]
    pub fn uint(&mut self) -> Result<u32, Error> {
        self.cursor.u32_be().map_err(Error::from)
    }

    /// A signed integer: 4 bytes, two's complement.
    pub fn int(&mut self) -> Result<i32, Error> {
        Ok(self.uint()? as i32)
    }

    /// An unsigned hyper integer: 8 bytes.
    pub fn uhyper(&mut self) -> Result<u64, Error> {
        let hi = u64::from(self.uint()?);
        let lo = u64::from(self.uint()?);
        Ok(hi << 32 | lo)
    }

    /// A hyper integer: 8 bytes, two's complement.
    pub fn hyper(&mut self) -> Result<i64, Error> {
        Ok(self.uhyper()? as i64)
    }

    /// A boolean: an integer that is 0 or 1.
    pub fn bool(&mut self) -> Result<bool, Error> {
        match self.uint()? {
            0 => Ok(false),
            1 => Ok(true),
            n => Err(Error::Bool(n)),
        }
    }

    /// An enum: a signed integer. Which values the enum has is up to the
    /// caller.
    pub fn enumeration(&mut self) -> Result<i32, Error> {
        self.int()
    }

    /// Fixed-length opaque data of `n` bytes, then the zero bytes that pad
    /// it to a multiple of 4.
    pub fn opaque_fixed(&mut self, n: usize) -> Result<&'a [u8], Error> {
        let data = self.take(n)?;
        let pad = self.take(padding(n))?;
        if pad.iter().any(|&b| b != 0) {
            return Err(Error::Padding);
        }
        Ok(data)
    }

    /// Variable-length opaque data of at most `max` bytes: a length, the
    /// bytes, and zero padding. A longer length is [`Error::TooLong`].
    pub fn opaque(&mut self, max: usize) -> Result<&'a [u8], Error> {
        let len = self.uint()?;
        let n = usize::try_from(len).map_err(|_| Error::TooLong(len))?;
        if n > max {
            return Err(Error::TooLong(len));
        }
        self.opaque_fixed(n)
    }

    /// A string of at most `max` bytes, written like variable-length
    /// opaque data. It must be UTF-8.
    pub fn string(&mut self, max: usize) -> Result<&'a str, Error> {
        std::str::from_utf8(self.opaque(max)?).map_err(|_| Error::Utf8)
    }

    /// A variable-length array of at most `max` items, each read by `item`.
    /// A count above both [`MAX_ARRAY_RESERVE`] and a quarter of the bytes
    /// left is refused before any items are read. Room is made up front
    /// for at most [`MAX_ARRAY_RESERVE`] items and 64 KiB.
    pub fn array<T>(
        &mut self,
        max: usize,
        mut item: impl FnMut(&mut Reader<'a>) -> Result<T, Error>,
    ) -> Result<Vec<T>, Error> {
        let count = self.uint()?;
        let n = usize::try_from(count).map_err(|_| Error::TooLong(count))?;
        if n > max {
            return Err(Error::TooLong(count));
        }
        if n > MAX_ARRAY_RESERVE && n > self.remaining().len() / 4 {
            return Err(Error::Short);
        }
        let mut out = Vec::with_capacity(reserve::<T>(n));
        for _ in 0..n {
            out.push(item(self)?);
        }
        Ok(out)
    }

    /// Reads a linked list (a chain of optional items) of at most `max`
    /// items, in a loop, not by recursion. The items, each with the word
    /// before it, take at most `max_bytes`.
    pub fn list<T>(
        &mut self,
        max: usize,
        max_bytes: usize,
        mut item: impl FnMut(&mut Reader<'a>) -> Result<T, Error>,
    ) -> Result<Vec<T>, Error> {
        let start = self.position();
        let mut out = Vec::new();
        while self.bool()? {
            if out.len() >= max {
                return Err(Error::TooLong(
                    u32::try_from(out.len())
                        .unwrap_or(u32::MAX)
                        .saturating_add(1),
                ));
            }
            out.push(item(self)?);
            let used = self.position() - start;
            if used > max_bytes {
                return Err(Error::TooLong(u32::try_from(used).unwrap_or(u32::MAX)));
            }
        }
        Ok(out)
    }

    /// An optional value: a boolean, then the value if it is 1.
    pub fn optional<T>(
        &mut self,
        item: impl FnOnce(&mut Reader<'a>) -> Result<T, Error>,
    ) -> Result<Option<T>, Error> {
        if self.bool()? {
            Ok(Some(item(self)?))
        } else {
            Ok(None)
        }
    }
}

/// Writes XDR values under the [`MAX_RECORD`] byte limit.
/// Methods can be chained. The first error is returned by [`Writer::finish`].
/// Bounded appends return [`Error::Allocation`] if output storage cannot be
/// reserved, leaving the bytes written so far unchanged.
#[derive(Clone, Debug, Default)]
pub struct Writer {
    buf: Vec<u8>,
    error: Option<Error>,
}

impl Writer {
    /// A writer holding no bytes.
    pub fn new() -> Writer {
        Writer::default()
    }

    /// The bytes written so far.
    pub fn as_bytes(&self) -> &[u8] {
        &self.buf
    }

    /// Returns the complete bytes, or the first error. Invalid values are never returned.
    pub fn finish(self) -> Result<Vec<u8>, Error> {
        match self.error {
            Some(error) => Err(error),
            None => Ok(self.buf),
        }
    }

    /// Finishes an XDR value and checks it with its procedure-specific reader.
    /// A value that would read differently returns [`Error::Unwritable`].
    pub fn finish_value<T: PartialEq>(
        self,
        value: &T,
        read: impl FnOnce(&[u8]) -> Result<T, Error>,
    ) -> Result<Vec<u8>, Error> {
        let bytes = self.finish()?;
        if read(&bytes).as_ref() != Ok(value) {
            return Err(Error::Unwritable);
        }
        Ok(bytes)
    }

    /// Refuses this value. The first error is returned by [`Self::finish`].
    pub fn reject(&mut self, error: Error) {
        if self.error.is_none() {
            self.error = Some(error);
        }
    }

    /// Appends bytes within the record budget.
    /// A size error carries the total length the append would produce.
    fn append(&mut self, bytes: &[u8]) {
        if self.error.is_some() {
            return;
        }
        if let Err(error) = codec::append_bounded::<()>(bytes, 1, &mut self.buf, MAX_RECORD) {
            let error = match error {
                codec::RewriteError::Allocation => Error::Allocation,
                _ => {
                    let length = self
                        .buf
                        .len()
                        .checked_add(bytes.len())
                        .and_then(|n| u32::try_from(n).ok())
                        .unwrap_or(u32::MAX);
                    Error::TooLong(length)
                }
            };
            self.reject(error);
        }
    }

    /// An unsigned integer: 4 bytes.
    pub fn uint(&mut self, v: u32) -> &mut Writer {
        self.append(&v.to_be_bytes());
        self
    }

    /// A signed integer: 4 bytes, two's complement.
    pub fn int(&mut self, v: i32) -> &mut Writer {
        self.append(&v.to_be_bytes());
        self
    }

    /// An unsigned hyper integer: 8 bytes.
    pub fn uhyper(&mut self, v: u64) -> &mut Writer {
        self.append(&v.to_be_bytes());
        self
    }

    /// A hyper integer: 8 bytes, two's complement.
    pub fn hyper(&mut self, v: i64) -> &mut Writer {
        self.append(&v.to_be_bytes());
        self
    }

    /// A boolean: 0 or 1.
    pub fn bool(&mut self, v: bool) -> &mut Writer {
        self.uint(u32::from(v))
    }

    /// An enum: a signed integer.
    pub fn enumeration(&mut self, v: i32) -> &mut Writer {
        self.int(v)
    }

    /// Fixed-length opaque data, padded with zeros to a multiple of 4.
    pub fn opaque_fixed(&mut self, data: &[u8]) -> &mut Writer {
        self.append(data);
        self.append(&[0; 3][..padding(data.len())]);
        self
    }

    /// Variable-length opaque data: a length, the bytes, and padding. Data
    /// above the length or buffer limit records an error.
    pub fn opaque(&mut self, data: &[u8]) -> &mut Writer {
        let Ok(len) = u32::try_from(data.len()) else {
            self.reject(Error::TooLong(u32::MAX));
            return self;
        };
        self.uint(len);
        self.opaque_fixed(data)
    }

    /// Appends a complete linked list within its count and byte limits.
    pub fn list<'a, T: 'a>(
        &mut self,
        items: impl IntoIterator<Item = &'a T>,
        max: usize,
        max_bytes: usize,
        mut item: impl FnMut(&mut Writer, &T),
    ) {
        let mut used = 0usize;
        for (written, value) in items.into_iter().enumerate() {
            if written >= max {
                self.reject(Error::TooLong(u32::try_from(written).unwrap_or(u32::MAX)));
                return;
            }
            let mut one = Writer::new();
            one.bool(true);
            item(&mut one, value);
            let one = match one.finish() {
                Ok(bytes) => bytes,
                Err(error) => {
                    self.reject(error);
                    return;
                }
            };
            let Some(total) = used.checked_add(one.len()).filter(|n| *n <= max_bytes) else {
                self.reject(Error::TooLong(u32::try_from(max_bytes).unwrap_or(u32::MAX)));
                return;
            };
            self.opaque_fixed(&one);
            used = total;
        }
        self.bool(false);
    }

    /// Appends bounded opaque data, or records a writer error.
    #[inline]
    pub fn opaque_bounded(&mut self, bytes: &[u8], max: usize) {
        if let Err(error) = self.try_opaque(bytes, max) {
            self.reject(error);
        }
    }

    /// Appends bounded opaque data. A field over `max` is refused before writing.
    /// Buffer errors are still reported by [`Self::finish`].
    #[inline]
    pub fn try_opaque(&mut self, bytes: &[u8], max: usize) -> Result<(), Error> {
        if bytes.len() > max {
            return Err(Error::TooLong(
                u32::try_from(bytes.len()).unwrap_or(u32::MAX),
            ));
        }
        self.opaque(bytes);
        Ok(())
    }

    /// Writes a linked list, returning `too_many` before writing if its count exceeds `max`.
    /// Callback errors are returned unchanged.
    pub fn try_list<T, E>(
        &mut self,
        max: usize,
        too_many: E,
        items: &[T],
        mut item: impl FnMut(&mut Writer, &T) -> Result<(), E>,
    ) -> Result<(), E> {
        if items.len() > max {
            return Err(too_many);
        }
        for i in items {
            self.bool(true);
            item(self, i)?;
        }
        self.bool(false);
        Ok(())
    }

    /// A string, written like variable-length opaque data.
    pub fn string(&mut self, s: &str) -> &mut Writer {
        self.opaque(s.as_bytes())
    }

    /// A variable-length array: a count, then each item written by `item`.
    /// An array of more than [`MAX_ARRAY_RESERVE`] items must have items of
    /// at least 4 bytes, as almost every XDR type has, or
    /// [`Reader::array`] refuses the count.
    pub fn array<T>(&mut self, items: &[T], mut item: impl FnMut(&mut Writer, &T)) -> &mut Writer {
        let Ok(len) = u32::try_from(items.len()) else {
            self.reject(Error::TooLong(u32::MAX));
            return self;
        };
        self.uint(len);
        for i in items {
            if self.error.is_some() {
                break;
            }
            let before = self.buf.len();
            item(self, i);
            if items.len() > MAX_ARRAY_RESERVE && self.buf.len().saturating_sub(before) < 4 {
                self.reject(Error::TooLong(len));
                break;
            }
        }
        self
    }

    /// An optional value: a boolean, then the value if there is one.
    pub fn optional<T>(
        &mut self,
        value: Option<&T>,
        item: impl FnOnce(&mut Writer, &T),
    ) -> &mut Writer {
        self.bool(value.is_some());
        if let Some(v) = value {
            item(self, v);
        }
        self
    }
}

/// How many of `n` items of type `T` to make room for before reading them.
fn reserve<T>(n: usize) -> usize {
    n.min(MAX_ARRAY_RESERVE)
        .min(MAX_RESERVE_BYTES / std::mem::size_of::<T>().max(1))
}

/// How many zero bytes pad `n` bytes to a multiple of 4.
fn padding(n: usize) -> usize {
    (4 - n % 4) % 4
}

/// AUTH_SYS credentials: who the caller says it is, on Unix terms. The
/// server has no way to check them.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct AuthSys {
    /// A number the caller chose, often the time.
    pub stamp: u32,
    /// The caller's host name, at most [`MAX_MACHINE_NAME`] bytes.
    pub machine_name: String,
    /// The caller's user ID.
    pub uid: u32,
    /// The caller's group ID.
    pub gid: u32,
    /// Further group IDs, at most [`MAX_GIDS`].
    pub gids: Vec<u32>,
}

impl AuthSys {
    /// Reads AUTH_SYS credentials from the whole of `body`.
    pub fn parse(body: &[u8]) -> Result<AuthSys, Error> {
        let mut r = Reader::new(body);
        let stamp = r.uint()?;
        let machine_name = r.string(MAX_MACHINE_NAME)?.to_string();
        let uid = r.uint()?;
        let gid = r.uint()?;
        let gids = r.array(MAX_GIDS, Reader::uint)?;
        r.finish()?;
        Ok(AuthSys {
            stamp,
            machine_name,
            uid,
            gid,
            gids,
        })
    }
}

impl Wire for AuthSys {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads the complete AUTH_SYS body. Short fields return [`Error::Short`];
    /// nonzero padding returns [`Error::Padding`]; invalid UTF-8 returns
    /// [`Error::Utf8`]. A name above [`MAX_MACHINE_NAME`] or group count
    /// above [`MAX_GIDS`] returns [`Error::TooLong`]. Extra bytes return
    /// [`Error::Trailing`].
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        Self::parse(bytes)
    }
    /// Appends AUTH_SYS credentials. A name above [`MAX_MACHINE_NAME`] or
    /// a group count above [`MAX_GIDS`] returns [`Error::TooLong`].
    /// Errors leave `out` unchanged.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        if self.machine_name.len() > MAX_MACHINE_NAME || self.gids.len() > MAX_GIDS {
            return Err(Error::TooLong(
                u32::try_from(self.machine_name.len().max(self.gids.len())).unwrap_or(u32::MAX),
            ));
        }
        let mut w = Writer::new();
        w.uint(self.stamp)
            .string(&self.machine_name)
            .uint(self.uid)
            .uint(self.gid);
        w.array(&self.gids, |w, group| {
            w.uint(*group);
        });
        out.extend_from_slice(&w.finish()?);
        Ok(())
    }
}

/// A credential or verifier: an authentication flavor and its body.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Auth {
    /// AUTH_NONE with an empty body: no authentication.
    None,
    /// AUTH_SYS with a body that reads as [`AuthSys`].
    Sys(AuthSys),
    /// Any other flavor, AUTH_NONE with a body, or AUTH_SYS with a body
    /// that does not read as [`AuthSys`]. RFC 5531 (section 10.1) leaves
    /// the body of AUTH_NONE undefined, so one with a body is still no
    /// authentication and a server may take it. A server refuses an
    /// AUTH_SYS body that does not read with [`AuthStat::BadCred`] for a
    /// credential and [`AuthStat::BadVerf`] for a verifier. The body is at
    /// most [`MAX_AUTH_BODY`] bytes.
    /// A value that would parse as [`Auth::None`] or [`Auth::Sys`] is
    /// refused by the writer.
    Other {
        /// The flavor, as in [`flavor`].
        flavor: u32,
        /// The body, unread.
        body: Vec<u8>,
    },
}

impl Auth {
    /// The flavor number.
    pub fn flavor(&self) -> u32 {
        match self {
            Auth::None => flavor::NONE,
            Auth::Sys(_) => flavor::SYS,
            Auth::Other { flavor, .. } => *flavor,
        }
    }

    /// Reads a credential or verifier: a flavor and a body of at most
    /// [`MAX_AUTH_BODY`] bytes.
    pub fn read(r: &mut Reader<'_>) -> Result<Auth, Error> {
        let flavor = r.uint()?;
        let body = r.opaque(MAX_AUTH_BODY)?;
        Ok(match flavor {
            flavor::NONE if body.is_empty() => Auth::None,
            flavor::SYS => match AuthSys::parse(body) {
                Ok(sys) => Auth::Sys(sys),
                Err(_) => Auth::Other {
                    flavor,
                    body: body.to_vec(),
                },
            },
            _ => Auth::Other {
                flavor,
                body: body.to_vec(),
            },
        })
    }

    /// Appends authentication fields after checking their limits.
    /// A value that would read differently sets [`Error::Unwritable`].
    /// Retrieve any error with [`Writer::finish`].
    pub fn write(&self, w: &mut Writer) {
        if auth_wire_len(self).is_err() {
            w.reject(Error::Unwritable);
            return;
        }
        let body = match self {
            Auth::None => Vec::new(),
            Auth::Sys(sys) => match sys.to_bytes() {
                Ok(bytes) => bytes,
                Err(error) => {
                    w.reject(error);
                    return;
                }
            },
            Auth::Other { body, .. } => body.clone(),
        };
        w.uint(self.flavor()).opaque(&body);
    }
}

/// One ONC RPC message: a call or a reply, and the transaction ID that
/// matches them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Message {
    /// Chosen by the client and copied into the reply.
    pub xid: u32,
    /// The call or the reply.
    pub body: Body,
}

/// What a message is.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Body {
    /// A client asks a server to run a procedure.
    Call(Call),
    /// A server answers a call.
    Reply(Reply),
}

/// A call: which procedure to run, who asks, and the arguments.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Call {
    /// The RPC version. A server answers anything but [`RPC_VERSION`]
    /// with [`Reject::RpcMismatch`].
    pub rpc_version: u32,
    /// The program number, such as 100003 for NFS.
    pub program: u32,
    /// The program's version.
    pub version: u32,
    /// The procedure number within that version.
    pub procedure: u32,
    /// Who the caller says it is.
    pub cred: Auth,
    /// What backs the credential up, for flavors that have one.
    pub verf: Auth,
    /// The procedure's arguments, in XDR, unread.
    pub args: Vec<u8>,
}

impl Call {
    /// A call with RPC version 2 and AUTH_NONE for both credential and
    /// verifier.
    pub fn new(program: u32, version: u32, procedure: u32, args: Vec<u8>) -> Call {
        Call {
            rpc_version: RPC_VERSION,
            program,
            version,
            procedure,
            cred: Auth::None,
            verf: Auth::None,
            args,
        }
    }
}

/// A reply: whether the server took the call, and what came of it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Reply {
    /// The server took the call.
    Accepted {
        /// The server's verifier.
        verf: Auth,
        /// What came of it.
        status: Accept,
    },
    /// The server refused the call.
    Denied(Reject),
}

impl Reply {
    /// A reply that took the call and ran it, with these results in XDR
    /// and an AUTH_NONE verifier.
    pub fn success(results: Vec<u8>) -> Reply {
        Reply::accepted(Accept::Success(results))
    }

    /// A reply that took the call, with this status and an AUTH_NONE
    /// verifier.
    pub fn accepted(status: Accept) -> Reply {
        Reply::Accepted {
            verf: Auth::None,
            status,
        }
    }
}

/// What came of a call the server took (accept_stat).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Accept {
    /// The procedure ran. Its results, in XDR, unread.
    Success(Vec<u8>),
    /// The server does not have the program.
    ProgUnavail,
    /// The server does not have that version of the program. It has the
    /// versions from `low` to `high`.
    ProgMismatch {
        /// The lowest version the server has.
        low: u32,
        /// The highest version the server has.
        high: u32,
    },
    /// The program does not have the procedure.
    ProcUnavail,
    /// The server could not read the arguments.
    GarbageArgs,
    /// The server failed, for example while allocating memory.
    SystemErr,
}

impl Accept {
    /// The accept_stat number.
    pub fn code(&self) -> u32 {
        match self {
            Accept::Success(_) => 0,
            Accept::ProgUnavail => 1,
            Accept::ProgMismatch { .. } => 2,
            Accept::ProcUnavail => 3,
            Accept::GarbageArgs => 4,
            Accept::SystemErr => 5,
        }
    }
}

/// Why a server refused a call (reject_stat).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reject {
    /// The call's RPC version was not one the server has. It has the
    /// versions from `low` to `high`.
    RpcMismatch {
        /// The lowest RPC version the server has.
        low: u32,
        /// The highest RPC version the server has.
        high: u32,
    },
    /// The server refused the credentials.
    AuthError(AuthStat),
}

/// Why a server refused credentials (auth_stat, RFC 5531, section 9).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AuthStat {
    /// No error.
    Ok,
    /// The credentials were malformed.
    BadCred,
    /// The client must start a new session.
    RejectedCred,
    /// The verifier was malformed.
    BadVerf,
    /// The verifier expired or was replayed.
    RejectedVerf,
    /// The server wants a stronger flavor.
    TooWeak,
    /// The server's response verifier was bad.
    InvalidResp,
    /// The reason is not known.
    Failed,
    /// A Kerberos error.
    KerbGeneric,
    /// The Kerberos credentials expired.
    TimeExpire,
    /// A problem with the Kerberos ticket file.
    TktFile,
    /// The Kerberos authenticator could not be decoded.
    Decode,
    /// The Kerberos ticket names the wrong network address.
    NetAddr,
    /// RPCSEC_GSS: no credentials for the user.
    GssCredProblem,
    /// RPCSEC_GSS: the context has a problem.
    GssCtxProblem,
    /// Any other number. One built with a number from 0 to 14 reads back
    /// as the status with that name.
    Other(u32),
}

impl AuthStat {
    /// The auth_stat number.
    pub fn code(self) -> u32 {
        match self {
            AuthStat::Ok => 0,
            AuthStat::BadCred => 1,
            AuthStat::RejectedCred => 2,
            AuthStat::BadVerf => 3,
            AuthStat::RejectedVerf => 4,
            AuthStat::TooWeak => 5,
            AuthStat::InvalidResp => 6,
            AuthStat::Failed => 7,
            AuthStat::KerbGeneric => 8,
            AuthStat::TimeExpire => 9,
            AuthStat::TktFile => 10,
            AuthStat::Decode => 11,
            AuthStat::NetAddr => 12,
            AuthStat::GssCredProblem => 13,
            AuthStat::GssCtxProblem => 14,
            AuthStat::Other(n) => n,
        }
    }

    /// The status with number `n`. Numbers this module has no name for
    /// become [`AuthStat::Other`].
    pub fn from_code(n: u32) -> AuthStat {
        match n {
            0 => AuthStat::Ok,
            1 => AuthStat::BadCred,
            2 => AuthStat::RejectedCred,
            3 => AuthStat::BadVerf,
            4 => AuthStat::RejectedVerf,
            5 => AuthStat::TooWeak,
            6 => AuthStat::InvalidResp,
            7 => AuthStat::Failed,
            8 => AuthStat::KerbGeneric,
            9 => AuthStat::TimeExpire,
            10 => AuthStat::TktFile,
            11 => AuthStat::Decode,
            12 => AuthStat::NetAddr,
            13 => AuthStat::GssCredProblem,
            14 => AuthStat::GssCtxProblem,
            n => AuthStat::Other(n),
        }
    }
}

impl Message {
    /// Reads the message that is the whole of `b`: one UDP datagram or one
    /// TCP record. A call's arguments and a successful reply's results are
    /// the bytes after the header. Any other message must end where its
    /// last field does.
    pub fn parse(b: &[u8]) -> Result<Message, Error> {
        if b.len() > MAX_RECORD {
            return Err(Error::TooLong(u32::try_from(b.len()).unwrap_or(u32::MAX)));
        }
        let mut r = Reader::new(b);
        let xid = r.uint()?;
        let body = match r.uint()? {
            0 => {
                let rpc_version = r.uint()?;
                let program = r.uint()?;
                let version = r.uint()?;
                let procedure = r.uint()?;
                let cred = Auth::read(&mut r)?;
                let verf = Auth::read(&mut r)?;
                let args = r.rest().to_vec();
                Body::Call(Call {
                    rpc_version,
                    program,
                    version,
                    procedure,
                    cred,
                    verf,
                    args,
                })
            }
            1 => Body::Reply(match r.uint()? {
                0 => {
                    let verf = Auth::read(&mut r)?;
                    let status = match r.uint()? {
                        0 => Accept::Success(r.rest().to_vec()),
                        1 => Accept::ProgUnavail,
                        2 => Accept::ProgMismatch {
                            low: r.uint()?,
                            high: r.uint()?,
                        },
                        3 => Accept::ProcUnavail,
                        4 => Accept::GarbageArgs,
                        5 => Accept::SystemErr,
                        n => return Err(Error::Discriminant(n)),
                    };
                    Reply::Accepted { verf, status }
                }
                1 => Reply::Denied(match r.uint()? {
                    0 => Reject::RpcMismatch {
                        low: r.uint()?,
                        high: r.uint()?,
                    },
                    1 => Reject::AuthError(AuthStat::from_code(r.uint()?)),
                    n => return Err(Error::Discriminant(n)),
                }),
                n => return Err(Error::Discriminant(n)),
            }),
            n => return Err(Error::Discriminant(n)),
        };
        r.finish()?;
        Ok(Message { xid, body })
    }

    /// A message that answers this one with `reply`, with the same
    /// transaction ID.
    pub fn reply(&self, reply: Reply) -> Message {
        Message {
            xid: self.xid,
            body: Body::Reply(reply),
        }
    }
}

fn auth_wire_len(auth: &Auth) -> Result<usize, Error> {
    let body_len = match auth {
        Auth::None => 0,
        Auth::Sys(sys) => {
            if sys.machine_name.len() > MAX_MACHINE_NAME {
                return Err(Error::FieldTooLong {
                    limit: MAX_MACHINE_NAME,
                });
            }
            if sys.gids.len() > MAX_GIDS {
                return Err(Error::FieldTooLong { limit: MAX_GIDS });
            }
            20usize
                .saturating_add(sys.machine_name.len())
                .saturating_add(padding(sys.machine_name.len()))
                .saturating_add(sys.gids.len().saturating_mul(4))
        }
        Auth::Other { flavor, body } => {
            if body.len() > MAX_AUTH_BODY {
                return Err(Error::FieldTooLong {
                    limit: MAX_AUTH_BODY,
                });
            }
            if (*flavor == flavor::NONE && body.is_empty())
                || (*flavor == flavor::SYS && AuthSys::parse(body).is_ok())
            {
                return Err(Error::Unwritable);
            }
            body.len()
        }
    };
    Ok(8usize
        .saturating_add(body_len)
        .saturating_add(padding(body_len)))
}

impl Wire for Message {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one UDP datagram or TCP record. Input above [`MAX_RECORD`] or
    /// authentication bodies above [`MAX_AUTH_BODY`] return [`Error::TooLong`].
    /// Short fields, nonzero padding, and unknown union tags return
    /// [`Error::Short`], [`Error::Padding`], and [`Error::Discriminant`].
    /// Bytes after a call header or successful reply are arguments or results.
    /// Extra bytes after any other reply return [`Error::Trailing`].
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        Message::parse(bytes)
    }

    /// Appends one RPC message. Messages above [`MAX_RECORD`], authentication
    /// bodies above [`MAX_AUTH_BODY`], names above [`MAX_MACHINE_NAME`], or
    /// group counts above [`MAX_GIDS`] return [`Error::FieldTooLong`].
    /// An `Other` authentication or status value that aliases a typed variant
    /// returns [`Error::Unwritable`].
    /// Errors leave `out` unchanged.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let size = match &self.body {
            Body::Call(call) => 24usize
                .saturating_add(auth_wire_len(&call.cred)?)
                .saturating_add(auth_wire_len(&call.verf)?)
                .saturating_add(call.args.len()),
            Body::Reply(Reply::Accepted { verf, status }) => 16usize
                .saturating_add(auth_wire_len(verf)?)
                .saturating_add(match status {
                    Accept::Success(results) => results.len(),
                    Accept::ProgMismatch { .. } => 8,
                    _ => 0,
                }),
            Body::Reply(Reply::Denied(Reject::RpcMismatch { .. })) => 24,
            Body::Reply(Reply::Denied(Reject::AuthError(status))) => {
                if AuthStat::from_code(status.code()) != *status {
                    return Err(Error::Unwritable);
                }
                20
            }
        };
        if size > MAX_RECORD {
            return Err(Error::FieldTooLong { limit: MAX_RECORD });
        }

        let mut w = Writer::new();
        w.uint(self.xid);
        match &self.body {
            Body::Call(c) => {
                w.uint(0)
                    .uint(c.rpc_version)
                    .uint(c.program)
                    .uint(c.version)
                    .uint(c.procedure);
                c.cred.write(&mut w);
                c.verf.write(&mut w);
                let mut bytes = w
                    .finish()
                    .map_err(|_| Error::FieldTooLong { limit: MAX_RECORD })?;
                bytes.extend_from_slice(&c.args);
                out.extend_from_slice(&bytes);
                return Ok(());
            }
            Body::Reply(Reply::Accepted { verf, status }) => {
                w.uint(1).uint(0);
                verf.write(&mut w);
                w.uint(status.code());
                match status {
                    Accept::Success(results) => {
                        let mut bytes = w
                            .finish()
                            .map_err(|_| Error::FieldTooLong { limit: MAX_RECORD })?;
                        bytes.extend_from_slice(results);
                        out.extend_from_slice(&bytes);
                        return Ok(());
                    }
                    Accept::ProgMismatch { low, high } => {
                        w.uint(*low).uint(*high);
                    }
                    _ => {}
                }
            }
            Body::Reply(Reply::Denied(reject)) => {
                w.uint(1).uint(1);
                match reject {
                    Reject::RpcMismatch { low, high } => w.uint(0).uint(*low).uint(*high),
                    Reject::AuthError(stat) => w.uint(1).uint(stat.code()),
                };
            }
        }
        out.extend_from_slice(
            &w.finish()
                .map_err(|_| Error::FieldTooLong { limit: MAX_RECORD })?,
        );
        Ok(())
    }
}

/// One TCP record fragment, without its record mark.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fragment {
    /// Whether this fragment ends the current record.
    pub last: bool,
    /// Payload bytes, bounded by the decoder's record limit.
    pub data: Vec<u8>,
}

/// Reads TCP record marks and their payloads without retaining input.
///
/// The record limit bounds both each fragment and their sum. An oversized
/// record is refused from its mark, before its payload arrives. Only a
/// byte count is retained; [`records`] joins the payloads with [`Assemble`].
#[derive(Clone, Debug)]
pub struct Fragments {
    limit: usize,
    record_len: usize,
}

impl Wire for Fragment {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads exactly one fragment. A declared payload above [`MAX_RECORD`]
    /// returns [`Error::RecordTooLong`].
    /// Short input returns [`Error::Short`]; bytes after the
    /// fragment return [`Error::Trailing`].
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        match Fragments::new().decode(bytes, true)? {
            Step::Item(fragment, used) if used == bytes.len() => Ok(fragment),
            Step::Item(_, used) => Err(Error::Trailing(bytes.len().saturating_sub(used))),
            _ => Err(Error::Short),
        }
    }

    /// Appends a record mark and payload. A payload above [`MAX_RECORD`]
    /// returns [`Error::RecordTooLong`] without changing `out`.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        write_fragment(&self.data, self.last, out)
    }
}

/// Appends one bounded fragment without changing `out` on error.
fn write_fragment(data: &[u8], last: bool, out: &mut Vec<u8>) -> Result<(), Error> {
    if data.len() > MAX_RECORD {
        return Err(Error::RecordTooLong(MAX_RECORD));
    }
    let len = u32::try_from(data.len()).map_err(|_| Error::RecordTooLong(MAX_RECORD))?;
    let mark = len | if last { LAST_FRAGMENT } else { 0 };
    out.extend_from_slice(&mark.to_be_bytes());
    out.extend_from_slice(data);
    Ok(())
}

impl Fragments {
    /// Creates a fragment decoder with a record limit of [`MAX_RECORD`].
    pub fn new() -> Self {
        Self::with_limit(MAX_RECORD)
    }

    /// Sets the record limit, clamped to [`MAX_RECORD`]. Zero permits only
    /// empty fragments. Input capacity also includes [`RECORD_MARK_LEN`].
    pub fn with_limit(limit: usize) -> Self {
        Self {
            limit: limit.min(MAX_RECORD),
            record_len: 0,
        }
    }

    /// The maximum sum of payload bytes in one record.
    pub fn limit(&self) -> usize {
        self.limit
    }
}

impl Default for Fragments {
    fn default() -> Self {
        Self::new()
    }
}

impl Decode for Fragments {
    type Item = Fragment;
    type Error = Error;
    const NAME: &'static str = "ONC RPC record marking";

    fn capacity(&self) -> usize {
        self.limit.saturating_add(RECORD_MARK_LEN)
    }

    /// Reads one fragment. A fragment or record length above the configured
    /// limit returns [`Error::RecordTooLong`] before reading the payload.
    /// Partial input returns [`Step::Need`], including at EOF.
    fn decode(&mut self, input: &[u8], _eof: bool) -> Result<Step<Fragment>, Error> {
        let Some(mark) = input.get(..RECORD_MARK_LEN) else {
            return Ok(Step::Need);
        };
        let mut bytes = [0; RECORD_MARK_LEN];
        bytes.copy_from_slice(mark);
        let mark = u32::from_be_bytes(bytes);
        let len =
            usize::try_from(mark & MAX_FRAGMENT).map_err(|_| Error::RecordTooLong(self.limit))?;
        let total = self
            .record_len
            .checked_add(len)
            .ok_or(Error::RecordTooLong(self.limit))?;
        if total > self.limit {
            return Err(Error::RecordTooLong(self.limit));
        }
        let used = RECORD_MARK_LEN
            .checked_add(len)
            .ok_or(Error::RecordTooLong(self.limit))?;
        let Some(data) = input.get(RECORD_MARK_LEN..used) else {
            return Ok(Step::Need);
        };
        let last = mark & LAST_FRAGMENT != 0;
        self.record_len = if last { 0 } else { total };
        Ok(Step::Item(
            Fragment {
                last,
                data: data.to_vec(),
            },
            used,
        ))
    }
}

/// TCP records assembled by the shared codec stage.
///
/// Items are [`Assembled::Message`]. The `Whole` variant is uninhabited.
/// Use [`records`] to apply the same limit to fragments and assembly.
pub type Records = Assemble<Fragments, fn(Fragment) -> codec::Fragment<Infallible>>;

/// Joins TCP fragments into records under `limit`, clamped to [`MAX_RECORD`].
///
/// Unread input is bounded by `limit + RECORD_MARK_LEN`. Assembly holds
/// at most `limit` payload bytes. EOF inside a fragment is reported by
/// [`codec::Stream`] as [`codec::Fail::Truncated`]. EOF after a nonfinal
/// fragment is [`AssembleError::Incomplete`], including empty fragments.
pub fn records(limit: usize) -> Records {
    let fragments = Fragments::with_limit(limit);
    let limit = fragments.limit();
    Assemble::new(fragments, limit, |f| codec::Fragment::Part {
        data: f.data,
        last: f.last,
    })
}

/// Decodes TCP records and parses each as an RPC message.
///
/// Invalid messages are error items, so the next record can still be read.
/// Record marking errors end the stream. Use [`Decode::map`] with a closure
/// to read program arguments from each [`Body::Call`].
pub fn messages(
    limit: usize,
) -> impl Decode<Item = Result<Message, Error>, Error = AssembleError<Error>> {
    records(limit).map(|record| match record {
        Assembled::Message(bytes) => <Message as Wire>::parse(&bytes),
        Assembled::Whole(never) => match never {},
    })
}

/// A complete TCP record's payload, bounded by [`MAX_RECORD`].
///
/// [`Wire::parse`] accepts exactly one record, with any number of fragments.
/// [`Record::write`] emits one final fragment and refuses oversized payloads.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Record(
    /// Payload bytes without TCP record marks.
    pub Vec<u8>,
);

impl Record {
    /// Wraps a complete RPC message for TCP. Invalid message fields return
    /// the same [`Error`] as [`Message::write`].
    pub fn from_message(message: &Message) -> Result<Self, Error> {
        message.to_bytes().map(Self)
    }
}

impl Wire for Record {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads all fragments of exactly one record. A fragment or their sum
    /// above [`MAX_RECORD`] returns [`Error::RecordTooLong`]. An assembly
    /// that ends before its final fragment is [`Error::Incomplete`].
    /// A partial mark or payload returns [`Error::Short`];
    /// bytes after the final fragment return [`Error::Trailing`].
    fn parse(mut input: &[u8]) -> Result<Self, Error> {
        let mut decoder = records(MAX_RECORD);
        loop {
            match decoder.decode(input, true).map_err(|e| match e {
                AssembleError::Inner(e) => e,
                AssembleError::TooLong { limit } => Error::RecordTooLong(limit),
                AssembleError::Allocation => Error::Allocation,
                AssembleError::Incomplete { held } => Error::Incomplete { held },
            })? {
                Step::Item(Assembled::Message(data), used) => {
                    let trailing = input.len().saturating_sub(used);
                    return if trailing == 0 {
                        Ok(Self(data))
                    } else {
                        Err(Error::Trailing(trailing))
                    };
                }
                Step::Item(Assembled::Whole(never), _) => match never {},
                Step::Skip(used) => input = input.get(used..).ok_or(Error::Short)?,
                Step::Need | Step::End => return Err(Error::Short),
            }
        }
    }

    /// Appends a record mark and payload. A payload above [`MAX_RECORD`]
    /// returns [`Error::RecordTooLong`] without changing `out`.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        write_fragment(&self.0, true, out)
    }
}

/// Encodes one complete record in fragments of at most `fragment_len` bytes.
/// A zero fragment size becomes one. Sizes above [`MAX_FRAGMENT`] use that
/// limit. Records above [`MAX_RECORD`] return an error. An empty record
/// has one empty final fragment.
pub fn encode_fragments(record: &[u8], fragment_len: usize) -> Result<Vec<u8>, Error> {
    if record.len() > MAX_RECORD {
        return Err(Error::RecordTooLong(MAX_RECORD));
    }
    let size = fragment_len.clamp(1, MAX_FRAGMENT as usize);
    let count = record.len().div_ceil(size).max(1);
    let mut out = Vec::with_capacity(record.len().saturating_add(count.saturating_mul(4)));
    let mut chunks = record.chunks(size).peekable();
    if chunks.peek().is_none() {
        write_fragment(&[], true, &mut out)?;
    }
    while let Some(chunk) = chunks.next() {
        write_fragment(chunk, chunks.peek().is_none(), &mut out)?;
    }
    Ok(out)
}

fictionet::codec_from!(Error, Truncated, |_| Error::Short);


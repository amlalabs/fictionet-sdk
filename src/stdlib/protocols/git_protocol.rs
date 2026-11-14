//! The Git wire protocol: pkt-lines, requests, ref advertisements and
//! negotiation lines, read and written with no I/O.
//!
//! `Packet` implements `Wire` and supports `codec::Frames<Packet>`. `Bands`
//! decodes side-band payloads. Request and advertisement helpers do not
//! implement a fetch or push session, repository storage, packfile processing,
//! or a server layer.
//!
//! Git clients fetch and push over TCP port 9418 (`git://`), over SSH and
//! over smart HTTP. All three carry the same messages, split into
//! pkt-lines: a four-digit hex length, then the data. A flush packet
//! (`0000`) ends a message. Protocol version 2 adds a delimiter packet
//! (`0001`) and a response-end packet (`0002`). This module follows the
//! Git documentation pages gitprotocol-common, gitprotocol-pack and
//! gitprotocol-v2.
//!
//! A world that plays a Git server passes bytes from a
//! [`tcp`](fictionet::stdlib::network::tcp) connection to
//! [`Stream<codec::Frames<Packet>>`](fictionet::stdlib::codec::Stream), reads the client's [`ProtoRequest`],
//! and writes back an
//! [`Advertisement`] (version 0 or 1) or a [`CapabilityAdvertisement`]
//! (version 2). It then reads the client's [`V2Request`]s or
//! [`ClientLine`]s and answers with [`LsRef`]s, [`ServerLine`]s and pack
//! data split by [`band_packets`]. Which refs exist, which objects they
//! name, and the packfile's bytes are up to world code. This module keeps
//! packfiles as bytes and never looks inside them.
//!
//! Strings are UTF-8. Every name, path and value is at most
//! [`MAX_TEXT`] bytes, and every list has a named limit. Writers refuse
//! invalid fields and values beyond these limits.
//!
//! ```
//! use fictionet::stdlib::protocols::git_protocol::{
//!     Capability, CapabilityAdvertisement, LsRef, LsRefsArg, ObjectId, Packet, V2Request,
//! };
//! use fictionet::stdlib::codec::Wire;
//!
//! // What the server says first, in protocol version 2.
//! let ad = CapabilityAdvertisement {
//!     capabilities: vec![Capability::new("ls-refs"), Capability::with_value("fetch", "shallow")],
//! };
//! assert!(ad.to_bytes().unwrap().starts_with(b"000eversion 2\n000cls-refs\n"));
//!
//! // The client asks which refs there are.
//! let bytes = b"0014command=ls-refs\n0001000csymrefs\n0014ref-prefix HEAD\n0000";
//! let request = V2Request::parse(bytes).unwrap();
//! let V2Request::Command(command) = request else { panic!("an empty request") };
//! assert_eq!(command.name, "ls-refs");
//! let args = command.ls_refs_args().unwrap();
//! assert_eq!(args, [LsRefsArg::Symrefs, LsRefsArg::RefPrefix("HEAD".to_string())]);
//!
//! // The world's answer: HEAD, pointing at its one branch.
//! let tip = ObjectId::parse("e83c5163316f89bfbde7d9ab23ca2e25604af290").unwrap();
//! let head = LsRef {
//!     id: Some(tip),
//!     name: "HEAD".to_string(),
//!     symref_target: Some("refs/heads/main".to_string()),
//!     peeled: None,
//! };
//! let mut reply = head.to_packet().unwrap().to_bytes().unwrap();
//! reply.extend(Packet::Flush.to_bytes().unwrap());
//! assert_eq!(&reply[..4], b"0050");
//! assert!(reply.ends_with(b" HEAD symref-target:refs/heads/main\n0000"));
//! ```

use fictionet::stdlib::codec::ascii::hex_value as hex_digit;
use fictionet::stdlib::codec::{Decode, Step, Wire};

/// The TCP port `git://` servers listen on.
pub const PORT: u16 = 9418;
/// The length of a pkt-line's header: four hex digits.
pub const HEADER_LEN: usize = 4;
/// The longest pkt-line, header included.
pub const MAX_PACKET: usize = 65520;
/// The most data one pkt-line can carry.
pub const MAX_DATA: usize = MAX_PACKET - HEADER_LEN;
/// The longest text line, not counting the line feed that ends it.
pub const MAX_LINE: usize = MAX_DATA - 1;
/// The longest name, path or value this module reads or writes.
pub const MAX_TEXT: usize = 4096;
/// The most capabilities, or extra request parameters, in one list.
pub const MAX_CAPABILITIES: usize = 256;
/// The most refs, shallow lines or command arguments in one message.
pub const MAX_ITEMS: usize = 65536;
/// The most packets one message may have before its flush packet.
pub const MAX_MESSAGE_PACKETS: usize = 2 * MAX_ITEMS + MAX_CAPABILITIES + 4;
/// The length of a SHA-1 object id in hex.
pub const SHA1_HEX_LEN: usize = 40;
/// The length of a SHA-256 object id in hex.
pub const SHA256_HEX_LEN: usize = 64;
/// The longest packet, header included, with the `side-band` capability.
pub const SIDE_BAND_PACKET: usize = 1000;
/// The longest packet, header included, with `side-band-64k`.
pub const SIDE_BAND_64K_PACKET: usize = MAX_PACKET;

/// One pkt-line.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Packet {
    /// `0000`: the end of a message.
    Flush,
    /// `0001`: splits a version 2 request or response into sections.
    Delim,
    /// `0002`: the end of a version 2 response over a stateless transport.
    ResponseEnd,
    /// Data. Text lines usually end with a line feed.
    Data(Vec<u8>),
}

impl Packet {
    /// A data packet holding the complete line and a line feed.
    /// Writing refuses a line longer than [`MAX_LINE`].
    pub fn text(line: &str) -> Packet {
        let mut data = line.as_bytes().to_vec();
        data.push(b'\n');
        Packet::Data(data)
    }

    /// The data, if this is a data packet.
    pub fn data(&self) -> Option<&[u8]> {
        match self {
            Packet::Data(d) => Some(d),
            _ => None,
        }
    }
}

impl Wire for Packet {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads exactly one pkt-line. Hex digits may be upper or lower case.
    /// Refuses invalid lengths, incomplete input, and trailing bytes.
    fn parse(b: &[u8]) -> Result<Self, Error> {
        match Pkt::parse(b)? {
            Some((packet, used)) if used == b.len() => Ok(packet.to_packet()),
            Some(_) => Err(Error::Trailing),
            None => Err(Error::Truncated),
        }
    }

    /// Appends one pkt-line. Refuses data above [`MAX_DATA`]. Leaves `out`
    /// unchanged on error. Control packets keep their wire form.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        if let Self::Data(data) = self
            && data.len() > MAX_DATA
        {
            return Err(Error::Unwritable);
        }
        match self {
            Packet::Flush => out.extend_from_slice(b"0000"),
            Packet::Delim => out.extend_from_slice(b"0001"),
            Packet::ResponseEnd => out.extend_from_slice(b"0002"),
            Packet::Data(data) => {
                out.extend_from_slice(format!("{:04x}", data.len() + HEADER_LEN).as_bytes());
                out.extend_from_slice(data);
            }
        }
        Ok(())
    }
}

fictionet::prefixed! {
    /// Reads Git pkt-lines without holding input bytes.
    ///
    /// Use with [`codec::Stream`](fictionet::stdlib::codec::Stream) for a buffer limited
    /// to [`MAX_PACKET`]. Oversized packets are refused from the header.
    /// Partial packets return [`Step::Need`], including at EOF, so the stream
    /// reports truncation. Flush, delimiter, response-end, and empty data
    /// packets are separate items. Control packets do not end the stream.
    ///
    /// After the flush that ends a receive-pack command list, raw PACK bytes
    /// may follow. Before reading another item, the world must hand off with
    /// [`Stream::into_parts`](fictionet::stdlib::codec::Stream::into_parts), or
    /// [`Stream::swap`](fictionet::stdlib::codec::Stream::swap) to a pack decoder. Both
    /// preserve unread bytes; [`codec::Frames<Packet>`](fictionet::stdlib::codec::Frames) cannot parse raw PACK data.
    Packet => (Packet, Error, ());
    name = "Git pkt-line";
    default {}
    capacity(_limit) { MAX_PACKET }

    #[inline]
    fn parse_prefix(
        input: &[u8],
        _limit: &Self::Limit,
    ) -> Result<Option<(Self::Item, usize)>, Self::Error> {
        Ok(Pkt::parse(input)?.map(|(packet, used)| (packet.to_packet(), used)))
    }
}

/// A packet borrowed from the bytes it was read from, so that a message
/// can be checked without copying its data.
#[derive(Clone, Copy, Debug)]
enum Pkt<'a> {
    Flush,
    Delim,
    ResponseEnd,
    Data(&'a [u8]),
}

impl<'a> Pkt<'a> {
    fn of(p: &'a Packet) -> Pkt<'a> {
        match p {
            Packet::Flush => Pkt::Flush,
            Packet::Delim => Pkt::Delim,
            Packet::ResponseEnd => Pkt::ResponseEnd,
            Packet::Data(d) => Pkt::Data(d),
        }
    }

    fn to_packet(self) -> Packet {
        match self {
            Pkt::Flush => Packet::Flush,
            Pkt::Delim => Packet::Delim,
            Pkt::ResponseEnd => Packet::ResponseEnd,
            Pkt::Data(d) => Packet::Data(d.to_vec()),
        }
    }

    fn parse(b: &'a [u8]) -> Result<Option<(Pkt<'a>, usize)>, Error> {
        let mut len = 0usize;
        // A bad digit is known before the rest of the header comes.
        for &c in b.iter().take(HEADER_LEN) {
            len = len * 16 + usize::from(hex_digit(c).ok_or(Error::Header)?);
        }
        if b.len() < HEADER_LEN {
            return Ok(None);
        }
        let packet = match len {
            0 => Pkt::Flush,
            1 => Pkt::Delim,
            2 => Pkt::ResponseEnd,
            3 => return Err(Error::Reserved),
            n if n > MAX_PACKET => return Err(Error::PacketTooLong(n)),
            n => match b.get(HEADER_LEN..n) {
                Some(data) => Pkt::Data(data),
                None => return Ok(None),
            },
        };
        Ok(Some((packet, len.max(HEADER_LEN))))
    }
}

/// Why bytes are not pkt-lines, or packets are not the message a reader
/// expected, or a value cannot be written.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    /// A pkt-line length was not four hex digits. The stream holds no more
    /// packets a reader can find, and a real server closes it.
    Header,
    /// A pkt-line length was `0003`, which no packet uses.
    Reserved,
    /// A pkt-line length was above [`MAX_PACKET`].
    PacketTooLong(usize),
    /// The unit is incomplete, including empty input.
    Truncated,
    /// Bytes remain after the unit.
    Trailing,
    /// The value cannot be written without changing it.
    Unwritable,
    /// A line was not UTF-8, or held a NUL or line feed where none may be.
    Text,
    /// An object id was not 40 or 64 hex digits, or in an advertisement
    /// not as long as its `object-format` capability says.
    ObjectId,
    /// The packets did not follow the grammar. The text says what was
    /// expected.
    Syntax(&'static str),
    /// A name, path or value was longer than [`MAX_TEXT`], or a line
    /// longer than [`MAX_LINE`].
    TooLong,
    /// A list passed its limit.
    TooMany,
    /// The other side sent an `ERR` line. This holds its message.
    Remote(String),
}

fictionet::error_display!(Error, f, {
    Error::Header => write!(f, "pkt-line length is not four hex digits"),
    Error::Reserved => write!(f, "pkt-line length 0003 is reserved"),
    Error::PacketTooLong(n) => write!(f, "pkt-line length {n} is above {MAX_PACKET}"),
    Error::Truncated => f.write_str("incomplete Git protocol unit"),
    Error::Trailing => f.write_str("bytes after Git protocol unit"),
    Error::Unwritable => f.write_str("value cannot be written without changing it"),
    Error::Text => write!(f, "a line is not UTF-8 text on one line"),
    Error::ObjectId => write!(f, "an object id is not 40 or 64 hex digits"),
    Error::Syntax(what) => write!(f, "expected {what}"),
    Error::TooLong => write!(f, "a field or line is too long"),
    Error::TooMany => write!(f, "a list is too long"),
    Error::Remote(m) => write!(f, "the other side reported an error: {m}"),
});

/// An object id: 40 hex digits for SHA-1 or 64 for SHA-256, kept in lower
/// case. A value of this type always holds a valid one.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ObjectId(String);

impl ObjectId {
    /// Reads an object id. It returns `None` unless `s` is 40 or 64 hex
    /// digits. The protocol says both sides send lower case but must
    /// accept either, so upper-case digits are read and stored in lower
    /// case.
    pub fn parse(s: &str) -> Option<ObjectId> {
        let ok = (s.len() == SHA1_HEX_LEN || s.len() == SHA256_HEX_LEN)
            && s.bytes().all(|c| c.is_ascii_hexdigit());
        ok.then(|| ObjectId(s.to_ascii_lowercase()))
    }

    /// The all-zero id, SHA-256 long if `sha256` is set and SHA-1 long
    /// otherwise.
    pub fn zero(sha256: bool) -> ObjectId {
        ObjectId("0".repeat(if sha256 { SHA256_HEX_LEN } else { SHA1_HEX_LEN }))
    }

    /// Whether every digit is zero.
    pub fn is_zero(&self) -> bool {
        self.0.bytes().all(|c| c == b'0')
    }

    /// The hex digits.
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl std::fmt::Display for ObjectId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

/// A line this module does not know, kept as it came. `T` is the type
/// whose reader made it, such as [`ClientLine`]. Only that reader makes
/// one, and only that type's writer takes it, so writing it back reads
/// back the same. A line one reader did not know may mean something to
/// another, so it cannot move between them.
pub struct Unknown<T> {
    line: String,
    kind: std::marker::PhantomData<fn() -> T>,
}

impl<T> Unknown<T> {
    fn new(line: &str) -> Unknown<T> {
        Unknown {
            line: line.to_string(),
            kind: std::marker::PhantomData,
        }
    }

    /// The line, without its line feed.
    pub fn as_str(&self) -> &str {
        &self.line
    }
}

impl<T> Clone for Unknown<T> {
    fn clone(&self) -> Unknown<T> {
        Unknown::new(&self.line)
    }
}

impl<T> std::fmt::Debug for Unknown<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_tuple("Unknown").field(&self.line).finish()
    }
}

impl<T> PartialEq for Unknown<T> {
    fn eq(&self, other: &Unknown<T>) -> bool {
        self.line == other.line
    }
}

impl<T> Eq for Unknown<T> {}

impl<T> std::hash::Hash for Unknown<T> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.line.hash(state);
    }
}

/// One capability: a name and, for some, a value after `=`, such as
/// `agent=git/2.45.0` or `symref=HEAD:refs/heads/main`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Capability {
    /// The name, such as `ofs-delta`.
    pub name: String,
    /// The text after `=`, if there was one.
    pub value: Option<String>,
}

impl Capability {
    /// A capability with no value.
    pub fn new(name: &str) -> Capability {
        Capability {
            name: name.to_string(),
            value: None,
        }
    }

    /// A capability with a value.
    pub fn with_value(name: &str, value: &str) -> Capability {
        Capability {
            name: name.to_string(),
            value: Some(value.to_string()),
        }
    }

    fn parse(s: &str) -> Result<Capability, Error> {
        let (name, value) = match s.split_once('=') {
            Some((n, v)) => (n, Some(v)),
            None => (s, None),
        };
        if !is_key(name) {
            return Err(Error::Syntax("a capability name"));
        }
        Ok(Capability {
            name: field(name)?,
            value: value.map(field).transpose()?,
        })
    }

    fn token(&self, v0: bool) -> Result<String, Error> {
        let name = checked_key(&self.name)?;
        Ok(match &self.value {
            Some(value) => format!(
                "{name}={}",
                checked_text(value, if v0 { &[' '] } else { &[] }, MAX_TEXT)?
            ),
            None => name.to_string(),
        })
    }
}

/// The first capability in `list` named `name`.
pub fn find_capability<'a>(list: &'a [Capability], name: &str) -> Option<&'a Capability> {
    list.iter().find(|c| c.name == name)
}

/// The service a client asks for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Service {
    /// `git-upload-pack`: fetch and clone.
    UploadPack,
    /// `git-receive-pack`: push.
    ReceivePack,
    /// `git-upload-archive`: `git archive --remote`.
    UploadArchive,
}

impl Service {
    /// The service's name on the wire.
    pub fn name(self) -> &'static str {
        match self {
            Service::UploadPack => "git-upload-pack",
            Service::ReceivePack => "git-receive-pack",
            Service::UploadArchive => "git-upload-archive",
        }
    }

    /// The service with this name.
    pub fn from_name(name: &str) -> Option<Service> {
        match name {
            "git-upload-pack" => Some(Service::UploadPack),
            "git-receive-pack" => Some(Service::ReceivePack),
            "git-upload-archive" => Some(Service::UploadArchive),
            _ => None,
        }
    }
}

/// The first packet a `git://` client sends: which service, which
/// repository, and on which host.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProtoRequest {
    /// The service asked for.
    pub service: Service,
    /// The repository's path, such as `/project.git`.
    pub path: String,
    /// The host the client connected to, with `:port` if it gave one.
    pub host: Option<String>,
    /// Extra parameters, such as `version=2`.
    pub extra: Vec<String>,
}

impl ProtoRequest {
    fn parse_prefix(b: &[u8]) -> Result<Option<(ProtoRequest, usize)>, Error> {
        match Pkt::parse(b)? {
            None => Ok(None),
            Some((Pkt::Data(d), used)) => Ok(Some((ProtoRequest::from_data(d)?, used))),
            Some(_) => Err(Error::Syntax("a request line")),
        }
    }

    /// Reads a request from a packet's data.
    pub fn from_data(d: &[u8]) -> Result<ProtoRequest, Error> {
        if d.len() > MAX_DATA {
            return Err(Error::TooLong);
        }
        let sp = d
            .iter()
            .position(|&c| c == b' ')
            .ok_or(Error::Syntax("a request line"))?;
        let service = Service::from_name(text(&d[..sp])?).ok_or(Error::Syntax("a service name"))?;
        let rest = &d[sp + 1..];
        let (path, mut rest) = until_nul(rest)?;
        let mut req = ProtoRequest {
            service,
            path: field(utf8(path)?)?,
            host: None,
            extra: Vec::new(),
        };
        if let Some(h) = rest.strip_prefix(b"host=") {
            let (host, after) = until_nul(h)?;
            req.host = Some(field(utf8(host)?)?);
            rest = after;
        }
        if let Some((&first, mut params)) = rest.split_first() {
            if first != 0 {
                return Err(Error::Syntax("a NUL before extra parameters"));
            }
            // After that NUL comes at least one parameter, and none is empty.
            if params.is_empty() {
                return Err(Error::Syntax("an extra parameter"));
            }
            while !params.is_empty() {
                let (p, after) = until_nul(params)?;
                if p.is_empty() {
                    return Err(Error::Syntax("an extra parameter"));
                }
                if req.extra.len() >= MAX_CAPABILITIES {
                    return Err(Error::TooMany);
                }
                req.extra.push(field(utf8(p)?)?);
                params = after;
            }
        }
        Ok(req)
    }

    /// The protocol version the client asks for with `version=N`, if any.
    /// As in Git's server, only `0`, `1` and `2` count, written just so,
    /// and if the client sent more than one of them the highest counts.
    pub fn version(&self) -> Option<u32> {
        let v = |p: &String| match p.strip_prefix("version=")? {
            "0" => Some(0),
            "1" => Some(1),
            "2" => Some(2),
            _ => None,
        };
        self.extra.iter().filter_map(v).max()
    }

    /// Builds the complete request packet. Refuses NULs, empty extra
    /// parameters, and fields or lists beyond their limits.
    pub fn to_packet(&self) -> Result<Packet, Error> {
        if self.extra.len() > MAX_CAPABILITIES {
            return Err(Error::Unwritable);
        }
        let mut text = format!("{} {}\0", self.service.name(), checked_nul(&self.path)?);
        if let Some(host) = &self.host {
            text.push_str("host=");
            text.push_str(checked_nul(host)?);
            text.push('\0');
        }
        if !self.extra.is_empty() {
            text.push('\0');
        }
        for parameter in &self.extra {
            let parameter = checked_nul(parameter)?;
            if parameter.is_empty()
                || text.len().saturating_add(parameter.len()).saturating_add(1) > MAX_DATA
            {
                return Err(Error::Unwritable);
            }
            text.push_str(parameter);
            text.push('\0');
        }
        if text.len() > MAX_DATA {
            return Err(Error::Unwritable);
        }
        Ok(Packet::Data(text.into_bytes()))
    }

    fn encode(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        self.to_packet()?.write(out).map_err(|_| Error::Unwritable)
    }
}

/// A smart HTTP service announcement followed by a flush packet.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ServiceHeader(
    /// The service announced by the HTTP response.
    pub Service,
);

impl ServiceHeader {
    fn parse_prefix(bytes: &[u8]) -> Result<Option<(Self, usize)>, Error> {
        let Some((packets, used)) = until_flush(bytes, true)? else {
            return Ok(None);
        };
        let [packet] = packets.as_slice() else {
            return Err(Error::Syntax("one service line"));
        };
        let text = line(data_of(packet)?)?;
        let name = text
            .strip_prefix("# service=")
            .ok_or(Error::Syntax("# service="))?;
        let service = Service::from_name(name).ok_or(Error::Syntax("a service name"))?;
        Ok(Some((Self(service), used)))
    }

    fn encode(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        Packet::text(&format!("# service={}", self.0.name())).write(out)?;
        Packet::Flush.write(out)?;
        Ok(())
    }
}

/// One ref in a version 0 or 1 advertisement. A name ending in `^{}`
/// gives the object an annotated tag points at.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdvertisedRef {
    /// The object the ref points at.
    pub id: ObjectId,
    /// The ref's name, such as `refs/heads/main`.
    pub name: String,
}

/// What a version 0 or 1 server sends first: its refs, its capabilities,
/// and the commits where a shallow repository stops.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Advertisement {
    /// Whether it starts with `version 1`.
    pub version_1: bool,
    /// The refs, in order.
    pub refs: Vec<AdvertisedRef>,
    /// The capabilities, sent after the first ref.
    pub capabilities: Vec<Capability>,
    /// The `shallow` lines.
    pub shallow: Vec<ObjectId>,
}

impl Advertisement {
    fn parse_prefix(b: &[u8]) -> Result<Option<(Advertisement, usize)>, Error> {
        let Some((packets, used)) = until_flush(b, true)? else {
            return Ok(None);
        };
        Ok(Some((Advertisement::read(&packets)?, used)))
    }

    /// Reads an advertisement from its packets, not counting the flush.
    /// Every object id must be as long as the `object-format` capability
    /// says: 40 hex digits without one or with `sha1`, and 64 with
    /// `sha256`.
    pub fn from_packets(packets: &[Packet]) -> Result<Advertisement, Error> {
        if packets.len() > MAX_MESSAGE_PACKETS {
            return Err(Error::TooMany);
        }
        Advertisement::read(&packets.iter().map(Pkt::of).collect::<Vec<_>>())
    }

    fn read(packets: &[Pkt<'_>]) -> Result<Advertisement, Error> {
        any_remote(packets)?;
        let mut ad = Advertisement::default();
        let mut rest = packets;
        if let Some((p, more)) = rest.split_first()
            && strip_lf(data_of(p)?) == b"version 1"
        {
            ad.version_1 = true;
            rest = more;
        }
        let mut no_refs = false;
        if let Some((p, more)) = rest.split_first() {
            let d = strip_lf(data_of(p)?);
            // A writer adds a line feed, so the whole line must leave room.
            if d.len() > MAX_LINE {
                return Err(Error::TooLong);
            }
            let (head, caps) = match d.iter().position(|&c| c == 0) {
                Some(n) => (&d[..n], Some(&d[n + 1..])),
                None => (d, None),
            };
            let head = text(head)?;
            if let Some(c) = caps {
                ad.capabilities = parse_caps(text(c)?)?;
            }
            let r = ref_line(head)?;
            // Git takes this line to mean "no refs" only with a zero id.
            // With any other id it is an ordinary ref.
            if r.name == "capabilities^{}" && r.id.is_zero() {
                no_refs = true;
            } else {
                ad.refs.push(r);
            }
            rest = more;
        }
        for p in rest {
            let s = line(data_of(p)?)?;
            if let Some(id) = s.strip_prefix("shallow ") {
                if ad.shallow.len() >= MAX_ITEMS {
                    return Err(Error::TooMany);
                }
                ad.shallow.push(oid(id)?);
            } else if no_refs || !ad.shallow.is_empty() {
                return Err(Error::Syntax("a shallow line"));
            } else {
                if ad.refs.len() >= MAX_ITEMS {
                    return Err(Error::TooMany);
                }
                ad.refs.push(ref_line(s)?);
            }
        }
        if let Some(n) = id_len(&ad.capabilities)
            && ad
                .refs
                .iter()
                .map(|r| &r.id)
                .chain(&ad.shallow)
                .any(|id| id.as_str().len() != n)
        {
            return Err(Error::ObjectId);
        }
        Ok(ad)
    }

    /// The first capability named `name`.
    pub fn capability(&self, name: &str) -> Option<&Capability> {
        find_capability(&self.capabilities, name)
    }

    fn encode(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        if self.refs.len() > MAX_ITEMS || self.shallow.len() > MAX_ITEMS {
            return Err(Error::Unwritable);
        }
        let length = id_len(&self.capabilities);
        let fits = |id: &ObjectId| length.is_none_or(|n| id.as_str().len() == n);
        if self.refs.iter().any(|r| !fits(&r.id))
            || self.shallow.iter().any(|id| !fits(id))
            || self
                .refs
                .first()
                .is_some_and(|r| r.id.is_zero() && r.name == "capabilities^{}")
        {
            return Err(Error::Unwritable);
        }
        if self.version_1 {
            Packet::text("version 1").write(out)?;
        }
        let mut first = match self.refs.first() {
            Some(reference) => format!(
                "{} {}\0",
                reference.id,
                checked_text(&reference.name, &[], MAX_TEXT)?
            ),
            None => format!(
                "{} capabilities^{{}}\0",
                ObjectId::zero(length == Some(SHA256_HEX_LEN))
            ),
        };
        push_caps(&mut first, &self.capabilities, "")?;
        Packet::text(&first).write(out)?;
        for reference in self.refs.iter().skip(1) {
            Packet::text(&format!(
                "{} {}",
                reference.id,
                checked_text(&reference.name, &[], MAX_TEXT)?
            ))
            .write(out)?;
        }
        for id in &self.shallow {
            Packet::text(&format!("shallow {id}")).write(out)?;
        }
        Packet::Flush.write(out)?;
        Ok(())
    }
}

/// What a version 2 server sends first: `version 2` and one capability
/// per line, such as `ls-refs` or `fetch=shallow`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CapabilityAdvertisement {
    /// The capabilities, in order.
    pub capabilities: Vec<Capability>,
}

impl CapabilityAdvertisement {
    fn parse_prefix(b: &[u8]) -> Result<Option<(CapabilityAdvertisement, usize)>, Error> {
        let Some((packets, used)) = until_flush(b, true)? else {
            return Ok(None);
        };
        Ok(Some((CapabilityAdvertisement::read(&packets)?, used)))
    }

    /// Reads an advertisement from its packets, not counting the flush.
    pub fn from_packets(packets: &[Packet]) -> Result<CapabilityAdvertisement, Error> {
        if packets.len() > MAX_MESSAGE_PACKETS {
            return Err(Error::TooMany);
        }
        CapabilityAdvertisement::read(&packets.iter().map(Pkt::of).collect::<Vec<_>>())
    }

    fn read(packets: &[Pkt<'_>]) -> Result<CapabilityAdvertisement, Error> {
        any_remote(packets)?;
        let Some((first, rest)) = packets.split_first() else {
            return Err(Error::Syntax("version 2"));
        };
        let s = line(data_of(first)?)?;
        if s != "version 2" {
            return Err(Error::Syntax("version 2"));
        }
        if rest.len() > MAX_CAPABILITIES {
            return Err(Error::TooMany);
        }
        let capabilities = rest
            .iter()
            .map(|p| Capability::parse(line(data_of(p)?)?))
            .collect::<Result<_, _>>()?;
        Ok(CapabilityAdvertisement { capabilities })
    }

    /// The first capability named `name`.
    pub fn capability(&self, name: &str) -> Option<&Capability> {
        find_capability(&self.capabilities, name)
    }

    fn encode(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        Packet::text("version 2").write(out)?;
        write_caps_v2(out, &self.capabilities)?;
        Packet::Flush.write(out)?;
        Ok(())
    }
}

/// A version 2 command: its name, the capabilities the client uses with
/// it, and its arguments, one per line.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Command {
    /// The command, such as `ls-refs` or `fetch`.
    pub name: String,
    /// Capabilities sent with the command, such as `agent=git/2.45.0`.
    pub capabilities: Vec<Capability>,
    /// The arguments, each without its line feed.
    pub args: Vec<String>,
}

impl Command {
    /// The arguments read as `ls-refs` arguments. More than
    /// [`MAX_ITEMS`] is an error, as in a request read from bytes.
    pub fn ls_refs_args(&self) -> Result<Vec<LsRefsArg>, Error> {
        if self.args.len() > MAX_ITEMS {
            return Err(Error::TooMany);
        }
        self.args
            .iter()
            .map(|a| LsRefsArg::parse_line(checked_line(a)?))
            .collect()
    }

    /// The arguments read as `fetch` arguments. More than [`MAX_ITEMS`]
    /// is an error, as in a request read from bytes. So is `deepen` with
    /// `deepen-since` or `deepen-not`, which gitprotocol-v2 says cannot be
    /// used together.
    pub fn fetch_args(&self) -> Result<Vec<ClientLine>, Error> {
        if self.args.len() > MAX_ITEMS {
            return Err(Error::TooMany);
        }
        let args = self
            .args
            .iter()
            .map(|a| ClientLine::parse_line(checked_line(a)?))
            .collect::<Result<Vec<_>, _>>()?;
        let deepen = args.iter().any(|a| matches!(a, ClientLine::Deepen(_)));
        if deepen
            && args
                .iter()
                .any(|a| matches!(a, ClientLine::DeepenSince(_) | ClientLine::DeepenNot(_)))
        {
            return Err(Error::Syntax("deepen without deepen-since or deepen-not"));
        }
        Ok(args)
    }
}

/// One version 2 request.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum V2Request {
    /// A lone flush packet: the client is done.
    Empty,
    /// A command.
    Command(Command),
}

impl V2Request {
    fn parse_prefix(b: &[u8]) -> Result<Option<(V2Request, usize)>, Error> {
        let Some((packets, used)) = until_flush(b, false)? else {
            return Ok(None);
        };
        Ok(Some((V2Request::read(&packets)?, used)))
    }

    /// Reads a request from its packets, not counting the flush. The
    /// delimiter packet before the arguments may be left out when there
    /// are none.
    pub fn from_packets(packets: &[Packet]) -> Result<V2Request, Error> {
        if packets.len() > MAX_MESSAGE_PACKETS {
            return Err(Error::TooMany);
        }
        V2Request::read(&packets.iter().map(Pkt::of).collect::<Vec<_>>())
    }

    fn read(packets: &[Pkt<'_>]) -> Result<V2Request, Error> {
        let Some((first, rest)) = packets.split_first() else {
            return Ok(V2Request::Empty);
        };
        let s = line(data_of(first)?)?;
        let name = s
            .strip_prefix("command=")
            .ok_or(Error::Syntax("command="))?;
        if !is_key(name) {
            return Err(Error::Syntax("a command name"));
        }
        let mut cmd = Command {
            name: field(name)?,
            capabilities: Vec::new(),
            args: Vec::new(),
        };
        let mut in_args = false;
        for p in rest {
            match p {
                Pkt::Delim if !in_args => in_args = true,
                Pkt::Data(d) => {
                    let s = line(d)?;
                    if in_args {
                        if cmd.args.len() >= MAX_ITEMS {
                            return Err(Error::TooMany);
                        }
                        cmd.args.push(s.to_string());
                    } else {
                        if cmd.capabilities.len() >= MAX_CAPABILITIES {
                            return Err(Error::TooMany);
                        }
                        cmd.capabilities.push(Capability::parse(s)?);
                    }
                }
                _ => return Err(Error::Syntax("a data packet")),
            }
        }
        Ok(V2Request::Command(cmd))
    }

    fn encode(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        if let Self::Command(command) = self {
            if command.args.len() > MAX_ITEMS {
                return Err(Error::Unwritable);
            }
            let name = checked_key(&command.name)?;
            Packet::text(&format!("command={name}")).write(out)?;
            write_caps_v2(out, &command.capabilities)?;
            Packet::Delim.write(out)?;
            for argument in &command.args {
                Packet::text(checked_text(argument, &[], MAX_LINE)?).write(out)?;
            }
        }
        Packet::Flush.write(out)?;
        Ok(())
    }
}

/// One `ls-refs` argument.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LsRefsArg {
    /// `symrefs`: say where symbolic refs point.
    Symrefs,
    /// `peel`: say what annotated tags point at.
    Peel,
    /// `ref-prefix <prefix>`: only refs whose names start with this.
    RefPrefix(String),
    /// `unborn`: list HEAD even when its branch has no commits.
    Unborn,
    /// Any other argument.
    Other(Unknown<LsRefsArg>),
}

impl LsRefsArg {
    fn read(data: &[u8]) -> Result<Self, Error> {
        Self::parse_line(line(data)?)
    }

    fn parse_line(s: &str) -> Result<LsRefsArg, Error> {
        Ok(match s {
            "symrefs" => LsRefsArg::Symrefs,
            "peel" => LsRefsArg::Peel,
            "unborn" => LsRefsArg::Unborn,
            _ => match s.strip_prefix("ref-prefix ") {
                Some(p) => LsRefsArg::RefPrefix(field(p)?),
                None => LsRefsArg::Other(Unknown::new(s)),
            },
        })
    }

    fn encode_line(&self) -> Result<String, Error> {
        Ok(match self {
            LsRefsArg::Symrefs => "symrefs".to_string(),
            LsRefsArg::Peel => "peel".to_string(),
            LsRefsArg::Unborn => "unborn".to_string(),
            LsRefsArg::RefPrefix(p) => format!("ref-prefix {}", checked_text(p, &[], MAX_TEXT)?),
            LsRefsArg::Other(u) => u.line.clone(),
        })
    }
}

/// One line of `ls-refs` output, or of a `wanted-refs` section:
/// `<id> <name>`, then optional attributes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LsRef {
    /// The object the ref points at, or `None` for `unborn`: HEAD names a
    /// branch with no commits yet.
    pub id: Option<ObjectId>,
    /// The ref's name.
    pub name: String,
    /// Where a symbolic ref points, sent for `symrefs`.
    pub symref_target: Option<String>,
    /// What an annotated tag points at, sent for `peel`.
    pub peeled: Option<ObjectId>,
}

impl LsRef {
    fn read(data: &[u8]) -> Result<LsRef, Error> {
        let s = line(data)?;
        let mut parts = s.split(' ');
        let first = parts.next().unwrap_or("");
        let name = parts.next().ok_or(Error::Syntax("a ref line"))?;
        let id = if first == "unborn" {
            None
        } else {
            Some(oid(first)?)
        };
        let mut r = LsRef {
            id,
            name: field(name)?,
            symref_target: None,
            peeled: None,
        };
        for a in parts {
            if let Some(t) = a.strip_prefix("symref-target:") {
                r.symref_target = Some(field(t)?);
            } else if let Some(p) = a.strip_prefix("peeled:") {
                r.peeled = Some(oid(p)?);
            }
        }
        Ok(r)
    }

    fn encode_line(&self) -> Result<String, Error> {
        let mut s = match &self.id {
            Some(id) => format!("{id} "),
            None => "unborn ".to_string(),
        };
        s.push_str(checked_text(&self.name, &[' '], MAX_TEXT)?);
        if let Some(t) = &self.symref_target {
            s.push_str(" symref-target:");
            s.push_str(checked_text(t, &[' '], MAX_TEXT)?);
        }
        if let Some(p) = &self.peeled {
            s.push_str(" peeled:");
            s.push_str(p.as_str());
        }
        Ok(s)
    }
}

/// One line a client sends while fetching: a version 0 upload request or
/// negotiation line, or a version 2 `fetch` argument.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ClientLine {
    /// `want <id>`. In version 0 the first one carries the capabilities
    /// the client chose.
    Want {
        /// The object wanted.
        id: ObjectId,
        /// The capabilities, empty after the first `want`.
        capabilities: Vec<Capability>,
    },
    /// `want-ref <ref>` (version 2).
    WantRef(String),
    /// `have <id>`: the client has this object.
    Have(ObjectId),
    /// `done`: the client is ready for the pack.
    Done,
    /// `shallow <id>`: the client's history stops at this commit.
    Shallow(ObjectId),
    /// `deepen <depth>`.
    Deepen(u32),
    /// `deepen-since <timestamp>`.
    DeepenSince(u64),
    /// `deepen-not <ref>`.
    DeepenNot(String),
    /// `deepen-relative` (version 2).
    DeepenRelative,
    /// `filter <filter-spec>`, such as `blob:none`.
    Filter(String),
    /// `thin-pack` (version 2).
    ThinPack,
    /// `no-progress` (version 2).
    NoProgress,
    /// `include-tag` (version 2).
    IncludeTag,
    /// `ofs-delta` (version 2).
    OfsDelta,
    /// `sideband-all` (version 2).
    SidebandAll,
    /// `wait-for-done` (version 2).
    WaitForDone,
    /// `packfile-uris <protocols>` (version 2).
    PackfileUris(String),
    /// Any other line.
    Other(Unknown<ClientLine>),
}

impl ClientLine {
    fn read(data: &[u8]) -> Result<ClientLine, Error> {
        ClientLine::parse_line(line(data)?)
    }

    fn parse_line(s: &str) -> Result<ClientLine, Error> {
        Ok(match s {
            "done" => ClientLine::Done,
            "deepen-relative" => ClientLine::DeepenRelative,
            "thin-pack" => ClientLine::ThinPack,
            "no-progress" => ClientLine::NoProgress,
            "include-tag" => ClientLine::IncludeTag,
            "ofs-delta" => ClientLine::OfsDelta,
            "sideband-all" => ClientLine::SidebandAll,
            "wait-for-done" => ClientLine::WaitForDone,
            _ => {
                if let Some(rest) = s.strip_prefix("want ") {
                    let (id, caps) = rest.split_once(' ').unwrap_or((rest, ""));
                    ClientLine::Want {
                        id: oid(id)?,
                        capabilities: parse_caps(caps)?,
                    }
                } else if let Some(r) = s.strip_prefix("want-ref ") {
                    ClientLine::WantRef(field(r)?)
                } else if let Some(id) = s.strip_prefix("have ") {
                    ClientLine::Have(oid(id)?)
                } else if let Some(id) = s.strip_prefix("shallow ") {
                    ClientLine::Shallow(oid(id)?)
                } else if let Some(n) = s.strip_prefix("deepen ") {
                    ClientLine::Deepen(number(n)?)
                } else if let Some(t) = s.strip_prefix("deepen-since ") {
                    ClientLine::DeepenSince(number(t)?)
                } else if let Some(r) = s.strip_prefix("deepen-not ") {
                    ClientLine::DeepenNot(field(r)?)
                } else if let Some(f) = s.strip_prefix("filter ") {
                    ClientLine::Filter(field(f)?)
                } else if let Some(p) = s.strip_prefix("packfile-uris ") {
                    ClientLine::PackfileUris(field(p)?)
                } else {
                    ClientLine::Other(Unknown::new(s))
                }
            }
        })
    }

    fn encode_line(&self) -> Result<String, Error> {
        Ok(match self {
            ClientLine::Want { id, capabilities } => {
                let mut s = format!("want {id}");
                push_caps(&mut s, capabilities, " ")?;
                s
            }
            ClientLine::WantRef(r) => format!("want-ref {}", checked_text(r, &[], MAX_TEXT)?),
            ClientLine::Have(id) => format!("have {id}"),
            ClientLine::Done => "done".to_string(),
            ClientLine::Shallow(id) => format!("shallow {id}"),
            ClientLine::Deepen(n) => format!("deepen {n}"),
            ClientLine::DeepenSince(t) => format!("deepen-since {t}"),
            ClientLine::DeepenNot(r) => format!("deepen-not {}", checked_text(r, &[], MAX_TEXT)?),
            ClientLine::DeepenRelative => "deepen-relative".to_string(),
            ClientLine::Filter(f) => format!("filter {}", checked_text(f, &[], MAX_TEXT)?),
            ClientLine::ThinPack => "thin-pack".to_string(),
            ClientLine::NoProgress => "no-progress".to_string(),
            ClientLine::IncludeTag => "include-tag".to_string(),
            ClientLine::OfsDelta => "ofs-delta".to_string(),
            ClientLine::SidebandAll => "sideband-all".to_string(),
            ClientLine::WaitForDone => "wait-for-done".to_string(),
            ClientLine::PackfileUris(p) => {
                format!("packfile-uris {}", checked_text(p, &[], MAX_TEXT)?)
            }
            ClientLine::Other(u) => u.line.clone(),
        })
    }
}

/// What an `ACK` adds after the object id in version 0 multi-ack modes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AckStatus {
    /// `continue` (`multi_ack`).
    Continue,
    /// `common` (`multi_ack_detailed`).
    Common,
    /// `ready` (`multi_ack_detailed`).
    Ready,
}

impl AckStatus {
    fn name(self) -> &'static str {
        match self {
            AckStatus::Continue => "continue",
            AckStatus::Common => "common",
            AckStatus::Ready => "ready",
        }
    }
}

/// A section header in a version 2 `fetch` response.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Section {
    /// `acknowledgments`.
    Acknowledgments,
    /// `shallow-info`.
    ShallowInfo,
    /// `wanted-refs`.
    WantedRefs,
    /// `packfile-uris`.
    PackfileUris,
    /// `packfile`: side-band packets follow.
    Packfile,
}

impl Section {
    /// The header's text.
    pub fn name(self) -> &'static str {
        match self {
            Section::Acknowledgments => "acknowledgments",
            Section::ShallowInfo => "shallow-info",
            Section::WantedRefs => "wanted-refs",
            Section::PackfileUris => "packfile-uris",
            Section::Packfile => "packfile",
        }
    }

    fn from_name(s: &str) -> Option<Section> {
        [
            Section::Acknowledgments,
            Section::ShallowInfo,
            Section::WantedRefs,
            Section::PackfileUris,
            Section::Packfile,
        ]
        .into_iter()
        .find(|x| x.name() == s)
    }
}

/// One line a server sends while a client fetches.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ServerLine {
    /// `NAK`: no object in common yet.
    Nak,
    /// `ACK <id>`, with a status in version 0 multi-ack modes.
    Ack {
        /// An object both sides have.
        id: ObjectId,
        /// The status, if any.
        status: Option<AckStatus>,
    },
    /// `ready` (version 2): the server can send a pack.
    Ready,
    /// `shallow <id>`: the client's history will stop at this commit.
    Shallow(ObjectId),
    /// `unshallow <id>`: this commit's parents will be sent.
    Unshallow(ObjectId),
    /// A version 2 section header.
    Section(Section),
    /// `ERR <message>`: the server gives up.
    Error(String),
    /// Any other line, such as a `wanted-refs` or `packfile-uris` entry.
    Other(Unknown<ServerLine>),
}

impl ServerLine {
    fn read(data: &[u8]) -> Result<ServerLine, Error> {
        let s = line(data)?;
        if let Some(section) = Section::from_name(s) {
            return Ok(ServerLine::Section(section));
        }
        Ok(match s {
            "NAK" => ServerLine::Nak,
            "ready" => ServerLine::Ready,
            _ => {
                if let Some(rest) = s.strip_prefix("ACK ") {
                    let (id, status) = match rest.split_once(' ') {
                        None => (rest, None),
                        Some((id, "continue")) => (id, Some(AckStatus::Continue)),
                        Some((id, "common")) => (id, Some(AckStatus::Common)),
                        Some((id, "ready")) => (id, Some(AckStatus::Ready)),
                        Some(_) => return Err(Error::Syntax("an ACK status")),
                    };
                    ServerLine::Ack {
                        id: oid(id)?,
                        status,
                    }
                } else if let Some(id) = s.strip_prefix("shallow ") {
                    ServerLine::Shallow(oid(id)?)
                } else if let Some(id) = s.strip_prefix("unshallow ") {
                    ServerLine::Unshallow(oid(id)?)
                } else if let Some(m) = s.strip_prefix("ERR ") {
                    ServerLine::Error(field(m)?)
                } else {
                    ServerLine::Other(Unknown::new(s))
                }
            }
        })
    }

    fn encode_line(&self) -> Result<String, Error> {
        Ok(match self {
            ServerLine::Nak => "NAK".to_string(),
            ServerLine::Ack { id, status: None } => format!("ACK {id}"),
            ServerLine::Ack {
                id,
                status: Some(s),
            } => format!("ACK {id} {}", s.name()),
            ServerLine::Ready => "ready".to_string(),
            ServerLine::Shallow(id) => format!("shallow {id}"),
            ServerLine::Unshallow(id) => format!("unshallow {id}"),
            ServerLine::Section(s) => s.name().to_string(),
            ServerLine::Error(m) => format!("ERR {}", checked_text(m, &[], MAX_TEXT)?),
            ServerLine::Other(u) => u.line.clone(),
        })
    }
}

/// A side-band stream: the first byte of each data packet says which.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sideband {
    /// 1: packfile bytes.
    Pack,
    /// 2: progress text for the user's terminal.
    Progress,
    /// 3: an error message; the transfer has failed.
    Error,
}

impl Sideband {
    /// The band's number on the wire.
    pub fn code(self) -> u8 {
        match self {
            Sideband::Pack => 1,
            Sideband::Progress => 2,
            Sideband::Error => 3,
        }
    }

    /// The band with this number.
    pub fn from_code(c: u8) -> Option<Sideband> {
        match c {
            1 => Some(Sideband::Pack),
            2 => Some(Sideband::Progress),
            3 => Some(Sideband::Error),
            _ => None,
        }
    }
}

/// Splits a side-band data packet into its band and payload.
pub fn split_band(data: &[u8]) -> Result<(Sideband, &[u8]), Error> {
    let (&c, rest) = data.split_first().ok_or(Error::Syntax("a band byte"))?;
    Ok((
        Sideband::from_code(c).ok_or(Error::Syntax("band 1, 2 or 3"))?,
        rest,
    ))
}

/// `payload` as side-band packets on `band`, each at most `packet_max`
/// bytes long, header included: [`SIDE_BAND_PACKET`] for `side-band` and
/// [`SIDE_BAND_64K_PACKET`] for `side-band-64k`. A value out of that
/// range is brought into it, so the packets add at most one byte in 199
/// to the payload. An empty payload gives no packets.
pub fn band_packets(
    band: Sideband,
    payload: &[u8],
    packet_max: usize,
) -> impl Iterator<Item = Packet> + '_ {
    let chunk = packet_max.clamp(SIDE_BAND_PACKET, SIDE_BAND_64K_PACKET) - HEADER_LEN - 1;
    payload.chunks(chunk).map(move |piece| {
        let mut data = Vec::with_capacity(piece.len() + 1);
        data.push(band.code());
        data.extend_from_slice(piece);
        Packet::Data(data)
    })
}

/// A side-band payload or control packet returned by [`Bands`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Band {
    /// A data packet's payload and its band.
    Data(Sideband, Vec<u8>),
    /// A flush packet: the end of the pack.
    Flush,
    /// A delimiter packet.
    Delim,
    /// A response-end packet.
    ResponseEnd,
}

/// Reads side-band packets without holding input bytes. Switch a packet
/// stream with `stream.swap(Bands)` after the packfile section begins.
#[derive(Clone, Copy, Debug, Default)]
pub struct Bands;

impl Decode for Bands {
    type Item = Band;
    type Error = Error;
    const NAME: &'static str = "Git side-band";

    fn capacity(&self) -> usize {
        MAX_PACKET
    }

    fn decode(&mut self, input: &[u8], _eof: bool) -> Result<Step<Band>, Error> {
        let Some((packet, used)) = Pkt::parse(input)? else {
            return Ok(Step::Need);
        };
        let item = match packet {
            Pkt::Flush => Band::Flush,
            Pkt::Delim => Band::Delim,
            Pkt::ResponseEnd => Band::ResponseEnd,
            Pkt::Data(data) => {
                let (band, payload) = split_band(data)?;
                Band::Data(band, payload.to_vec())
            }
        };
        Ok(Step::Item(item, used))
    }
}

/// The packets before the first flush, borrowed from `b`, and how many
/// bytes up to and including it. In a message from a server, `errors`,
/// an `ERR` line ends the message at once, as gitprotocol-pack says.
fn until_flush(b: &[u8], errors: bool) -> Result<Option<(Vec<Pkt<'_>>, usize)>, Error> {
    let mut at = 0;
    let mut packets = Vec::new();
    loop {
        match Pkt::parse(&b[at..])? {
            None => return Ok(None),
            Some((Pkt::Flush, used)) => return Ok(Some((packets, at + used))),
            Some((p, used)) => {
                if let Pkt::Data(d) = p
                    && errors
                {
                    remote(d)?;
                }
                if packets.len() >= MAX_MESSAGE_PACKETS {
                    return Err(Error::TooMany);
                }
                packets.push(p);
                at += used;
            }
        }
    }
}

fn data_of<'a>(p: &Pkt<'a>) -> Result<&'a [u8], Error> {
    match *p {
        Pkt::Data(d) => Ok(d),
        _ => Err(Error::Syntax("a data packet")),
    }
}

/// The first `ERR` line among `packets`, as an error.
fn any_remote(packets: &[Pkt<'_>]) -> Result<(), Error> {
    packets.iter().try_for_each(|p| {
        if let Pkt::Data(d) = p {
            remote(d)
        } else {
            Ok(())
        }
    })
}

/// How long an advertisement's ids are, by its `object-format`
/// capability, or `None` for a format this module does not know.
fn id_len(caps: &[Capability]) -> Option<usize> {
    match find_capability(caps, "object-format") {
        None => Some(SHA1_HEX_LEN),
        Some(c) => match c.value.as_deref() {
            Some("sha1") => Some(SHA1_HEX_LEN),
            Some("sha256") => Some(SHA256_HEX_LEN),
            _ => None,
        },
    }
}

fn strip_lf(b: &[u8]) -> &[u8] {
    b.strip_suffix(b"\n").unwrap_or(b)
}

fn text(b: &[u8]) -> Result<&str, Error> {
    checked_line(utf8(b)?)
}

fn utf8(b: &[u8]) -> Result<&str, Error> {
    std::str::from_utf8(b).map_err(|_| Error::Text)
}

/// `s`, if it can be one line.
fn checked_line(s: &str) -> Result<&str, Error> {
    if s.contains(['\0', '\n']) {
        return Err(Error::Text);
    }
    if s.len() > MAX_LINE {
        return Err(Error::TooLong);
    }
    Ok(s)
}

/// A packet's data as one line of text, with one line feed taken off the
/// end.
fn line(data: &[u8]) -> Result<&str, Error> {
    text(strip_lf(data))
}

fn field(s: &str) -> Result<String, Error> {
    if s.len() > MAX_TEXT {
        return Err(Error::TooLong);
    }
    Ok(s.to_string())
}

fn oid(s: &str) -> Result<ObjectId, Error> {
    ObjectId::parse(s).ok_or(Error::ObjectId)
}

fn number<T: std::str::FromStr>(s: &str) -> Result<T, Error> {
    if s.is_empty() || !s.bytes().all(|c| c.is_ascii_digit()) {
        return Err(Error::Syntax("a number"));
    }
    s.parse().map_err(|_| Error::Syntax("a number"))
}

/// A packet's data as an error, if it is an `ERR` line. The message
/// need not be UTF-8 text: the other side has given up either way.
fn remote(d: &[u8]) -> Result<(), Error> {
    match strip_lf(d).strip_prefix(b"ERR ") {
        Some(m) => Err(Error::Remote(
            clipped_text(
                &String::from_utf8_lossy(&m[..m.len().min(MAX_TEXT + 3)]),
                MAX_TEXT,
            )
            .to_string(),
        )),
        None => Ok(()),
    }
}

/// The bytes before the next NUL, and those after it.
fn until_nul(b: &[u8]) -> Result<(&[u8], &[u8]), Error> {
    let n = b
        .iter()
        .position(|&c| c == 0)
        .ok_or(Error::Syntax("a NUL"))?;
    Ok((&b[..n], &b[n + 1..]))
}

/// `<id> <name>`, as in a version 0 advertisement.
fn ref_line(s: &str) -> Result<AdvertisedRef, Error> {
    let (id, name) = s.split_once(' ').ok_or(Error::Syntax("a ref line"))?;
    Ok(AdvertisedRef {
        id: oid(id)?,
        name: field(name)?,
    })
}

/// A version 0 capability list: names split at spaces.
fn parse_caps(s: &str) -> Result<Vec<Capability>, Error> {
    let mut caps = Vec::new();
    for t in s.split(' ').filter(|t| !t.is_empty()) {
        if caps.len() >= MAX_CAPABILITIES {
            return Err(Error::TooMany);
        }
        caps.push(Capability::parse(t)?);
    }
    Ok(caps)
}

fn push_caps(out: &mut String, caps: &[Capability], first_sep: &str) -> Result<(), Error> {
    if caps.len() > MAX_CAPABILITIES {
        return Err(Error::Unwritable);
    }
    for (index, capability) in caps.iter().enumerate() {
        let token = capability.token(true)?;
        let separator = if index == 0 { first_sep } else { " " };
        if out
            .len()
            .saturating_add(separator.len())
            .saturating_add(token.len())
            > MAX_LINE
        {
            return Err(Error::Unwritable);
        }
        out.push_str(separator);
        out.push_str(&token);
    }
    Ok(())
}

fn write_caps_v2(out: &mut Vec<u8>, caps: &[Capability]) -> Result<(), Error> {
    if caps.len() > MAX_CAPABILITIES {
        return Err(Error::Unwritable);
    }
    for capability in caps {
        Packet::text(&capability.token(false)?).write(out)?;
    }
    Ok(())
}

/// Whether `s` is a key: a capability or command name, made of one or
/// more ASCII letters, digits, `-` and `_`.
fn is_key(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(is_key_byte)
}

fn is_key_byte(c: u8) -> bool {
    c.is_ascii_alphanumeric() || c == b'-' || c == b'_'
}

fn checked_key(text: &str) -> Result<&str, Error> {
    if text.len() > MAX_TEXT || !is_key(text) {
        return Err(Error::Unwritable);
    }
    Ok(text)
}

fn checked_nul(text: &str) -> Result<&str, Error> {
    if text.len() > MAX_TEXT || text.contains('\0') {
        return Err(Error::Unwritable);
    }
    Ok(text)
}

fn checked_text<'a>(text: &'a str, excluded: &[char], max: usize) -> Result<&'a str, Error> {
    if text.len() > max
        || text
            .chars()
            .any(|c| c == '\0' || c == '\n' || excluded.contains(&c))
    {
        return Err(Error::Unwritable);
    }
    Ok(text)
}

/// `s` cut to at most `max` bytes, at a character boundary.
fn clipped_text(s: &str, max: usize) -> &str {
    if s.len() <= max {
        return s;
    }
    let mut i = max;
    while !s.is_char_boundary(i) {
        i -= 1;
    }
    &s[..i]
}

macro_rules! message_wire {
    ($ty:ty, $parse_doc:literal, $write_doc:literal) => {
        impl Wire for $ty {
            type ParseError = Error;
            type WriteError = Error;

            #[doc = $parse_doc]
            /// Refuses incomplete or trailing packets and lists beyond their limits.
            fn parse(bytes: &[u8]) -> Result<Self, Error> {
                match Self::parse_prefix(bytes)? {
                    Some((value, used)) if used == bytes.len() => Ok(value),
                    Some(_) => Err(Error::Trailing),
                    None => Err(Error::Truncated),
                }
            }

            #[doc = $write_doc]
            /// Leaves the destination unchanged on error.
            fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
                let start = out.len();
                if self.encode(out).is_err() {
                    out.truncate(start);
                    return Err(Error::Unwritable);
                }
                Ok(())
            }
        }
    };
}
message_wire!(
    ProtoRequest,
    "Reads the initial git:// service request. Refuses non-data packets, unknown services, missing NUL separators, malformed host or extra parameters, and fields above MAX_TEXT. Line endings inside NUL-delimited fields are preserved.",
    "Appends the complete request packet. Refuses NULs, empty extra parameters, excessive fields or lists, and a request above MAX_DATA."
);
message_wire!(
    ServiceHeader,
    "Reads one smart HTTP service line followed by a flush. Refuses unknown services and any other packet layout.",
    "Appends the service announcement and flush. Every service value is representable."
);
message_wire!(
    Advertisement,
    "Reads a version 0 or 1 ref advertisement through its flush. Refuses malformed refs or capabilities, object IDs inconsistent with object-format, and refs after shallow lines. An ERR line returns Error::Remote immediately, even before a flush; its text is limited to MAX_TEXT. Each parse starts at the beginning. For incremental input, collect packets with [`Stream<Frames<Packet>>`](fictionet::stdlib::codec::Stream) and use [`Advertisement::from_packets`].",
    "Appends refs, capabilities, shallow lines, and a flush. Refuses invalid fields, conflicting object formats, a first ref that would become the empty-ref marker, and values beyond the reader limits. SHA-1 is the default object format."
);
message_wire!(
    CapabilityAdvertisement,
    "Reads version 2 and its capabilities through a flush. Refuses missing version 2 or malformed capabilities. An ERR line returns Error::Remote immediately, even before a flush; its text is limited to MAX_TEXT.",
    "Appends version 2, each capability, and a flush. Refuses malformed capability names or values and lists beyond MAX_CAPABILITIES."
);
message_wire!(
    V2Request,
    "Reads one version 2 request through its flush. A lone flush means Empty. Refuses missing command=, malformed capabilities, repeated delimiters, or control packets in arguments. The delimiter may be omitted when there are no arguments.",
    "Appends the command, capabilities, delimiter, arguments, and flush, or a lone flush for Empty. Refuses invalid command names, capabilities, line endings, and excessive fields or lists."
);

macro_rules! line_wire {
    ($($ty:ty),+ $(,)?) => {$ (
        impl $ty {
            /// Builds a pkt-line around this value. Refuses values that cannot
            /// be represented without changing their fields.
            pub fn to_packet(&self) -> Result<Packet, Error> {
                Ok(Packet::Data(Wire::to_bytes(self)?))
            }
        }
        impl Wire for $ty {
            type ParseError = Error;
            type WriteError = Error;

            /// Reads one text line. Refuses invalid UTF-8, embedded line endings,
            /// malformed fields, and fields or lists beyond their limits.
            fn parse(bytes: &[u8]) -> Result<Self, Error> { Self::read(bytes) }

            /// Appends the line and its line feed. Refuses invalid or oversized
            /// fields and any value that would read back differently.
            /// Leaves the destination unchanged on error.
            fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
                let mut text = self.encode_line()?;
                if text.len() > MAX_LINE { return Err(Error::Unwritable); }
                text.push('\n');
                out.extend_from_slice(text.as_bytes());
                Ok(())
            }
        }
    )+};
}
line_wire!(LsRefsArg, LsRef, ClientLine, ServerLine);

/// Checks shared by this module's tests and its fuzz target.
#[cfg(any(test, fuzzing))]
#[doc(hidden)]
pub mod harness {
    use super::{
        Advertisement, Band, Bands, CapabilityAdvertisement, ClientLine, LsRef, LsRefsArg,
        MAX_PACKET, Packet, ProtoRequest, ServerLine, ServiceHeader, Sideband, V2Request,
        band_packets,
    };
    use fictionet::stdlib::codec::{Frames, Stream, Wire};
    use fictionet::stdlib::test_support::{assert_write, chunks, decode_all, decode_chunks};

    /// Checks packet, payload, and sideband contracts.
    pub fn check(data: &[u8]) {
        assert_eq!(
            decode_chunks(
                &mut Stream::new(Frames::<Packet>::new()),
                chunks(data, &[1, 7, 64]),
                |s| assert!(s.allocated() <= 2 * MAX_PACKET)
            ),
            decode_all(Frames::<Packet>::new, data)
        );
        assert_eq!(
            decode_chunks(
                &mut Stream::new(Bands),
                chunks(data, &[1, 7, 64]),
                |s| assert!(s.allocated() <= 2 * MAX_PACKET)
            ),
            decode_all(|| Bands, data)
        );
        if let Ok(value) = Packet::parse(data) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = ProtoRequest::parse(data) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = ServiceHeader::parse(data) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = Advertisement::parse(data) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = CapabilityAdvertisement::parse(data) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = V2Request::parse(data) {
            assert_write(&value).unwrap();
        }
        // Bytes still buffered are handed over without changes, even after a bad packet.
        let mut stream = Stream::new(Frames::<Packet>::new());
        let pushed = stream.push(data);
        let mut used = 0;
        while let Some(Ok(packet)) = stream.next() {
            used += packet.to_bytes().unwrap().len();
        }
        let (buffer, _) = stream.into_parts();
        assert_eq!(buffer.unread(), &data[used..pushed]);
        for packet in decode_all(Frames::<Packet>::new, data).0 {
            if let Some(bytes) = packet.data() {
                if let Ok(value) = ClientLine::parse(bytes) {
                    assert_write(&value).unwrap();
                }
                if let Ok(value) = ServerLine::parse(bytes) {
                    assert_write(&value).unwrap();
                }
                if let Ok(value) = LsRef::parse(bytes) {
                    assert_write(&value).unwrap();
                }
                if let Ok(value) = LsRefsArg::parse(bytes) {
                    assert_write(&value).unwrap();
                }
                if let Ok(request) = ProtoRequest::from_data(bytes) {
                    assert!(request.to_bytes().is_ok(), "{request:?}");
                    let _ = assert_write(&request);
                }
            }
        }
        if let Ok(V2Request::Command(command)) = V2Request::parse(data) {
            if let Ok(args) = command.fetch_args() {
                for arg in args {
                    assert!(arg.to_bytes().is_ok(), "{arg:?}");
                    let _ = assert_write(&arg);
                }
            }
            if let Ok(args) = command.ls_refs_args() {
                for arg in args {
                    assert!(arg.to_bytes().is_ok(), "{arg:?}");
                    let _ = assert_write(&arg);
                }
            }
        }
        let max = data.first().map_or(0, |b| usize::from(*b) * 300);
        let mut bytes = Vec::new();
        for packet in band_packets(Sideband::Pack, data, max) {
            packet.write(&mut bytes).unwrap();
        }
        let (items, failure) = decode_all(|| Bands, &bytes);
        assert_eq!(failure, None);
        let mut back = Vec::new();
        for item in items {
            let Band::Data(Sideband::Pack, payload) = item else {
                panic!("unexpected band")
            };
            back.extend(payload);
        }
        assert_eq!(back, data);
    }
}


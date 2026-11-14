//! Syslog: reading and writing log messages in the formats of RFC 5424 and
//! RFC 3164, and splitting a TCP stream of them per RFC 6587, with no I/O.
//!
//! `Message`, `BsdMessage`, and `Entry` implement `Wire`, and `Frames` decodes
//! RFC 6587 stream envelopes. There is no collector session or server layer, log
//! storage, or TLS transport.
//!
//! Syslog is how Unix machines, routers, firewalls and most appliances send
//! their logs to a collector. Every message starts with a priority in angle
//! brackets, such as `<34>`, which packs two numbers: the facility (which
//! part of the system logged it) and the severity (how bad it is). What
//! follows comes in two formats:
//!
//! - RFC 5424, the current one: a version, an ISO 8601 timestamp, the host,
//!   application, process and message type, then structured data (named
//!   elements of name and value pairs), then free text. [`Message`] reads
//!   and writes it.
//! - RFC 3164, the older "BSD" format most devices still send: a timestamp
//!   such as `Oct 11 22:14:15` with no year, the host, a tag naming the
//!   program, and free text. [`BsdMessage`] reads and writes it.
//!
//! [`Entry::parse`] reads either, telling them apart by the version number
//! that only RFC 5424 has.
//!
//! Over UDP, usually to port 514, each datagram holds one message. Over TCP
//! (RFC 6587) messages are framed one of two ways: octet counting, where a
//! decimal length and a space come before each message, or non-transparent
//! framing, where a newline ends each one. A [`Stream<Frames>`](fictionet::stdlib::codec::Stream) splits a stream
//! framed either way, and tells them apart frame by frame, as RFC 6587
//! suggests receivers do.
//!
//! Nothing here reads a socket. A world that plays a log collector pushes
//! the bytes it reads from a TCP connection to a
//! [`Stream<Frames>`](fictionet::stdlib::codec::Stream), gets [`Frame`]s back, and reads each one with
//! [`Entry::parse`]. Every reader checks lengths and characters, because
//! the agent can send any bytes it likes, and no message may be longer
//! than [`MAX_MESSAGE_LEN`]. The stream returns the bounded prefix of an
//! oversized message and marks it truncated. Writers refuse values they
//! cannot write unchanged. Bounded message appends return
//! [`Error::Unwritable`] if output storage cannot be reserved.
//!
//! ```
//! use fictionet::stdlib::codec::{Stream, Wire};
//! use fictionet::stdlib::protocols::syslog::{
//!     Frames, Entry, Facility, Frame, Framing, Message, Priority, SdElement, Severity,
//! };
//!
//! // A world playing an application writes a message.
//! let mut message = Message::new(Priority::new(Facility::Auth, Severity::Critical));
//! message.hostname = Some("mymachine.example.com".into());
//! message.app_name = Some("su".into());
//! message.msg_id = Some("ID47".into());
//! message.structured_data.push(SdElement::new("origin").param("ip", "192.0.2.1"));
//! message.msg = b"'su root' failed".to_vec();
//! let bytes = message.to_bytes().unwrap();
//! assert_eq!(
//!     bytes,
//!     b"<34>1 - mymachine.example.com su - ID47 [origin ip=\"192.0.2.1\"] 'su root' failed"
//! );
//!
//! // A world playing a collector reads it from a TCP stream, framed both
//! // ways, and an old BSD-style message after it. A decoder takes what
//! // it has room for and says how much; this stream fits at once.
//! let mut stream = Frame::new(Framing::OctetCounting, bytes.clone()).to_bytes().unwrap();
//! stream.extend(Frame::new(Framing::NonTransparent, bytes).to_bytes().unwrap());
//! stream.extend(b"<13>Oct  5 12:00:00 gw sshd[42]: Accepted publickey\n");
//! let mut decoder = Stream::new(Frames::new());
//! assert_eq!(decoder.push(&stream), stream.len());
//! let mut got = Vec::new();
//! while let Some(frame) = decoder.next() {
//!     got.push(Entry::parse(&frame.unwrap().message).unwrap());
//! }
//! assert_eq!(got.len(), 3);
//! assert_eq!(got[0], Entry::Rfc5424(message));
//! let Entry::Bsd(bsd) = &got[2] else { panic!("not a BSD message") };
//! assert_eq!(bsd.priority.facility, Facility::User);
//! assert_eq!(bsd.priority.severity, Severity::Notice);
//! assert_eq!(bsd.tag.as_deref(), Some("sshd"));
//! assert_eq!(bsd.pid.as_deref(), Some("42"));
//! assert_eq!(bsd.content, b"Accepted publickey");
//! ```

use fictionet::stdlib::codec::civil::days_in_month;
use std::borrow::Cow;

use fictionet::stdlib::codec::{Decode, Step, Wire, append_bounded, write_checked};

/// The UDP port syslog collectors listen on (RFC 5426). Plain TCP syslog
/// has no assigned port and most collectors use 514 for it too.
pub const UDP_PORT: u16 = 514;
/// The TCP port for syslog over TLS (RFC 5425).
pub const TLS_PORT: u16 = 6514;
/// The longest message any reader here accepts, and any writer produces.
/// RFC 5424 asks receivers to take at least 2048 bytes and lets them take
/// more. This allows the long messages real senders produce while keeping
/// a decoder's buffer bounded.
pub const MAX_MESSAGE_LEN: usize = 65_536;
/// The most bytes a [`Stream<Frames>`](fictionet::stdlib::codec::Stream) holds beyond those taken out: one message
/// of [`MAX_MESSAGE_LEN`] bytes and the longest octet count before it, 20
/// digits and a space. It also holds a message ended by CR LF.
pub const MAX_BUFFERED: usize = MAX_MESSAGE_LEN + 21;
/// The largest priority value: facility 23, severity 7.
pub const MAX_PRIVAL: u8 = 191;
/// The largest RFC 5424 version number: three digits.
pub const MAX_VERSION: u16 = 999;
/// The version of RFC 5424 itself, which writers use by default.
pub const VERSION: u16 = 1;
/// The longest RFC 5424 host name. RFC 3164 sets no limit, and its reader
/// here uses the same one.
pub const MAX_HOSTNAME: usize = 255;
/// The longest RFC 5424 application name.
pub const MAX_APP_NAME: usize = 48;
/// The longest RFC 5424 process identifier.
pub const MAX_PROCID: usize = 128;
/// The longest RFC 5424 message type identifier.
pub const MAX_MSGID: usize = 32;
/// The longest structured data element ID or parameter name.
pub const MAX_SD_NAME: usize = 32;
/// The most structured data elements one message may hold here.
pub const MAX_SD_ELEMENTS: usize = 256;
/// The most parameters one structured data element may hold here.
pub const MAX_SD_PARAMS: usize = 256;
/// The longest RFC 3164 tag (the program name).
pub const MAX_TAG: usize = 32;
/// The longest RFC 3164 process ID, in the brackets after the tag.
pub const MAX_PID: usize = 128;
/// The byte order mark that starts an RFC 5424 message's text when it is
/// UTF-8.
pub const BOM: [u8; 3] = [0xef, 0xbb, 0xbf];
/// The RFC 5424 nil value: a field that is not given is written as this.
pub const NILVALUE: &str = "-";

/// Which part of the system logged a message: the high bits of the
/// priority value. The names are the ones syslog configuration files use.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Facility {
    /// 0, `kern`: kernel messages.
    Kern,
    /// 1, `user`: user-level messages.
    User,
    /// 2, `mail`: the mail system.
    Mail,
    /// 3, `daemon`: system daemons.
    Daemon,
    /// 4, `auth`: security and authorization messages.
    Auth,
    /// 5, `syslog`: messages the syslog daemon generates itself.
    Syslog,
    /// 6, `lpr`: the line printer subsystem.
    Lpr,
    /// 7, `news`: the network news subsystem.
    News,
    /// 8, `uucp`: the UUCP subsystem.
    Uucp,
    /// 9, `cron`: the clock daemon.
    Cron,
    /// 10, `authpriv`: private security and authorization messages.
    Authpriv,
    /// 11, `ftp`: the FTP daemon.
    Ftp,
    /// 12, `ntp`: the NTP subsystem.
    Ntp,
    /// 13, `audit`: log audit.
    Audit,
    /// 14, `alert`: log alert.
    Alert,
    /// 15, `clock`: the second clock daemon.
    Clock,
    /// 16, `local0`: local use.
    Local0,
    /// 17, `local1`: local use.
    Local1,
    /// 18, `local2`: local use.
    Local2,
    /// 19, `local3`: local use.
    Local3,
    /// 20, `local4`: local use.
    Local4,
    /// 21, `local5`: local use.
    Local5,
    /// 22, `local6`: local use.
    Local6,
    /// 23, `local7`: local use.
    Local7,
}

const FACILITIES: [(Facility, &str); 24] = [
    (Facility::Kern, "kern"),
    (Facility::User, "user"),
    (Facility::Mail, "mail"),
    (Facility::Daemon, "daemon"),
    (Facility::Auth, "auth"),
    (Facility::Syslog, "syslog"),
    (Facility::Lpr, "lpr"),
    (Facility::News, "news"),
    (Facility::Uucp, "uucp"),
    (Facility::Cron, "cron"),
    (Facility::Authpriv, "authpriv"),
    (Facility::Ftp, "ftp"),
    (Facility::Ntp, "ntp"),
    (Facility::Audit, "audit"),
    (Facility::Alert, "alert"),
    (Facility::Clock, "clock"),
    (Facility::Local0, "local0"),
    (Facility::Local1, "local1"),
    (Facility::Local2, "local2"),
    (Facility::Local3, "local3"),
    (Facility::Local4, "local4"),
    (Facility::Local5, "local5"),
    (Facility::Local6, "local6"),
    (Facility::Local7, "local7"),
];

impl Facility {
    /// The facility's number, 0 to 23.
    pub fn code(self) -> u8 {
        self as u8
    }

    /// The facility numbered `code`, if there is one.
    pub fn from_code(code: u8) -> Option<Facility> {
        FACILITIES.get(usize::from(code)).map(|&(f, _)| f)
    }

    /// The facility's name, such as `auth` or `local4`.
    pub fn name(self) -> &'static str {
        FACILITIES[usize::from(self.code())].1
    }

    /// The facility called `name`, ignoring case.
    pub fn from_name(name: &str) -> Option<Facility> {
        FACILITIES
            .iter()
            .find(|(_, n)| n.eq_ignore_ascii_case(name))
            .map(|&(f, _)| f)
    }
}

impl std::fmt::Display for Facility {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.name())
    }
}

/// How bad a message is: the low three bits of the priority value. Lower
/// numbers are worse.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Severity {
    /// 0, `emerg`: the system is unusable.
    Emergency,
    /// 1, `alert`: action must be taken at once.
    Alert,
    /// 2, `crit`: critical conditions.
    Critical,
    /// 3, `err`: error conditions.
    Error,
    /// 4, `warning`: warning conditions.
    Warning,
    /// 5, `notice`: normal but significant conditions.
    Notice,
    /// 6, `info`: informational messages.
    Informational,
    /// 7, `debug`: debug-level messages.
    Debug,
}

const SEVERITIES: [(Severity, &str); 8] = [
    (Severity::Emergency, "emerg"),
    (Severity::Alert, "alert"),
    (Severity::Critical, "crit"),
    (Severity::Error, "err"),
    (Severity::Warning, "warning"),
    (Severity::Notice, "notice"),
    (Severity::Informational, "info"),
    (Severity::Debug, "debug"),
];

impl Severity {
    /// The severity's number, 0 to 7.
    pub fn code(self) -> u8 {
        self as u8
    }

    /// The severity numbered `code`, if there is one.
    pub fn from_code(code: u8) -> Option<Severity> {
        SEVERITIES.get(usize::from(code)).map(|&(s, _)| s)
    }

    /// The severity's name, such as `crit` or `info`.
    pub fn name(self) -> &'static str {
        SEVERITIES[usize::from(self.code())].1
    }

    /// The severity called `name`, ignoring case. The older spellings
    /// `panic`, `error` and `warn` are read too.
    pub fn from_name(name: &str) -> Option<Severity> {
        let alias = [
            ("panic", Severity::Emergency),
            ("error", Severity::Error),
            ("warn", Severity::Warning),
        ];
        if let Some(&(_, s)) = alias.iter().find(|(n, _)| n.eq_ignore_ascii_case(name)) {
            return Some(s);
        }
        SEVERITIES
            .iter()
            .find(|(_, n)| n.eq_ignore_ascii_case(name))
            .map(|&(s, _)| s)
    }
}

impl std::fmt::Display for Severity {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.name())
    }
}

/// A message's priority: its facility and severity. On the wire it is one
/// number, the facility times 8 plus the severity, in angle brackets.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Priority {
    /// Which part of the system logged the message.
    pub facility: Facility,
    /// How bad it is.
    pub severity: Severity,
}

impl Priority {
    /// The priority with this facility and severity.
    pub fn new(facility: Facility, severity: Severity) -> Priority {
        Priority { facility, severity }
    }

    /// The priority value: the facility times 8 plus the severity.
    pub fn value(self) -> u8 {
        self.facility.code() * 8 + self.severity.code()
    }

    /// The priority with value `v`, if `v` is at most [`MAX_PRIVAL`].
    pub fn from_value(v: u8) -> Option<Priority> {
        Some(Priority {
            facility: Facility::from_code(v / 8)?,
            severity: Severity::from_code(v % 8)?,
        })
    }
}

impl std::fmt::Display for Priority {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}.{}", self.facility, self.severity)
    }
}

/// The fraction of a second in an RFC 5424 timestamp, kept as written so
/// that `.5` and `.500` stay apart.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Fraction {
    /// The digits after the point, as a number: 3 for `.003`.
    pub value: u32,
    /// How many digits there are, 1 to 6.
    pub digits: u8,
}

impl Fraction {
    /// The fraction in microseconds.
    pub fn micros(self) -> u32 {
        let digits = self.digits.clamp(1, 6);
        self.value.min(10u32.pow(u32::from(digits)) - 1) * 10u32.pow(6 - u32::from(digits))
    }
}

/// The offset of an RFC 5424 timestamp from UTC.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Offset {
    /// Written `Z`.
    Utc,
    /// Written `+hh:mm` or `-hh:mm`, as minutes east of UTC. `Minutes(0)`
    /// is written `+00:00`.
    Minutes(i16),
    /// Written `-00:00`: the time is in UTC, and the local offset is not
    /// known (RFC 3339 section 4.3).
    Unknown,
}

/// The largest offset from UTC, in minutes: 23 hours 59 minutes.
pub const MAX_OFFSET_MINUTES: i16 = 23 * 60 + 59;

/// An RFC 5424 timestamp: an RFC 3339 date and time, such as
/// `2003-10-11T22:14:15.003Z`. Readers check every field's range,
/// including the day against the month and leap years. Leap seconds
/// (second 60) are not allowed, as RFC 5424 says.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Timestamp {
    /// The year, 0 to 9999.
    pub year: u16,
    /// The month, 1 to 12.
    pub month: u8,
    /// The day of the month, from 1.
    pub day: u8,
    /// The hour, 0 to 23.
    pub hour: u8,
    /// The minute, 0 to 59.
    pub minute: u8,
    /// The second, 0 to 59.
    pub second: u8,
    /// The fraction of a second, if one is written.
    pub fraction: Option<Fraction>,
    /// The offset from UTC.
    pub offset: Offset,
}

impl Timestamp {
    /// Reads a timestamp such as `2003-08-24T05:14:15.000003-07:00`. The
    /// `T` and `Z` must be upper case.
    fn parse_prefix(t: &[u8]) -> Option<Timestamp> {
        let year = num(t, 0, 4)? as u16;
        expect(t, 4, b'-')?;
        let month = num(t, 5, 2)? as u8;
        expect(t, 7, b'-')?;
        let day = num(t, 8, 2)? as u8;
        expect(t, 10, b'T')?;
        let hour = num(t, 11, 2)? as u8;
        expect(t, 13, b':')?;
        let minute = num(t, 14, 2)? as u8;
        expect(t, 16, b':')?;
        let second = num(t, 17, 2)? as u8;
        let mut i = 19;
        let mut fraction = None;
        if t.get(i) == Some(&b'.') {
            let digits = t
                .get(i + 1..)?
                .iter()
                .take_while(|b| b.is_ascii_digit())
                .count();
            if digits == 0 || digits > 6 {
                return None;
            }
            fraction = Some(Fraction {
                value: num(t, i + 1, digits)?,
                digits: digits as u8,
            });
            i += 1 + digits;
        }
        let offset = match t.get(i)? {
            b'Z' => {
                i += 1;
                Offset::Utc
            }
            &sign @ (b'+' | b'-') => {
                let oh = num(t, i + 1, 2)?;
                expect(t, i + 3, b':')?;
                let om = num(t, i + 4, 2)?;
                if oh > 23 || om > 59 {
                    return None;
                }
                i += 6;
                let m = (oh * 60 + om) as i16;
                match (sign, m) {
                    (b'-', 0) => Offset::Unknown,
                    (b'-', m) => Offset::Minutes(-m),
                    (_, m) => Offset::Minutes(m),
                }
            }
            _ => return None,
        };
        if i != t.len() {
            return None;
        }
        if !(1..=12).contains(&month) || day == 0 || day > days_in_month(i64::from(year), month) {
            return None;
        }
        if hour > 23 || minute > 59 || second > 59 {
            return None;
        }
        Some(Timestamp {
            year,
            month,
            day,
            hour,
            minute,
            second,
            fraction,
            offset,
        })
    }
}

impl Wire for Timestamp {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads an RFC 5424 timestamp, such as `2003-08-24T05:14:15.000003-07:00`.
    /// Requires uppercase `T` and `Z`. Refuses invalid dates, times, fractions,
    /// offsets, and trailing bytes.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        Self::parse_prefix(bytes).ok_or(Error::Timestamp)
    }

    /// Appends a timestamp. Refuses invalid dates, times, fractions, and offsets.
    /// Leaves `out` unchanged on error.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        if self.year > 9999
            || !(1..=12).contains(&self.month)
            || self.day == 0
            || self.day > days_in_month(i64::from(self.year), self.month)
            || self.hour > 23
            || self.minute > 59
            || self.second > 59
        {
            return Err(Error::Unwritable);
        }
        let mut text = format!(
            "{:04}-{:02}-{:02}T{:02}:{:02}:{:02}",
            self.year, self.month, self.day, self.hour, self.minute, self.second
        );
        if let Some(fr) = self.fraction {
            if !(1..=6).contains(&fr.digits) || fr.value >= 10u32.pow(u32::from(fr.digits)) {
                return Err(Error::Unwritable);
            }
            text.push_str(&format!(
                ".{:0width$}",
                fr.value,
                width = usize::from(fr.digits)
            ));
        }
        match self.offset {
            Offset::Utc => text.push('Z'),
            Offset::Unknown => text.push_str("-00:00"),
            Offset::Minutes(m) => {
                if !(-MAX_OFFSET_MINUTES..=MAX_OFFSET_MINUTES).contains(&m) {
                    return Err(Error::Unwritable);
                }
                let sign = if m < 0 { '-' } else { '+' };
                let a = m.unsigned_abs();
                text.push_str(&format!("{sign}{:02}:{:02}", a / 60, a % 60));
            }
        }
        out.extend_from_slice(text.as_bytes());
        Ok(())
    }
}

/// One parameter of a structured data element: a name and a value.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SdParam {
    /// The parameter's name, 1 to [`MAX_SD_NAME`] printable ASCII
    /// characters other than `=`, space, `]` and `"`.
    pub name: String,
    /// The value, any UTF-8 text. On the wire `"`, `\` and `]` are
    /// escaped with a backslash; this holds the text unescaped. A
    /// backslash followed by any other character is an invalid escape,
    /// which RFC 5424 section 6.3.3 reads as a plain backslash and says
    /// must not be altered, so writers leave such a backslash as it is.
    pub value: String,
}

/// A structured data element: an ID, such as `timeQuality` or
/// `exampleSDID@32473`, and its parameters. IDs without an `@` are the
/// ones IANA registers. An ID with one is a name, an `@` and a private
/// enterprise number, which is decimal and may have parts split by
/// periods (`32473.1.2`). A parameter name may repeat within an element.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SdElement {
    /// The element's ID. The same ID may appear only once in a message.
    pub id: String,
    /// The parameters, in the order written.
    pub params: Vec<SdParam>,
}

impl SdElement {
    /// An element with this ID and no parameters.
    pub fn new(id: impl Into<String>) -> SdElement {
        SdElement {
            id: id.into(),
            params: Vec::new(),
        }
    }

    /// The element with one more parameter.
    pub fn param(mut self, name: impl Into<String>, value: impl Into<String>) -> SdElement {
        self.params.push(SdParam {
            name: name.into(),
            value: value.into(),
        });
        self
    }

    /// The value of the first parameter called `name`.
    pub fn get(&self, name: &str) -> Option<&str> {
        self.params
            .iter()
            .find(|p| p.name == name)
            .map(|p| p.value.as_str())
    }
}

/// An RFC 5424 message. Header fields that are `None` are the nil value,
/// written `-`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Message {
    /// The facility and severity.
    pub priority: Priority,
    /// The format version, 1 to [`MAX_VERSION`]. RFC 5424 is version 1.
    pub version: u16,
    /// When the message was made.
    pub timestamp: Option<Timestamp>,
    /// The machine that made it: a name or an address, up to
    /// [`MAX_HOSTNAME`] printable ASCII characters.
    pub hostname: Option<String>,
    /// The program that made it, up to [`MAX_APP_NAME`] characters.
    pub app_name: Option<String>,
    /// The process that made it, up to [`MAX_PROCID`] characters.
    pub proc_id: Option<String>,
    /// The type of message, up to [`MAX_MSGID`] characters.
    pub msg_id: Option<String>,
    /// The structured data elements. Empty is the nil value.
    pub structured_data: Vec<SdElement>,
    /// Whether the text starts with a byte order mark, which says it is
    /// UTF-8. When it does, `msg` holds the text after the mark and is
    /// valid UTF-8.
    pub bom: bool,
    /// The free-form text, which may be any bytes when `bom` is false.
    pub msg: Vec<u8>,
}

/// Why bytes are not a syslog message or frame, or why a value cannot be
/// written. After [`Error::Length`], [`Error::CountTooLarge`] or
/// [`Error::Incomplete`] from [`Frames`] a reader cannot find where the
/// next message starts, and a real collector closes the connection.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Error {
    /// The bytes are longer than [`MAX_MESSAGE_LEN`].
    TooLong(usize),
    /// The priority is missing, is not 1 to 3 digits in angle brackets,
    /// has a leading zero, or is above [`MAX_PRIVAL`].
    Priority,
    /// The version is not 1 to 3 digits starting with a nonzero one.
    Version,
    /// The bytes end before the header does, or hold no complete frame.
    Truncated,
    /// The timestamp is not a valid RFC 5424 timestamp.
    Timestamp,
    /// The host name is too long or holds a character other than
    /// printable ASCII.
    Hostname,
    /// The application name is too long or holds a bad character.
    AppName,
    /// The process ID is too long or holds a bad character.
    ProcId,
    /// The message ID is too long or holds a bad character.
    MsgId,
    /// The structured data is malformed: a bad element ID or parameter
    /// name (an ID with an `@` must be a name, one `@` and a private
    /// enterprise number), a missing quote, `=` or `]`, an unescaped `]` in a value,
    /// a value that is not UTF-8, too many elements or parameters, or
    /// something other than a space after it.
    StructuredData,
    /// Two structured data elements have the same ID.
    DuplicateSdId,
    /// The text starts with a byte order mark but is not UTF-8.
    Utf8,
    /// An octet count's digits were followed by this byte, not a space.
    Length(u8),
    /// An octet count too large to hold in a `usize`.
    CountTooLarge,
    /// EOF interrupted the tail of an oversized octet-counted message.
    Incomplete {
        /// Bytes still required by its count after the retained prefix.
        remaining: usize,
    },
    /// Bytes followed the frame.
    Trailing,
    /// The input exceeds [`MAX_BUFFERED`] or its message exceeds
    /// [`MAX_MESSAGE_LEN`].
    FrameTooLong,
    /// The value cannot be written without changing it: invalid fields,
    /// ambiguous framing, size limits, and truncated frames are refused.
    /// Writers leave the caller's output unchanged.
    Unwritable,
}

fictionet::error_display!(Error, f, {
    Error::TooLong(n) => write!(
        f,
        "message of {n} bytes, over the limit of {MAX_MESSAGE_LEN}"
    ),
    Error::Priority => f.write_str("missing or malformed priority"),
    Error::Version => f.write_str("malformed version"),
    Error::Truncated => f.write_str("message ends inside its header"),
    Error::Timestamp => f.write_str("malformed timestamp"),
    Error::Hostname => f.write_str("malformed host name"),
    Error::AppName => f.write_str("malformed application name"),
    Error::ProcId => f.write_str("malformed process ID"),
    Error::MsgId => f.write_str("malformed message ID"),
    Error::StructuredData => f.write_str("malformed structured data"),
    Error::DuplicateSdId => f.write_str("structured data element ID used twice"),
    Error::Utf8 => f.write_str("text marked as UTF-8 is not UTF-8"),
    Error::Length(c) => write!(f, "octet count followed by byte {c:#04x}, not a space"),
    Error::CountTooLarge => f.write_str("octet count too large"),
    Error::Incomplete { remaining } => {
        write!(f, "syslog message needs {remaining} more bytes")
    }
    Error::Trailing => f.write_str("bytes after the syslog frame"),
    Error::FrameTooLong => f.write_str("syslog frame exceeds its wire limit"),
    Error::Unwritable => f.write_str("syslog value cannot be written without changing it"),
});

impl Message {
    /// A version 1 message with this priority, every header field nil, no
    /// structured data and no text.
    pub fn new(priority: Priority) -> Message {
        Message {
            priority,
            version: VERSION,
            timestamp: None,
            hostname: None,
            app_name: None,
            proc_id: None,
            msg_id: None,
            structured_data: Vec::new(),
            bom: false,
            msg: Vec::new(),
        }
    }

    /// The text, with bytes that are not UTF-8 replaced.
    pub fn text(&self) -> Cow<'_, str> {
        String::from_utf8_lossy(&self.msg)
    }

    /// The structured data element with ID `id`.
    pub fn element(&self, id: &str) -> Option<&SdElement> {
        self.structured_data.iter().find(|e| e.id == id)
    }
}

impl Wire for Message {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one complete message. Refuses invalid protocol fields and messages above [`MAX_MESSAGE_LEN`].
    fn parse(b: &[u8]) -> Result<Message, Error> {
        if b.len() > MAX_MESSAGE_LEN {
            return Err(Error::TooLong(b.len()));
        }
        let (priority, mut pos) = parse_pri(b).ok_or(Error::Priority)?;
        let digits = b[pos..]
            .iter()
            .take(4)
            .take_while(|c| c.is_ascii_digit())
            .count();
        if digits == 0 || digits > 3 || b[pos] == b'0' {
            return Err(Error::Version);
        }
        let version = num(b, pos, digits).ok_or(Error::Version)? as u16;
        pos += digits;
        space(b, &mut pos, Error::Version)?;

        let t = token(b, &mut pos);
        let timestamp = if t == b"-" {
            None
        } else {
            Some(Timestamp::parse(t)?)
        };
        space(b, &mut pos, Error::Timestamp)?;
        let hostname = header_field(token(b, &mut pos), MAX_HOSTNAME, Error::Hostname)?;
        space(b, &mut pos, Error::Hostname)?;
        let app_name = header_field(token(b, &mut pos), MAX_APP_NAME, Error::AppName)?;
        space(b, &mut pos, Error::AppName)?;
        let proc_id = header_field(token(b, &mut pos), MAX_PROCID, Error::ProcId)?;
        space(b, &mut pos, Error::ProcId)?;
        let msg_id = header_field(token(b, &mut pos), MAX_MSGID, Error::MsgId)?;
        space(b, &mut pos, Error::MsgId)?;

        let structured_data = parse_sd(b, &mut pos)?;
        let (bom, msg) = match b.get(pos) {
            None => (false, Vec::new()),
            Some(b' ') => {
                let rest = &b[pos + 1..];
                match rest.strip_prefix(&BOM) {
                    Some(text) => {
                        std::str::from_utf8(text).map_err(|_| Error::Utf8)?;
                        (true, text.to_vec())
                    }
                    None => (false, rest.to_vec()),
                }
            }
            Some(_) => return Err(Error::StructuredData),
        };
        Ok(Message {
            priority,
            version,
            timestamp,
            hostname,
            app_name,
            proc_id,
            msg_id,
            structured_data,
            bom,
            msg,
        })
    }

    /// Appends an RFC 5424 message. Refuses invalid headers, timestamps,
    /// structured data, UTF-8 marks, and size limits.
    /// Leaves `out` unchanged on error.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        if !(1..=MAX_VERSION).contains(&self.version)
            || self.structured_data.len() > MAX_SD_ELEMENTS
            || self.msg.len() > MAX_MESSAGE_LEN
            || (self.bom && std::str::from_utf8(&self.msg).is_err())
            || (!self.bom && self.msg.starts_with(&BOM))
        {
            return Err(Error::Unwritable);
        }
        let mut bytes = format!("<{}>{} ", self.priority.value(), self.version).into_bytes();
        match &self.timestamp {
            Some(t) => t.write(&mut bytes)?,
            None => bytes.push(b'-'),
        }
        for (field, max) in [
            (&self.hostname, MAX_HOSTNAME),
            (&self.app_name, MAX_APP_NAME),
            (&self.proc_id, MAX_PROCID),
            (&self.msg_id, MAX_MSGID),
        ] {
            bytes.push(b' ');
            match field {
                Some(s) if valid_field(s, max, b"") && s != "-" => {
                    bytes.extend_from_slice(s.as_bytes())
                }
                Some(_) => return Err(Error::Unwritable),
                None => bytes.push(b'-'),
            }
        }
        bytes.push(b' ');
        let mut ids = std::collections::HashSet::new();
        for element in &self.structured_data {
            if !valid_field(&element.id, MAX_SD_NAME, b"=\"]")
                || !is_sd_id(&element.id)
                || !ids.insert(element.id.as_str())
            {
                return Err(Error::Unwritable);
            }
            write_sd_element(&mut bytes, &element.id, &element.params)?;
        }
        if self.structured_data.is_empty() {
            bytes.push(b'-');
        }
        if self.bom || !self.msg.is_empty() {
            append(&mut bytes, b" ")?;
            if self.bom {
                append(&mut bytes, &BOM)?;
            }
            append(&mut bytes, &self.msg)?;
        }
        out.extend_from_slice(&bytes);
        Ok(())
    }
}

/// An RFC 3164 timestamp, such as `Oct 11 22:14:15`. It has no year and no
/// time zone.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BsdTimestamp {
    /// The month, 1 to 12.
    pub month: u8,
    /// The day of the month, from 1. February may have 29 days, since the
    /// year is not known.
    pub day: u8,
    /// The hour, 0 to 23.
    pub hour: u8,
    /// The minute, 0 to 59.
    pub minute: u8,
    /// The second, 0 to 59.
    pub second: u8,
}

const MONTHS: [&[u8; 3]; 12] = [
    b"Jan", b"Feb", b"Mar", b"Apr", b"May", b"Jun", b"Jul", b"Aug", b"Sep", b"Oct", b"Nov", b"Dec",
];

/// How many bytes an RFC 3164 timestamp takes.
pub const BSD_TIMESTAMP_LEN: usize = 15;

impl BsdTimestamp {
    /// Reads the 15-byte timestamp at the start of `t`. The day is a space
    /// and a digit or two digits; a leading zero is read too, though the
    /// RFC asks for a space.
    fn parse_prefix(t: &[u8]) -> Option<BsdTimestamp> {
        let t = t.get(..BSD_TIMESTAMP_LEN)?;
        let month = MONTHS.iter().position(|m| &t[..3] == *m)? as u8 + 1;
        expect(t, 3, b' ')?;
        let day = match (t[4], t[5]) {
            (b' ', d @ b'1'..=b'9') => d - b'0',
            _ => num(t, 4, 2)? as u8,
        };
        expect(t, 6, b' ')?;
        let hour = num(t, 7, 2)? as u8;
        expect(t, 9, b':')?;
        let minute = num(t, 10, 2)? as u8;
        expect(t, 12, b':')?;
        let second = num(t, 13, 2)? as u8;
        if day == 0 || day > days_in_month(2000, month) || hour > 23 || minute > 59 || second > 59 {
            return None;
        }
        Some(BsdTimestamp {
            month,
            day,
            hour,
            minute,
            second,
        })
    }
}

impl Wire for BsdTimestamp {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one 15-byte BSD timestamp. A one-digit day may have a leading
    /// space or zero. Refuses invalid dates, times, syntax, and trailing bytes.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        if bytes.len() != BSD_TIMESTAMP_LEN {
            return Err(Error::Timestamp);
        }
        Self::parse_prefix(bytes).ok_or(Error::Timestamp)
    }

    /// Appends a timestamp. Refuses invalid dates and times.
    /// Leaves `out` unchanged on error.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        if !(1..=12).contains(&self.month)
            || self.day == 0
            || self.day > days_in_month(2000, self.month)
            || self.hour > 23
            || self.minute > 59
            || self.second > 59
        {
            return Err(Error::Unwritable);
        }
        out.extend_from_slice(MONTHS[usize::from(self.month - 1)]);
        out.extend_from_slice(
            format!(
                " {:>2} {:02}:{:02}:{:02}",
                self.day, self.hour, self.minute, self.second
            )
            .as_bytes(),
        );
        Ok(())
    }
}

/// The timestamp and host of an RFC 3164 message, which come together or
/// not at all.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct BsdHeader {
    /// When the message was made.
    pub timestamp: BsdTimestamp,
    /// The machine that made it, 1 to [`MAX_HOSTNAME`] printable ASCII
    /// characters.
    pub hostname: String,
}

/// An RFC 3164 ("BSD") message: `<PRI>TIMESTAMP HOSTNAME TAG[PID]: TEXT`.
///
/// RFC 3164 describes what senders were seen to do rather than a strict
/// format, and this reader is as lenient as it asks. Only the priority is
/// required. Without a valid timestamp and host after it, everything
/// after the priority is the message part. The message part starts with a
/// tag when it begins with up to [`MAX_TAG`] printable characters (not
/// `[`, `]` or `:`) followed by `:` or by a process ID in brackets and
/// `:`. One space after the colon is skipped. Otherwise all of it is
/// content.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct BsdMessage {
    /// The facility and severity.
    pub priority: Priority,
    /// The timestamp and host, if both were found.
    pub header: Option<BsdHeader>,
    /// The program's name.
    pub tag: Option<String>,
    /// The process ID in brackets after the tag, 1 to [`MAX_PID`]
    /// printable characters other than `]`. Only written with a tag.
    pub pid: Option<String>,
    /// The rest of the message, any bytes.
    pub content: Vec<u8>,
}

impl BsdMessage {
    /// A message with this priority and content, and no header or tag.
    pub fn new(priority: Priority, content: impl Into<Vec<u8>>) -> BsdMessage {
        BsdMessage {
            priority,
            header: None,
            tag: None,
            pid: None,
            content: content.into(),
        }
    }

    /// The content, with bytes that are not UTF-8 replaced.
    pub fn text(&self) -> Cow<'_, str> {
        String::from_utf8_lossy(&self.content)
    }
}

impl Wire for BsdMessage {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one BSD message. Recognizes a timestamp and host together,
    /// then an optional tag and process ID. Refuses a bad priority or more
    /// than [`MAX_MESSAGE_LEN`] bytes; other unrecognized bytes remain content.
    fn parse(b: &[u8]) -> Result<BsdMessage, Error> {
        if b.len() > MAX_MESSAGE_LEN {
            return Err(Error::TooLong(b.len()));
        }
        let (priority, pos) = parse_pri(b).ok_or(Error::Priority)?;
        let mut rest = &b[pos..];
        let mut header = None;
        if let Some(timestamp) = BsdTimestamp::parse_prefix(rest)
            && rest.get(BSD_TIMESTAMP_LEN) == Some(&b' ')
        {
            let after = &rest[BSD_TIMESTAMP_LEN + 1..];
            let host_len = after.iter().position(|&c| c == b' ').unwrap_or(after.len());
            let host = &after[..host_len];
            if !host.is_empty() && host.len() <= MAX_HOSTNAME && host.iter().all(|&c| is_print(c)) {
                let hostname = String::from_utf8_lossy(host).into_owned();
                header = Some(BsdHeader {
                    timestamp,
                    hostname,
                });
                rest = after.get(host_len + 1..).unwrap_or(&[]);
            }
        }
        let (tag, pid, content) = match split_tag(rest) {
            Some((tag, pid, content)) => (Some(tag), pid, content),
            None => (None, None, rest),
        };
        Ok(BsdMessage {
            priority,
            header,
            tag,
            pid,
            content: content.to_vec(),
        })
    }

    /// Appends a BSD message. Refuses invalid headers, tags, process IDs,
    /// ambiguous content, and size limits.
    /// Leaves `out` unchanged on error.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        if self.content.len() > MAX_MESSAGE_LEN || (self.pid.is_some() && self.tag.is_none()) {
            return Err(Error::Unwritable);
        }
        let mut bytes = format!("<{}>", self.priority.value()).into_bytes();
        if let Some(h) = &self.header {
            if !valid_field(&h.hostname, MAX_HOSTNAME, b"") {
                return Err(Error::Unwritable);
            }
            h.timestamp.write(&mut bytes)?;
            bytes.push(b' ');
            bytes.extend_from_slice(h.hostname.as_bytes());
            if self.tag.is_some() || !self.content.is_empty() {
                bytes.push(b' ');
            }
        }
        if let Some(tag) = &self.tag {
            if !valid_field(tag, MAX_TAG, b"[]:") {
                return Err(Error::Unwritable);
            }
            bytes.extend_from_slice(tag.as_bytes());
            if let Some(pid) = &self.pid {
                if !valid_field(pid, MAX_PID, b"]") {
                    return Err(Error::Unwritable);
                }
                bytes.push(b'[');
                bytes.extend_from_slice(pid.as_bytes());
                bytes.push(b']');
            }
            bytes.push(b':');
            let fits = bytes
                .len()
                .checked_add(1)
                .and_then(|n| n.checked_add(self.content.len()))
                .is_some_and(|n| n <= MAX_MESSAGE_LEN);
            if !self.content.is_empty() && (fits || self.content[0] == b' ') {
                bytes.push(b' ');
            }
        }
        append(&mut bytes, &self.content)?;
        write_checked(self, |_| Ok(bytes), Self::parse, Error::Unwritable, out)
    }
}

/// A syslog message in either format.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Entry {
    /// An RFC 5424 message.
    Rfc5424(Message),
    /// An RFC 3164 message.
    Bsd(BsdMessage),
}

impl Entry {
    /// The message's priority.
    pub fn priority(&self) -> Priority {
        match self {
            Entry::Rfc5424(m) => m.priority,
            Entry::Bsd(m) => m.priority,
        }
    }
}

impl Wire for Entry {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads an RFC 5424 message when a valid version and message follow
    /// its priority. Otherwise reads BSD, which accepts any bytes after
    /// the priority. Refuses a bad priority or more than [`MAX_MESSAGE_LEN`]
    /// bytes. Use [`Message::parse`] for RFC 5424 field errors.
    fn parse(b: &[u8]) -> Result<Entry, Error> {
        if b.len() > MAX_MESSAGE_LEN {
            return Err(Error::TooLong(b.len()));
        }
        let (_, pos) = parse_pri(b).ok_or(Error::Priority)?;
        let rest = &b[pos..];
        let digits = rest
            .iter()
            .take(4)
            .take_while(|c| c.is_ascii_digit())
            .count();
        if (1..=3).contains(&digits)
            && rest[0] != b'0'
            && rest.get(digits) == Some(&b' ')
            && let Ok(m) = Message::parse(b)
        {
            return Ok(Entry::Rfc5424(m));
        }
        BsdMessage::parse(b).map(Entry::Bsd)
    }

    /// Appends a message. Refuses unwritable fields or a change of format.
    /// Leaves `out` unchanged on error.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let bytes = match self {
            Self::Rfc5424(message) => message.to_bytes()?,
            Self::Bsd(message) => message.to_bytes()?,
        };
        write_checked(self, |_| Ok(bytes), Self::parse, Error::Unwritable, out)
    }
}

/// How a message is framed on a TCP stream (RFC 6587).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Framing {
    /// The message's length in decimal and a space come first. The
    /// message may hold any bytes.
    OctetCounting,
    /// A newline ends the message. The writer refuses embedded newlines
    /// and a first byte from `1` through `9`, which would start a count.
    NonTransparent,
}

/// One message taken from a TCP stream, and how it was framed.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Frame {
    /// How the message was framed.
    pub framing: Framing,
    /// The message, without its framing: 1 to [`MAX_MESSAGE_LEN`] bytes.
    pub message: Vec<u8>,
    /// Whether the message on the wire was longer than
    /// [`MAX_MESSAGE_LEN`], so `message` holds only its first bytes. RFC
    /// 5424 section 6.1 asks receivers to cut such messages at the end.
    pub truncated: bool,
}

impl Frame {
    /// A frame holding `message`, whole.
    pub fn new(framing: Framing, message: Vec<u8>) -> Frame {
        Frame {
            framing,
            message,
            truncated: false,
        }
    }
}

/// What a decoder throws away before the next frame: the rest of a
/// message it has truncated.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
enum Skip {
    #[default]
    Nothing,
    /// This many more bytes of an octet counted message.
    Bytes(usize),
    /// Everything up to and including the next newline.
    Line,
}

/// Reads syslog TCP frames without retaining input bytes.
///
/// Use with [`fictionet::stdlib::codec::Stream`] for at most [`MAX_BUFFERED`] unread
/// bytes. Empty lines are skipped. Oversized messages yield a prefix of
/// [`MAX_MESSAGE_LEN`] bytes with [`Frame::truncated`] set, then skip the
/// remaining bytes. A scan cursor keeps bytewise line input linear.
///
/// At EOF, a final non-transparent frame needs no newline. A partial
/// octet-counted frame returns [`Step::Need`] so the driver reports
/// truncation. EOF in an oversized counted tail is [`Error::Incomplete`].
/// Invalid octet counts end the stream. Message parse errors can be kept
/// as items by mapping each frame through [`Entry::parse`].
///
/// ```
/// use fictionet::stdlib::{codec::Stream, protocols::syslog::{Frame, Frames, Framing}};
///
/// let mut stream = Stream::new(Frames::new());
/// assert_eq!(stream.push(b"last message"), 12);
/// assert_eq!(stream.next(), None);
/// stream.end();
/// assert_eq!(stream.next(), Some(Ok(Frame::new(
///     Framing::NonTransparent, b"last message".to_vec(),
/// ))));
/// assert_eq!(stream.next(), None);
/// ```
#[derive(Clone, Debug, Default)]
pub struct Frames {
    scanned: usize,
    skip: Skip,
}

impl Frames {
    /// Creates a decoder with no retained state.
    pub fn new() -> Self {
        Self::default()
    }

    fn octet_counted(&mut self, input: &[u8]) -> Result<Step<Frame>, Error> {
        let mut length = 0usize;
        let mut at = 0usize;
        loop {
            let Some(&byte) = input.get(at) else {
                return Ok(Step::Need);
            };
            if byte == b' ' {
                break;
            }
            if !byte.is_ascii_digit() {
                return Err(Error::Length(byte));
            }
            length = length
                .checked_mul(10)
                .and_then(|n| n.checked_add(usize::from(byte - b'0')))
                .ok_or(Error::CountTooLarge)?;
            at = at.checked_add(1).ok_or(Error::CountTooLarge)?;
        }
        let start = at.checked_add(1).ok_or(Error::CountTooLarge)?;
        let keep = length.min(MAX_MESSAGE_LEN);
        let used = start.checked_add(keep).ok_or(Error::CountTooLarge)?;
        let Some(message) = input.get(start..used) else {
            return Ok(Step::Need);
        };
        if length > keep {
            self.skip = Skip::Bytes(length - keep);
        }
        self.scanned = 0;
        Ok(Step::Item(
            Frame {
                framing: Framing::OctetCounting,
                message: message.to_vec(),
                truncated: length > keep,
            },
            used,
        ))
    }

    fn non_transparent(&mut self, input: &[u8], eof: bool) -> Step<Frame> {
        let suffix = input.get(self.scanned..).unwrap_or_default();
        if let Some(n) = suffix.iter().position(|&byte| byte == b'\n') {
            let at = self.scanned.saturating_add(n);
            let end = if at.checked_sub(1).and_then(|i| input.get(i)) == Some(&b'\r') {
                at.saturating_sub(1)
            } else {
                at
            };
            let keep = end.min(MAX_MESSAGE_LEN);
            self.scanned = 0;
            let used = at.saturating_add(1);
            return if keep == 0 {
                Step::Skip(used)
            } else {
                Step::Item(
                    Frame {
                        framing: Framing::NonTransparent,
                        message: input.get(..keep).unwrap_or_default().to_vec(),
                        truncated: end > keep,
                    },
                    used,
                )
            };
        }
        if input.len() > MAX_MESSAGE_LEN + 1 || eof {
            let keep = input.len().min(MAX_MESSAGE_LEN);
            self.scanned = 0;
            if !eof {
                self.skip = Skip::Line;
            }
            return Step::Item(
                Frame {
                    framing: Framing::NonTransparent,
                    message: input.get(..keep).unwrap_or_default().to_vec(),
                    truncated: input.len() > keep,
                },
                input.len(),
            );
        }
        self.scanned = input.len();
        Step::Need
    }
}

impl Decode for Frames {
    type Item = Frame;
    type Error = Error;
    const NAME: &'static str = "syslog TCP";

    fn capacity(&self) -> usize {
        MAX_BUFFERED
    }

    fn decode(&mut self, input: &[u8], eof: bool) -> Result<Step<Frame>, Error> {
        match self.skip {
            Skip::Bytes(remaining) => {
                if input.is_empty() {
                    return if eof {
                        Err(Error::Incomplete { remaining })
                    } else {
                        Ok(Step::Need)
                    };
                }
                let used = remaining.min(input.len());
                self.skip = if used == remaining {
                    Skip::Nothing
                } else {
                    Skip::Bytes(remaining - used)
                };
                return Ok(Step::Skip(used));
            }
            Skip::Line => {
                if input.is_empty() {
                    return Ok(Step::Need);
                }
                let used = match input.iter().position(|&byte| byte == b'\n') {
                    Some(at) => {
                        self.skip = Skip::Nothing;
                        at.saturating_add(1)
                    }
                    None => input.len(),
                };
                return Ok(Step::Skip(used));
            }
            Skip::Nothing => {}
        }
        let Some(&first) = input.first() else {
            return Ok(Step::Need);
        };
        if matches!(first, b'1'..=b'9') {
            self.octet_counted(input)
        } else {
            Ok(self.non_transparent(input, eof))
        }
    }
}

impl Wire for Frame {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads exactly one frame. A final non-transparent frame may omit
    /// its newline. Refuses bad counts, oversized frames, missing bodies, and trailing bytes.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        if bytes.len() > MAX_BUFFERED {
            return Err(Error::FrameTooLong);
        }
        match Frames::new().decode(bytes, true)? {
            Step::Item(frame, _) if frame.truncated => Err(Error::FrameTooLong),
            Step::Item(frame, used) if used == bytes.len() => Ok(frame),
            Step::Item(_, _) => Err(Error::Trailing),
            _ => Err(Error::Truncated),
        }
    }

    /// Appends a frame. Refuses empty, truncated, oversized, or ambiguous messages.
    /// Leaves `out` unchanged on error.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let msg = &self.message;
        if self.truncated
            || msg.is_empty()
            || msg.len() > MAX_MESSAGE_LEN
            || (self.framing == Framing::NonTransparent
                && (matches!(msg[0], b'1'..=b'9') || msg.contains(&b'\n')))
        {
            return Err(Error::Unwritable);
        }
        match self.framing {
            Framing::OctetCounting => {
                out.extend_from_slice(format!("{} ", msg.len()).as_bytes());
                out.extend_from_slice(msg);
            }
            Framing::NonTransparent => {
                out.extend_from_slice(msg);
                if msg.last() == Some(&b'\r') {
                    out.push(b'\r');
                }
                out.push(b'\n');
            }
        }
        Ok(())
    }
}

fn parse_pri(b: &[u8]) -> Option<(Priority, usize)> {
    if b.first() != Some(&b'<') {
        return None;
    }
    let digits = b[1..]
        .iter()
        .take(4)
        .take_while(|c| c.is_ascii_digit())
        .count();
    if digits == 0 || digits > 3 || (digits > 1 && b[1] == b'0') || b.get(1 + digits) != Some(&b'>')
    {
        return None;
    }
    let v = num(b, 1, digits)?;
    if v > u32::from(MAX_PRIVAL) {
        return None;
    }
    Some((Priority::from_value(v as u8)?, digits + 2))
}

/// The bytes from `pos` up to the next space or the end, moving `pos` past
/// them.
fn token<'a>(b: &'a [u8], pos: &mut usize) -> &'a [u8] {
    let rest = b.get(*pos..).unwrap_or(&[]);
    let n = rest.iter().position(|&c| c == b' ').unwrap_or(rest.len());
    *pos += n;
    &rest[..n]
}

/// Moves past the space at `pos`. The end of the bytes is
/// [`Error::Truncated`]; anything else is `err`.
fn space(b: &[u8], pos: &mut usize, err: Error) -> Result<(), Error> {
    match b.get(*pos) {
        Some(b' ') => {
            *pos += 1;
            Ok(())
        }
        None => Err(Error::Truncated),
        Some(_) => Err(err),
    }
}

/// An RFC 5424 header field: nil, or 1 to `max` printable ASCII bytes.
fn header_field(t: &[u8], max: usize, err: Error) -> Result<Option<String>, Error> {
    if t.is_empty() {
        // Two spaces in a row, or a space at the very end.
        return Err(err);
    }
    if t == b"-" {
        return Ok(None);
    }
    if t.len() > max || !t.iter().all(|&c| is_print(c)) {
        return Err(err);
    }
    Ok(Some(String::from_utf8_lossy(t).into_owned()))
}

/// Writes `[id name="value" ...]` at the end of `out`. Returns
/// [`Error::Unwritable`] once the message would pass [`MAX_MESSAGE_LEN`].
/// The caller stages `out` so a refused message leaves its output unchanged.
/// In values, `"`, `]` and a backslash are escaped,
/// except a backslash followed by a character that is none of the three:
/// that is an invalid escape, which reads back as the same backslash and
/// is kept as it is (RFC 5424 section 6.3.3).
fn write_sd_element(out: &mut Vec<u8>, id: &str, params: &[SdParam]) -> Result<(), Error> {
    if params.len() > MAX_SD_PARAMS {
        return Err(Error::Unwritable);
    }
    append(out, b"[")?;
    append(out, id.as_bytes())?;
    for p in params {
        if !valid_field(&p.name, MAX_SD_NAME, b"=\"]") {
            return Err(Error::Unwritable);
        }
        append(out, b" ")?;
        append(out, p.name.as_bytes())?;
        append(out, b"=\"")?;
        let v = p.value.as_bytes();
        for (i, &c) in v.iter().enumerate() {
            let escape = match c {
                b'"' | b']' => true,
                b'\\' => matches!(v.get(i + 1), None | Some(b'"' | b'\\' | b']')),
                _ => false,
            };
            if escape {
                append(out, b"\\")?;
            }
            append(out, &[c])?;
        }
        append(out, b"\"")?;
    }
    append(out, b"]")
}

fn append(out: &mut Vec<u8>, bytes: &[u8]) -> Result<(), Error> {
    append_bounded::<()>(bytes, 1, out, MAX_MESSAGE_LEN).map_err(|_| Error::Unwritable)
}

fn valid_field(s: &str, max: usize, forbidden: &[u8]) -> bool {
    !s.is_empty() && s.len() <= max && s.bytes().all(|c| is_print(c) && !forbidden.contains(&c))
}

/// Reads RFC 5424 structured data at `pos`: the nil value or one or more
/// elements.
fn parse_sd(b: &[u8], pos: &mut usize) -> Result<Vec<SdElement>, Error> {
    let err = Error::StructuredData;
    let mut elements: Vec<SdElement> = Vec::new();
    match b.get(*pos) {
        None => return Err(Error::Truncated),
        Some(b'-') => {
            *pos += 1;
            return Ok(elements);
        }
        Some(b'[') => {}
        Some(_) => return Err(err),
    }
    while b.get(*pos) == Some(&b'[') {
        if elements.len() == MAX_SD_ELEMENTS {
            return Err(err);
        }
        *pos += 1;
        let id = sd_name_at(b, pos)?;
        if !is_sd_id(&id) {
            return Err(err);
        }
        if elements.iter().any(|e| e.id == id) {
            return Err(Error::DuplicateSdId);
        }
        let mut params = Vec::new();
        loop {
            match b.get(*pos) {
                Some(b']') => {
                    *pos += 1;
                    break;
                }
                Some(b' ') => *pos += 1,
                _ => return Err(err),
            }
            if params.len() == MAX_SD_PARAMS {
                return Err(err);
            }
            let name = sd_name_at(b, pos)?;
            if b.get(*pos) != Some(&b'=') || b.get(*pos + 1) != Some(&b'"') {
                return Err(err);
            }
            *pos += 2;
            let mut value = Vec::new();
            loop {
                match b.get(*pos) {
                    None | Some(b']') => return Err(err),
                    Some(b'"') => {
                        *pos += 1;
                        break;
                    }
                    Some(b'\\') => match b.get(*pos + 1) {
                        Some(&c @ (b'"' | b'\\' | b']')) => {
                            value.push(c);
                            *pos += 2;
                        }
                        // Any other escape is a plain backslash.
                        _ => {
                            value.push(b'\\');
                            *pos += 1;
                        }
                    },
                    Some(&c) => {
                        value.push(c);
                        *pos += 1;
                    }
                }
            }
            let value = String::from_utf8(value).map_err(|_| err)?;
            params.push(SdParam { name, value });
        }
        elements.push(SdElement { id, params });
    }
    Ok(elements)
}

/// An SD-NAME at `pos`: 1 to [`MAX_SD_NAME`] printable ASCII bytes other
/// than `=`, space, `]` and `"`.
fn sd_name_at(b: &[u8], pos: &mut usize) -> Result<String, Error> {
    let rest = b.get(*pos..).unwrap_or(&[]);
    let n = rest
        .iter()
        .take(MAX_SD_NAME + 1)
        .take_while(|&&c| is_sd_name(c))
        .count();
    if n == 0 || n > MAX_SD_NAME {
        return Err(Error::StructuredData);
    }
    *pos += n;
    Ok(String::from_utf8_lossy(&rest[..n]).into_owned())
}

fn is_sd_name(c: u8) -> bool {
    is_print(c) && !matches!(c, b'=' | b']' | b'"')
}

/// Whether an SD-NAME may be an SD-ID. RFC 5424 section 6.3.2: a name
/// with an at-sign is `name@<private enterprise number>`, where the name
/// holds no at-sign and the number is decimal, its parts split by periods,
/// such as `32473` or `32473.1.2`.
fn is_sd_id(id: &str) -> bool {
    let Some((name, pen)) = id.split_once('@') else {
        return true;
    };
    !name.is_empty()
        && pen
            .split('.')
            .all(|p| !p.is_empty() && p.bytes().all(|c| c.is_ascii_digit()))
}

fn is_print(c: u8) -> bool {
    (33..=126).contains(&c)
}

/// The tag, process ID and content of an RFC 3164 message part, if it
/// starts with a tag.
fn split_tag(m: &[u8]) -> Option<(String, Option<String>, &[u8])> {
    let n = m
        .iter()
        .take(MAX_TAG + 1)
        .take_while(|&&c| is_print(c) && !matches!(c, b'[' | b']' | b':'))
        .count();
    if n == 0 || n > MAX_TAG {
        return None;
    }
    let tag = String::from_utf8_lossy(&m[..n]).into_owned();
    let mut i = n;
    let mut pid = None;
    if m.get(i) == Some(&b'[') {
        let rest = &m[i + 1..];
        let p = rest
            .iter()
            .take(MAX_PID + 1)
            .take_while(|&&c| is_print(c) && c != b']')
            .count();
        if p == 0 || p > MAX_PID || rest.get(p) != Some(&b']') {
            return None;
        }
        pid = Some(String::from_utf8_lossy(&rest[..p]).into_owned());
        i += p + 2;
    }
    if m.get(i) != Some(&b':') {
        return None;
    }
    i += 1;
    if m.get(i) == Some(&b' ') {
        i += 1;
    }
    Some((tag, pid, &m[i..]))
}

/// The `n` decimal digits at `t[i..]` as a number, if they are all there
/// and all digits. `n` is at most 9, so the number fits.
fn num(t: &[u8], i: usize, n: usize) -> Option<u32> {
    let d = t.get(i..i.checked_add(n)?)?;
    if n == 0 || n > 9 || !d.iter().all(|c| c.is_ascii_digit()) {
        return None;
    }
    Some(d.iter().fold(0, |v, &c| v * 10 + u32::from(c - b'0')))
}

fn expect(t: &[u8], i: usize, c: u8) -> Option<()> {
    (t.get(i) == Some(&c)).then_some(())
}

/// Checks shared by this module's tests and its fuzz target.
#[cfg(any(test, fuzzing))]
#[doc(hidden)]
pub mod harness {
    use super::{
        BsdMessage, BsdTimestamp, Entry, Frame, Frames, MAX_BUFFERED, MAX_MESSAGE_LEN, Message,
        Timestamp,
    };
    use fictionet::stdlib::codec::{Decode, Stream, Wire};
    use fictionet::stdlib::test_support::{assert_write, chunks, decode_all, decode_chunks};

    /// Checks message and timestamp round trips.
    pub fn check_round_trip(raw: &[u8]) {
        if let Ok(value) = Message::parse(raw) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = BsdMessage::parse(raw) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = Entry::parse(raw) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = Timestamp::parse(raw) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = BsdTimestamp::parse(raw) {
            assert_write(&value).unwrap();
        }
    }

    /// Checks frame and entry decoding, frame bounds, and round trips.
    pub fn check_stream(data: &[u8]) {
        assert_eq!(
            decode_chunks(
                &mut Stream::new(Frames::new()),
                chunks(data, &[1, 7, 64]),
                |s| assert!(s.allocated() <= 2 * MAX_BUFFERED)
            ),
            decode_all(Frames::new, data)
        );
        assert_eq!(
            decode_chunks(
                &mut Stream::new(Frames::new().map(|frame| Entry::parse(&frame.message))),
                chunks(data, &[1, 7, 64]),
                |s| assert!(s.allocated() <= 2 * MAX_BUFFERED)
            ),
            decode_all(
                || Frames::new().map(|frame| Entry::parse(&frame.message)),
                data
            )
        );
        if let Ok(value) = Frame::parse(data) {
            assert_write(&value).unwrap();
        }
        for frame in decode_all(Frames::new, data).0 {
            assert!(!frame.message.is_empty() && frame.message.len() <= MAX_MESSAGE_LEN);
            let _ = assert_write(&frame);
            check_round_trip(&frame.message);
        }
    }
}


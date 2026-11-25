//! Declarative packetdrill events driven through the existing in-process stack.
//! Shell commands, embedded code and unrepresented socket operations are errors.

use std::collections::VecDeque;
use std::net::{IpAddr, Ipv4Addr, SocketAddr};

use crate::scenarios::{SUBJECT_MAC, SUBJECT_V4};
use crate::stack::{Stack, TcpOptions};
use crate::wire::{self, Segment, Tcp, Transport, flag};

const PEER_MAC: [u8; 6] = [2, 0, 0, 0, 0, 2];
const PEER_IP: [u8; 4] = [10, 0, 0, 2];
const PEER_PORT: u16 = 8080;
const LOCAL_PORT: u16 = 50000;
const PEER_ISN: u32 = 1_000_000;

/// Whether a diagnostic is a failed assertion or a step the adapter cannot run.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    /// The stack did something other than the script asserts.
    Failed,
    /// The script needs an operation the stack interface cannot exercise.
    Unsupported,
}

/// A source-located unsupported statement or failed assertion.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Diagnostic {
    /// One-based original source line.
    pub line: usize,
    /// Exact unsupported operation or failed assertion.
    pub message: String,
    /// Failed assertion or unsupported step.
    pub kind: Kind,
}

impl std::fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "line {}: {}", self.line, self.message)
    }
}

impl std::error::Error for Diagnostic {}

fn problem(line: usize, message: impl Into<String>) -> Diagnostic {
    Diagnostic {
        line,
        message: message.into(),
        kind: Kind::Failed,
    }
}

fn unsupported(line: usize, message: impl Into<String>) -> Diagnostic {
    Diagnostic {
        line,
        message: message.into(),
        kind: Kind::Unsupported,
    }
}

#[derive(Debug, Clone)]
struct Packet {
    flags: u8,
    seq: u32,
    ack: Option<u32>,
    window: Option<u16>,
    length: usize,
    options: Option<Vec<u8>>,
}

/// The result a script expects from a read call.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ReadResult {
    /// This many octets; zero is end of stream.
    Octets(usize),
    /// `-1 EAGAIN`: nothing to read on a nonblocking descriptor.
    WouldBlock,
}

#[derive(Debug, Clone)]
enum Action {
    Socket {
        nonblocking: bool,
    },
    ReuseAddress,
    GetFlags {
        nonblocking: bool,
    },
    Nonblocking(i32),
    Blocking(i32),
    SocketError,
    Bind,
    Listen {
        backlog: u32,
    },
    Accept,
    Connect,
    BlockingConnect(i64),
    Write {
        fd: i32,
        length: usize,
    },
    Read {
        fd: i32,
        length: usize,
        result: ReadResult,
    },
    Close(i32),
    Incoming(Packet),
    Outgoing(Packet),
}

#[derive(Debug, Clone)]
struct Event {
    line: usize,
    time_us: i64,
    action: Action,
}

/// A completely parsed script. Unsupported statements prevent execution.
#[derive(Debug, Clone)]
pub struct Script {
    events: Vec<Event>,
    options: TcpOptions,
    layout: OptionLayout,
}

/// How outgoing TCP options are compared with the script.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OptionLayout {
    /// Byte for byte, as packetdrill compares them: order and padding count.
    Exact,
    /// Every option's kind and value must match; their order and NOP/EOL
    /// padding are not compared.
    AnyOrder,
}

impl Script {
    /// Compares outgoing options without their order or padding, and gives the
    /// socket the large receive buffer the audited blocking-connect port uses,
    /// so a stack can advertise the window scale Linux's defaults give.
    ///
    /// RFC 9293 section 3.1 sets no option order; this mode lets a script run
    /// past a layout difference while every option value is still checked.
    #[must_use]
    pub const fn with_any_option_order(mut self) -> Self {
        self.layout = OptionLayout::AnyOrder;
        self.options.rx_bytes = 15 * 1024 * 1024;
        self.options.tx_bytes = 256 * 1024;
        self
    }
}

fn integer<T: std::str::FromStr>(text: &str, line: usize) -> Result<T, Diagnostic> {
    text.parse()
        .map_err(|_| problem(line, format!("invalid integer {text:?}")))
}

fn time_us(text: &str, line: usize) -> Result<i64, Diagnostic> {
    if text.starts_with(['-', '+']) || text.is_empty() || text == "." {
        return Err(problem(line, "invalid or negative time"));
    }
    let (seconds, fraction) = text.split_once('.').unwrap_or((text, ""));
    if fraction.len() > 6 || !fraction.bytes().all(|x| x.is_ascii_digit()) {
        return Err(problem(line, "unsupported time precision or time range"));
    }
    let whole = if seconds.is_empty() {
        0
    } else {
        integer::<i64>(seconds, line)?
    };
    let micros = if fraction.is_empty() {
        0
    } else {
        integer::<i64>(fraction, line)?
    };
    let scale = 10_i64.pow(6 - fraction.len() as u32);
    whole
        .checked_mul(1_000_000)
        .and_then(|x| x.checked_add(micros * scale))
        .filter(|x| *x >= 0)
        .ok_or_else(|| problem(line, "time overflow or negative time"))
}

fn flags(text: &str, line: usize) -> Result<u8, Diagnostic> {
    let mut bits = 0;
    for letter in text.chars() {
        bits |= match letter {
            'S' => flag::SYN,
            '.' => flag::ACK,
            'F' => flag::FIN,
            'R' => flag::RST,
            'P' => flag::PSH,
            '-' => 0,
            _ => return Err(problem(line, format!("unsupported TCP flag {letter}"))),
        };
    }
    Ok(bits)
}

fn options(text: &str, line: usize) -> Result<Option<Vec<u8>>, Diagnostic> {
    if text == "..." {
        return Ok(None);
    }
    let mut bytes = Vec::new();
    for option in text.split(',').map(str::trim) {
        if option == "eol" {
            bytes.push(0);
        } else if option == "nop" {
            bytes.push(1);
        } else if option == "sackOK" {
            bytes.extend([4, 2]);
        } else if let Some(value) = option.strip_prefix("mss ") {
            bytes.extend([2, 4]);
            bytes.extend(integer::<u16>(value, line)?.to_be_bytes());
        } else if let Some(value) = option.strip_prefix("TS val ") {
            let (value, echo) = value
                .split_once(" ecr ")
                .ok_or_else(|| problem(line, "missing timestamp echo"))?;
            bytes.extend([8, 10]);
            bytes.extend(integer::<u32>(value, line)?.to_be_bytes());
            bytes.extend(integer::<u32>(echo, line)?.to_be_bytes());
        } else if let Some(blocks) = option.strip_prefix("sack ") {
            // Edges stay relative here; the runner maps them to the sequence
            // space of the side being acknowledged.
            let blocks: Vec<&str> = blocks.split_whitespace().collect();
            if blocks.is_empty() || blocks.len() > 4 {
                return Err(problem(line, "SACK needs one to four blocks"));
            }
            bytes.extend([5, 2 + 8 * blocks.len() as u8]);
            for block in blocks {
                let (left, right) = block
                    .split_once(':')
                    .ok_or_else(|| problem(line, "SACK block without a colon"))?;
                bytes.extend(integer::<u32>(left, line)?.to_be_bytes());
                bytes.extend(integer::<u32>(right, line)?.to_be_bytes());
            }
        } else if let Some(value) = option.strip_prefix("wscale ") {
            bytes.extend([3, 3, integer::<u8>(value, line)?]);
        } else {
            return Err(problem(line, format!("unsupported TCP option {option:?}")));
        }
    }
    while !bytes.len().is_multiple_of(4) {
        bytes.push(1);
    }
    Ok(Some(bytes))
}

fn packet(text: &str, line: usize) -> Result<Packet, Diagnostic> {
    let (body, opts) = if let Some((body, opts)) = text.split_once('<') {
        let opts = opts
            .strip_suffix('>')
            .ok_or_else(|| problem(line, "unclosed TCP options"))?;
        (body.trim(), options(opts, line)?)
    } else {
        (text, Some(Vec::new()))
    };
    let mut words = body.split_whitespace();
    let bits = flags(
        words.next().ok_or_else(|| problem(line, "missing flags"))?,
        line,
    )?;
    let range = words
        .next()
        .ok_or_else(|| problem(line, "missing sequence range"))?;
    let (start, rest) = range
        .split_once(':')
        .ok_or_else(|| problem(line, "missing sequence colon"))?;
    let (end, length) = rest
        .split_once('(')
        .ok_or_else(|| problem(line, "missing payload length"))?;
    let length = length
        .strip_suffix(')')
        .ok_or_else(|| problem(line, "unclosed payload length"))?;
    let length = integer::<usize>(length, line)?;
    if length > 65_535 {
        return Err(problem(line, "TCP payload exceeds IP packet capacity"));
    }
    let seq = integer::<u32>(start, line)?;
    if integer::<u32>(end, line)?.wrapping_sub(seq) as usize != length {
        return Err(problem(
            line,
            "sequence range disagrees with payload length",
        ));
    }
    if opts.as_ref().is_some_and(|bytes| bytes.len() > 40)
        || length + opts.as_ref().map_or(0, Vec::len) + 40 > 65_535
    {
        return Err(problem(line, "TCP header or packet exceeds IP capacity"));
    }
    let mut result = Packet {
        flags: bits,
        seq,
        ack: None,
        window: None,
        length,
        options: opts,
    };
    while let Some(word) = words.next() {
        let value = words
            .next()
            .ok_or_else(|| problem(line, "missing packet field value"))?;
        match word {
            "ack" => result.ack = Some(integer(value, line)?),
            "win" => result.window = Some(integer(value, line)?),
            _ => return Err(problem(line, format!("unsupported packet field {word:?}"))),
        }
    }
    Ok(result)
}

fn action(text: &str, line: usize) -> Result<Action, Diagnostic> {
    if let Some(p) = text.strip_prefix("< ") {
        let packet = packet(p, line)?;
        if packet.options.is_none() {
            return Err(problem(
                line,
                "incoming wildcard options have no concrete encoding",
            ));
        }
        return Ok(Action::Incoming(packet));
    }
    if let Some(p) = text.strip_prefix("> ") {
        return Ok(Action::Outgoing(packet(p, line)?));
    }
    match text {
        "socket(..., SOCK_STREAM, IPPROTO_TCP) = 3" => {
            return Ok(Action::Socket { nonblocking: false });
        }
        "socket(..., SOCK_STREAM|SOCK_NONBLOCK, IPPROTO_TCP) = 3" => {
            return Ok(Action::Socket { nonblocking: true });
        }
        "setsockopt(3, SOL_SOCKET, SO_REUSEADDR, [1], 4) = 0" => return Ok(Action::ReuseAddress),
        "fcntl(3, F_GETFL) = 0x2 (flags O_RDWR)" => {
            return Ok(Action::GetFlags { nonblocking: false });
        }
        "fcntl(3, F_GETFL) = 0x802 (flags O_RDWR|O_NONBLOCK)" => {
            return Ok(Action::GetFlags { nonblocking: true });
        }
        "getsockopt(3, SOL_SOCKET, SO_ERROR, [0], [4]) = 0" => return Ok(Action::SocketError),
        "connect(3, ..., ...) = -1 EINPROGRESS (Operation now in progress)" => {
            return Ok(Action::Connect);
        }
        "bind(3, ..., ...) = 0" => return Ok(Action::Bind),
        _ => {}
    }
    syscall(text, line)
}

/// Splits `name(arguments) = result` at top-level commas.
fn call_parts(text: &str) -> Option<(&str, Vec<&str>, &str)> {
    let open = text.find('(')?;
    let mut depth = 0_i32;
    let mut close = None;
    for (index, byte) in text.bytes().enumerate().skip(open) {
        match byte {
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => {
                depth -= 1;
                if depth == 0 {
                    close = Some(index);
                    break;
                }
            }
            _ => {}
        }
    }
    let close = close?;
    let inner = &text[open + 1..close];
    let mut arguments = Vec::new();
    let (mut depth, mut start) = (0_i32, 0);
    for (index, byte) in inner.bytes().enumerate() {
        match byte {
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth -= 1,
            b',' if depth == 0 => {
                arguments.push(inner[start..index].trim());
                start = index + 1;
            }
            _ => {}
        }
    }
    arguments.push(inner[start..].trim());
    let result = text[close + 1..].trim().strip_prefix('=')?.trim();
    Some((&text[..open], arguments, result))
}

fn descriptor(text: &str, line: usize) -> Result<i32, Diagnostic> {
    match integer::<i32>(text, line)? {
        fd @ (3 | 4) => Ok(fd),
        fd => Err(problem(line, format!("unsupported descriptor {fd}"))),
    }
}

fn syscall(text: &str, line: usize) -> Result<Action, Diagnostic> {
    let unknown = || problem(line, format!("unsupported syscall or statement: {text}"));
    let (name, arguments, result) = call_parts(text).ok_or_else(unknown)?;
    match (name, arguments.as_slice(), result) {
        ("listen", ["3", backlog], "0") => Ok(Action::Listen {
            backlog: integer(backlog, line)?,
        }),
        ("accept", ["3", "...", "..."], "4") => Ok(Action::Accept),
        ("fcntl", [fd, "F_SETFL", "O_RDWR|O_NONBLOCK"], "0") => {
            Ok(Action::Nonblocking(descriptor(fd, line)?))
        }
        ("fcntl", [fd, "F_SETFL", "O_RDWR"], "0") => Ok(Action::Blocking(descriptor(fd, line)?)),
        ("write", [fd, "...", length], written) | ("send", [fd, "...", length, "0"], written)
            if written == *length =>
        {
            Ok(Action::Write {
                fd: descriptor(fd, line)?,
                length: integer(length, line)?,
            })
        }
        ("read", [fd, "...", length], read) | ("recv", [fd, "...", length, "0"], read) => {
            let result = if read.starts_with("-1 EAGAIN") {
                ReadResult::WouldBlock
            } else {
                ReadResult::Octets(integer(read, line).map_err(|_| unknown())?)
            };
            Ok(Action::Read {
                fd: descriptor(fd, line)?,
                length: integer(length, line)?,
                result,
            })
        }
        ("close", [fd], "0") => Ok(Action::Close(descriptor(fd, line)?)),
        _ => Err(unknown()),
    }
}

/// Parse the supported declarative syntax without running upstream code.
///
/// # Errors
/// Any unrepresented setup, syscall, timing, or packet assertion.
pub fn parse(source: &str) -> Result<Script, Diagnostic> {
    let mut events = Vec::new();
    let mut previous = 0_i64;
    for (index, raw) in source.lines().enumerate() {
        let line = index + 1;
        let text = raw.split_once("//").map_or(raw, |p| p.0).trim();
        if text.is_empty() {
            continue;
        }
        if text.contains('`') || text.contains("%{") || text.starts_with("--") {
            return Err(problem(
                line,
                format!("unsupported executable/setup directive: {text}"),
            ));
        }
        let split = text
            .find(char::is_whitespace)
            .ok_or_else(|| problem(line, "missing timed statement"))?;
        let (stamp, statement) = text.split_at(split);
        let (stamp, finish) = stamp
            .split_once("...")
            .map_or((stamp, None), |(start, end)| (start, Some(end)));
        let relative = stamp.starts_with('+');
        let offset = time_us(stamp.strip_prefix('+').unwrap_or(stamp), line)?;
        let instant = if relative {
            previous.checked_add(offset)
        } else {
            Some(offset)
        }
        .ok_or_else(|| problem(line, "time overflow"))?;
        if instant < previous {
            return Err(problem(line, "time moved backwards"));
        }
        let operation = match finish {
            Some(end) if statement.trim() == "connect(3, ..., ...) = 0" => {
                let deadline = time_us(end, line)?;
                if deadline < instant {
                    return Err(problem(line, "syscall finishes before it starts"));
                }
                Action::BlockingConnect(deadline)
            }
            Some(_) => return Err(problem(line, "unsupported ranged syscall")),
            None => action(statement.trim(), line)?,
        };
        events.push(Event {
            line,
            time_us: instant,
            action: operation,
        });
        previous = instant;
    }
    if events.is_empty() {
        return Err(problem(1, "no runnable events"));
    }
    Ok(Script {
        events,
        options: TcpOptions {
            timestamps: true,
            congestion: crate::stack::Congestion::Cubic,
            ..TcpOptions::default()
        },
        layout: OptionLayout::Exact,
    })
}

/// Audited port of the pinned close-in-SYN-SENT timeline.
///
/// The sole defaults command is replaced by explicit socket settings; no command
/// is executed. The timeline stays below the initial RTO, with only this handshake.
///
/// # Errors
/// Any extra directive, syscall, or departure from this audited timeline.
pub fn audited_syn_close(source: &str) -> Result<Script, Diagnostic> {
    let script = audited_defaults(source)?;
    let expected_times = [0, 0, 0, 0, 0, 100_000, 100_000];
    if script.events.len() != expected_times.len()
        || script
            .events
            .iter()
            .zip(expected_times)
            .any(|(event, time)| event.time_us != time)
    {
        return Err(problem(1, "not the audited close-in-SYN-SENT timeline"));
    }
    audited_close_events(&script.events)?;
    Ok(script)
}

fn audited_defaults(source: &str) -> Result<Script, Diagnostic> {
    let mut directives = 0;
    let mut declarative = String::new();
    for (index, line) in source.lines().enumerate() {
        if line.trim().starts_with('`') {
            if !matches!(line.trim(), "`../common/defaults.sh`" | "`./defaults.sh`") {
                return Err(problem(
                    index + 1,
                    "not the audited one-line defaults directive",
                ));
            }
            directives += 1;
        } else {
            declarative.push_str(line);
        }
        declarative.push('\n');
    }
    if directives != 1 {
        return Err(problem(1, "expected one audited defaults directive"));
    }
    parse(&declarative)
}

fn audited_close_events(events: &[Event]) -> Result<(), Diagnostic> {
    match events {
        [
            Event {
                action: Action::Socket { nonblocking: false },
                ..
            },
            Event {
                action: Action::Nonblocking(3),
                ..
            },
            Event {
                action: Action::Connect,
                ..
            },
            Event {
                action: Action::Outgoing(syn),
                ..
            },
            Event {
                action: Action::Close(3),
                ..
            },
            Event {
                action: Action::Incoming(reply),
                ..
            },
            Event {
                action: Action::Outgoing(reset),
                ..
            },
        ] if syn.flags == flag::SYN
            && reply.flags == flag::SYN | flag::ACK
            && reset.flags == flag::RST
            && syn.length == 0
            && reply.length == 0
            && reset.length == 0 =>
        {
            Ok(())
        }
        _ => Err(problem(
            1,
            "not the audited close-in-SYN-SENT operation sequence",
        )),
    }
}

/// Audited port of the pinned blocking-connect handshake.
///
/// Socket buffers use the baseline maximum receive capacity to retain the
/// script's advertised scaling assertion; Linux autotuning is not emulated.
///
/// # Errors
/// Setup or events beyond the exact bounded handshake.
pub fn audited_blocking_connect(source: &str) -> Result<Script, Diagnostic> {
    let mut script = audited_defaults(source)?;
    match script.events.as_slice() {
        [socket, connect, syn, reply, ack]
            if matches!(socket.action, Action::Socket { nonblocking: false })
                && matches!(connect.action, Action::BlockingConnect(200_000))
                && matches!(&syn.action, Action::Outgoing(p) if p.flags == flag::SYN && p.length == 0)
                && matches!(&reply.action, Action::Incoming(p) if p.flags == flag::SYN | flag::ACK && p.length == 0)
                && matches!(&ack.action, Action::Outgoing(p) if p.flags == flag::ACK && p.length == 0)
                && [
                    socket.time_us,
                    connect.time_us,
                    syn.time_us,
                    reply.time_us,
                    ack.time_us,
                ] == [0, 100_000, 100_000, 200_000, 200_000] => {}
        _ => return Err(problem(1, "not the audited blocking-connect timeline")),
    }
    script.options.rx_bytes = 15 * 1024 * 1024;
    script.options.tx_bytes = 256 * 1024;
    Ok(script)
}

/// Audited port of the pinned local-close-then-remote-FIN exchange.
///
/// Retains the complete write and connection teardown below the initial RTO.
///
/// # Errors
/// Any setup, event or timing outside this reviewed exchange.
pub fn audited_local_close(source: &str) -> Result<Script, Diagnostic> {
    let script = audited_defaults(source)?;
    let events = &script.events;
    if events.len() != 13
        || events[0].time_us != 0
        || events[1..].iter().any(|event| event.time_us != 10_000)
        || !matches!(events[0].action, Action::Socket { nonblocking: false })
        || !matches!(events[1].action, Action::BlockingConnect(11_000))
        || !matches!(
            events[5].action,
            Action::Write {
                fd: 3,
                length: 1000
            }
        )
        || !matches!(events[8].action, Action::Close(3))
    {
        return Err(problem(1, "not the audited local-close exchange"));
    }
    for (index, outgoing, flags, length) in [
        (2, true, flag::SYN, 0),
        (3, false, flag::SYN | flag::ACK, 0),
        (4, true, flag::ACK, 0),
        (6, true, flag::PSH | flag::ACK, 1000),
        (7, false, flag::ACK, 0),
        (9, true, flag::FIN | flag::ACK, 0),
        (10, false, flag::ACK, 0),
        (11, false, flag::FIN | flag::ACK, 0),
        (12, true, flag::ACK, 0),
    ] {
        let ((Action::Outgoing(packet), true) | (Action::Incoming(packet), false)) =
            (&events[index].action, outgoing)
        else {
            return Err(problem(events[index].line, "unexpected exchange direction"));
        };
        if packet.flags != flags || packet.length != length {
            return Err(problem(events[index].line, "unexpected exchange packet"));
        }
    }
    Ok(script)
}

fn timestamp_offset(options: &[u8]) -> Option<usize> {
    let mut offset = 0;
    while offset < options.len() {
        match options[offset] {
            0 => break,
            1 => offset += 1,
            8 if options.get(offset + 1) == Some(&10) && offset + 10 <= options.len() => {
                return Some(offset + 2);
            }
            _ => {
                let length = usize::from(*options.get(offset + 1)?);
                if length < 2 {
                    break;
                }
                offset += length;
            }
        }
    }
    None
}

/// Kind, start and length of each option before the end-of-list option.
fn option_spans(options: &[u8]) -> Vec<(u8, usize, usize)> {
    let mut spans = Vec::new();
    let mut offset = 0;
    while offset < options.len() {
        match options[offset] {
            0 => break,
            1 => offset += 1,
            kind => {
                let Some(&length) = options.get(offset + 1) else {
                    break;
                };
                let length = usize::from(length);
                if length < 2 || offset + length > options.len() {
                    break;
                }
                spans.push((kind, offset, length));
                offset += length;
            }
        }
    }
    spans
}

/// Each option's bytes, sorted, without NOP and EOL padding.
fn option_set(options: &[u8]) -> Vec<&[u8]> {
    let mut set: Vec<&[u8]> = option_spans(options)
        .into_iter()
        .map(|(_, start, length)| &options[start..start + length])
        .collect();
    set.sort_unstable();
    set
}

/// Adds `delta` to every SACK block edge.
fn shift_sack(options: &mut [u8], delta: u32) {
    for (kind, start, length) in option_spans(options) {
        if kind != 5 {
            continue;
        }
        for edge in (start + 2..start + length)
            .step_by(4)
            .filter(|e| e + 4 <= start + length)
        {
            let value = read_timestamp(options, edge).wrapping_add(delta);
            options[edge..edge + 4].copy_from_slice(&value.to_be_bytes());
        }
    }
}

const fn read_timestamp(options: &[u8], offset: usize) -> u32 {
    u32::from_be_bytes([
        options[offset],
        options[offset + 1],
        options[offset + 2],
        options[offset + 3],
    ])
}

/// An open descriptor: the stack socket behind it and its blocking mode.
#[derive(Debug, Clone, Copy)]
struct Descriptor {
    socket: usize,
    nonblocking: bool,
}

/// What binding the one local port has been exercised by.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Binding {
    Unbound,
    /// `bind` returned 0 on this line; the stack has not used the port yet.
    Pending(usize),
    /// A stack LISTEN or OPEN took the bound port.
    Used,
}

struct Runner<'a> {
    subject: &'a mut dyn Stack,
    /// Descriptors 3 and 4.
    fds: [Option<Descriptor>; 2],
    created: bool,
    accepted: bool,
    binding: Binding,
    listening: bool,
    /// Why the stack gave no listener for descriptor 3 after `accept`.
    listener_refused: Option<String>,
    /// The local ISN as the script writes it and as the stack chose it.
    local_isn: Option<(u32, u32)>,
    /// The peer ISN on the wire: the first incoming SYN's sequence number.
    remote_isn: Option<u32>,
    timestamp_origin: Option<(u32, u32)>,
    output: VecDeque<(i64, Vec<u8>, Tcp)>,
    now_us: i64,
    connect_deadline: Option<i64>,
    options: TcpOptions,
    layout: OptionLayout,
}

fn tcp_option_bytes(frame: &[u8]) -> &[u8] {
    let start = 14 + usize::from(frame[14] & 15) * 4;
    let end = start + usize::from(frame[start + 12] >> 4) * 4;
    &frame[start + 20..end]
}

fn offload_continuation(first: &Tcp, first_frame: &[u8], next: &Tcp, next_frame: &[u8]) -> bool {
    let control = !(flag::PSH | flag::FIN);
    !first.payload.is_empty()
        && !next.payload.is_empty()
        && first.flags & (flag::SYN | flag::RST | flag::FIN) == 0
        && first.flags & control == next.flags & control
        && (first.flags & flag::PSH == 0 || next.flags & flag::PSH != 0)
        && next.seq == first.seq.wrapping_add(first.payload.len() as u32)
        && next.sport == first.sport
        && next.dport == first.dport
        && next.ack == first.ack
        && next.window == first.window
        && tcp_option_bytes(first_frame) == tcp_option_bytes(next_frame)
}

impl Runner<'_> {
    fn poll(&mut self, now_us: i64, line: usize) -> Result<(), Diagnostic> {
        crate::stack::set_clock(now_us);
        let mut frames = Vec::new();
        self.subject.poll(now_us, &mut frames);
        for frame in frames {
            let decoded = wire::parse(&frame)
                .ok_or_else(|| problem(line, "invalid emitted Ethernet frame"))?;
            match decoded.packet {
                wire::Packet::Arp { op: 1, target, .. }
                    if target == IpAddr::V4(Ipv4Addr::from(PEER_IP)) =>
                {
                    let IpAddr::V4(local) = SUBJECT_V4 else {
                        unreachable!()
                    };
                    self.subject.receive(wire::build_arp_reply(
                        PEER_MAC,
                        PEER_IP,
                        SUBJECT_MAC,
                        local.octets(),
                    ));
                }
                wire::Packet::Ip(ip) => {
                    if let Transport::Tcp(tcp) = ip.transport {
                        if !ip.header_ok
                            || ip.src != SUBJECT_V4
                            || ip.dst != IpAddr::V4(Ipv4Addr::from(PEER_IP))
                            || ip
                                .fragment
                                .is_some_and(|(offset, more, _)| offset != 0 || more)
                        {
                            return Err(problem(line, "outgoing IP envelope is invalid"));
                        }
                        if !tcp.checksum_ok {
                            return Err(problem(line, "outgoing TCP checksum is invalid"));
                        }
                        self.output.push_back((now_us, frame, tcp));
                    }
                }
                _ => {}
            }
        }
        if let Some(deadline) = self.connect_deadline {
            let socket = self.socket(3, line)?;
            if self.subject.tcp_state(socket) == crate::stack::TcpState::Established {
                if now_us > deadline {
                    return Err(problem(
                        line,
                        "blocking connect completed after its deadline",
                    ));
                }
                self.connect_deadline = None;
            } else if now_us > deadline {
                return Err(problem(
                    line,
                    "blocking connect did not finish in its time window",
                ));
            }
        }
        Ok(())
    }

    fn advance(&mut self, target_us: i64, line: usize) -> Result<(), Diagnostic> {
        let mut polls = 0;
        while self.now_us < target_us {
            let due = self.subject.poll_at(self.now_us).unwrap_or(target_us);
            let next = due.max(self.now_us + 1).min(target_us);
            self.poll(next, line)?;
            self.now_us = next;
            polls += 1;
            if polls > 1_000_000 {
                return Err(problem(line, "stack did not advance its polling deadline"));
            }
        }
        Ok(())
    }

    fn incoming(&mut self, packet: &Packet, line: usize) -> Result<(), Diagnostic> {
        let ack = match packet.ack {
            Some(relative) => self
                .local_isn
                .ok_or_else(|| problem(line, "ACK precedes observed local ISN"))?
                .1
                .wrapping_add(relative),
            None => 0,
        };
        let mut options = packet
            .options
            .clone()
            .ok_or_else(|| problem(line, "incoming wildcard options have no concrete encoding"))?;
        if option_spans(&options).iter().any(|span| span.0 == 5) {
            let (_, isn) = self
                .local_isn
                .ok_or_else(|| problem(line, "SACK precedes observed local ISN"))?;
            shift_sack(&mut options, isn);
        }
        if let Some(offset) = timestamp_offset(&options) {
            let echo = read_timestamp(&options, offset + 4);
            if echo != 0 {
                // The echo names a local timestamp in the script's time base.
                let (script_base, actual_base) = self.timestamp_origin.ok_or_else(|| {
                    problem(line, "timestamp echo precedes any observed local timestamp")
                })?;
                let actual = actual_base.wrapping_add(echo.wrapping_sub(script_base));
                options[offset + 4..offset + 8].copy_from_slice(&actual.to_be_bytes());
            }
        }
        // As packetdrill maps them: a SYN carries the script's number, and the
        // first SYN's number is the origin of every later one.
        let syn = packet.flags & flag::SYN != 0;
        if syn && self.remote_isn.is_none() {
            self.remote_isn = Some(PEER_ISN.wrapping_add(packet.seq));
        }
        let origin = if syn { PEER_ISN } else { self.remote_origin() };
        let segment = Segment {
            sport: PEER_PORT,
            dport: LOCAL_PORT,
            seq: origin.wrapping_add(packet.seq),
            ack,
            flags: packet.flags,
            window: packet.window.unwrap_or(65535),
            options,
            payload: vec![0; packet.length],
            bad_checksum: false,
        };
        let IpAddr::V4(local) = SUBJECT_V4 else {
            unreachable!()
        };
        self.subject.receive(wire::build_tcp4(
            (PEER_MAC, SUBJECT_MAC),
            PEER_IP,
            local.octets(),
            &segment,
        ));
        Ok(())
    }

    fn remote_origin(&self) -> u32 {
        self.remote_isn.unwrap_or(PEER_ISN)
    }

    fn join_offload(&mut self, actual: &mut Tcp, frame: &[u8], sent_us: i64, length: usize) {
        // One offload assertion represents contiguous payload sent together
        // with a common header. The final segment supplies PSH and FIN.
        while actual.payload.len() < length {
            let Some((next_us, next_frame, next)) = self.output.front() else {
                break;
            };
            if *next_us != sent_us || !offload_continuation(actual, frame, next, next_frame) {
                break;
            }
            let (_, _, next) = self.output.pop_front().expect("peeked segment");
            actual.flags = next.flags;
            actual.payload.extend(next.payload);
        }
    }

    fn outgoing(&mut self, expected: &Packet, line: usize) -> Result<(), Diagnostic> {
        let (sent_us, frame, mut actual) = self
            .output
            .pop_front()
            .ok_or_else(|| problem(line, "expected TCP packet was not emitted"))?;
        self.join_offload(&mut actual, &frame, sent_us, expected.length);
        if sent_us != self.now_us {
            return Err(problem(
                line,
                format!(
                    "TCP packet emitted at {sent_us}us, expected {}us",
                    self.now_us
                ),
            ));
        }
        let syn = expected.flags & flag::SYN != 0;
        if self.local_isn.is_none() && syn {
            self.local_isn = Some((expected.seq, actual.seq));
        }
        let (script_isn, live_isn) = self
            .local_isn
            .ok_or_else(|| problem(line, "outgoing packet has no established sequence origin"))?;
        let isn = if syn {
            live_isn.wrapping_sub(script_isn)
        } else {
            live_isn
        };
        let remote = self.remote_origin();
        if actual.sport != LOCAL_PORT
            || actual.dport != PEER_PORT
            || actual.flags != expected.flags
            || actual.seq != isn.wrapping_add(expected.seq)
            || actual.payload.len() != expected.length
            || actual.payload.iter().any(|byte| *byte != 0)
        {
            return Err(problem(
                line,
                format!(
                    "TCP flags/sequence/ports/length mismatch: {}",
                    describe(&actual, isn, remote)
                ),
            ));
        }
        if expected
            .ack
            .is_some_and(|n| actual.ack != remote.wrapping_add(n))
            || expected.window.is_some_and(|n| actual.window != n)
        {
            return Err(problem(
                line,
                format!(
                    "TCP ACK/window mismatch: {}",
                    describe(&actual, isn, remote)
                ),
            ));
        }
        if let Some(options) = &expected.options {
            self.outgoing_options(options, &frame, line)?;
        }
        Ok(())
    }

    fn outgoing_options(
        &mut self,
        options: &[u8],
        frame: &[u8],
        line: usize,
    ) -> Result<(), Diagnostic> {
        let mut actual = tcp_option_bytes(frame).to_vec();
        shift_sack(&mut actual, self.remote_origin().wrapping_neg());
        if let (Some(script_offset), Some(actual_offset)) =
            (timestamp_offset(options), timestamp_offset(&actual))
        {
            let script_ts = read_timestamp(options, script_offset);
            let actual_ts = read_timestamp(&actual, actual_offset);
            let (script_base, actual_base) =
                *self.timestamp_origin.get_or_insert((script_ts, actual_ts));
            let normalized = script_base.wrapping_add(actual_ts.wrapping_sub(actual_base));
            actual[actual_offset..actual_offset + 4].copy_from_slice(&normalized.to_be_bytes());
        }
        let differ = match self.layout {
            OptionLayout::Exact => actual != options,
            OptionLayout::AnyOrder => option_set(&actual) != option_set(options),
        };
        if differ {
            return Err(problem(
                line,
                format!("TCP options mismatch: expected {options:?}, actual {actual:?}"),
            ));
        }
        Ok(())
    }

    fn event(&mut self, event: &Event) -> Result<(), Diagnostic> {
        self.advance(event.time_us, event.line)?;
        if self.connect_deadline.is_some()
            && !matches!(event.action, Action::Incoming(_) | Action::Outgoing(_))
        {
            return Err(problem(
                event.line,
                "socket syscall precedes blocking connect completion",
            ));
        }
        let line = event.line;
        match &event.action {
            Action::Socket { nonblocking } => {
                if self.created {
                    return Err(unsupported(line, "multiple sockets are unsupported"));
                }
                self.created = true;
                self.fds[0] = Some(Descriptor {
                    socket: self.subject.tcp_socket(&self.options),
                    nonblocking: *nonblocking,
                });
            }
            Action::ReuseAddress => {
                // The one socket has an exclusive local endpoint.
                self.socket(3, line)?;
            }
            Action::GetFlags { nonblocking } => {
                if self.descriptor(3, line)?.nonblocking != *nonblocking {
                    return Err(problem(line, "F_GETFL flags differ from the socket"));
                }
            }
            Action::Nonblocking(fd) | Action::Blocking(fd) => {
                self.descriptor(*fd, line)?;
                if let Some(open) = &mut self.fds[slot(*fd)] {
                    open.nonblocking = matches!(event.action, Action::Nonblocking(_));
                }
            }
            Action::SocketError => self.socket_error(line)?,
            Action::Bind => {
                self.socket(3, line)?;
                if self.binding != Binding::Unbound || self.listening {
                    return Err(unsupported(line, "rebinding a socket is unsupported"));
                }
                // The stack interface binds at LISTEN or OPEN; the result is
                // checked when one of them takes the port.
                self.binding = Binding::Pending(line);
            }
            Action::Listen { backlog } => self.listen(*backlog, line)?,
            Action::Accept => self.accept(line)?,
            Action::Connect | Action::BlockingConnect(_) => self.connect(event)?,
            Action::Write { fd, length } => {
                let socket = self.socket(*fd, line)?;
                let taken = self.subject.tcp_send(socket, &vec![0; *length]);
                if taken != *length {
                    return Err(problem(
                        line,
                        format!("write took {taken} of the asserted {length} octets"),
                    ));
                }
            }
            Action::Read { fd, length, result } => self.read(*fd, *length, *result, line)?,
            Action::Close(fd) => {
                let socket = self.socket(*fd, line)?;
                self.subject.tcp_close(socket);
                self.fds[slot(*fd)] = None;
            }
            Action::Incoming(packet) => self.incoming(packet, line)?,
            Action::Outgoing(packet) => return self.outgoing(packet, line),
        }
        self.poll(self.now_us, line)?;
        self.poll(self.now_us, line)
    }

    const fn take_binding(&mut self) {
        if let Binding::Pending(_) = self.binding {
            self.binding = Binding::Used;
        }
    }

    fn listen(&mut self, backlog: u32, line: usize) -> Result<(), Diagnostic> {
        let socket = self.socket(3, line)?;
        let Binding::Pending(bind_line) = self.binding else {
            return Err(unsupported(line, "listen without an explicit bind"));
        };
        if self.listening {
            return Err(unsupported(line, "repeated listen is unsupported"));
        }
        if backlog == 0 {
            return Err(unsupported(line, "a zero backlog has no stack equivalent"));
        }
        self.subject.tcp_listen(socket, LOCAL_PORT).map_err(|e| {
            problem(
                line,
                format!("bind on line {bind_line} asserted 0, but LISTEN was refused: {e}"),
            )
        })?;
        self.take_binding();
        self.listening = true;
        let state = self.subject.tcp_state(socket);
        if state != crate::stack::TcpState::Listen {
            return Err(problem(
                line,
                format!("listen left the socket in {state:?}"),
            ));
        }
        Ok(())
    }

    fn accept(&mut self, line: usize) -> Result<(), Diagnostic> {
        use crate::stack::TcpState;
        let listener = self.descriptor(3, line)?;
        if !self.listening {
            return Err(problem(line, "accept on a socket that is not listening"));
        }
        if self.accepted {
            return Err(unsupported(
                line,
                "a second accepted connection is unsupported",
            ));
        }
        let state = self.subject.tcp_state(listener.socket);
        if matches!(
            state,
            TcpState::Listen | TcpState::SynReceived | TcpState::Closed
        ) {
            return Err(problem(
                line,
                format!("accept found no completed connection: listener is {state:?}"),
            ));
        }
        // The stack's listening socket becomes the connection. Descriptor 3
        // keeps listening, as the script's listener does, on a new stack socket.
        self.accepted = true;
        self.fds[1] = Some(Descriptor {
            socket: listener.socket,
            nonblocking: false,
        });
        let fresh = self.subject.tcp_socket(&self.options);
        match self.subject.tcp_listen(fresh, LOCAL_PORT) {
            Ok(()) => {
                self.fds[0] = Some(Descriptor {
                    socket: fresh,
                    nonblocking: listener.nonblocking,
                });
            }
            Err(e) => {
                self.fds[0] = None;
                self.listener_refused = Some(e);
            }
        }
        Ok(())
    }

    fn read(
        &mut self,
        fd: i32,
        length: usize,
        expected: ReadResult,
        line: usize,
    ) -> Result<(), Diagnostic> {
        use crate::stack::Received;
        let open = self.descriptor(fd, line)?;
        let mut buffer = vec![0xa5; length];
        let mut total = 0;
        let mut finished = false;
        while total < length {
            match self.subject.tcp_recv(open.socket, &mut buffer[total..]) {
                Received::Data(0) | Received::Nothing => break,
                Received::Data(n) => total += n,
                Received::Finished => {
                    finished = true;
                    break;
                }
                Received::Invalid => {
                    return Err(problem(line, "the stack refused RECEIVE in this state"));
                }
            }
        }
        if buffer[..total].iter().any(|byte| *byte != 0) {
            return Err(problem(
                line,
                "read octets differ from the injected payload",
            ));
        }
        match expected {
            ReadResult::Octets(count) if count == total && (count > 0 || finished) => Ok(()),
            ReadResult::WouldBlock if total == 0 && !finished && open.nonblocking => Ok(()),
            ReadResult::Octets(_) if total == 0 && !finished && !open.nonblocking => Err(problem(
                line,
                "blocking read found no data and no FIN: it would block",
            )),
            _ => Err(problem(
                line,
                format!(
                    "read returned {total} octets{}, script expects {expected:?}",
                    if finished { " then end of stream" } else { "" }
                ),
            )),
        }
    }

    fn socket_error(&self, line: usize) -> Result<(), Diagnostic> {
        // The stack interface has no error query; a pending error shows as a
        // connection the stack closed.
        let socket = self.socket(3, line)?;
        let state = self.subject.tcp_state(socket);
        if state == crate::stack::TcpState::Closed {
            return Err(problem(
                line,
                "SO_ERROR asserted 0, but the stack closed the connection",
            ));
        }
        Ok(())
    }

    fn connect(&mut self, event: &Event) -> Result<(), Diagnostic> {
        let open = self.descriptor(3, event.line)?;
        if self.listening {
            return Err(problem(event.line, "connect on a listening socket"));
        }
        if matches!(event.action, Action::Connect) && !open.nonblocking {
            return Err(problem(
                event.line,
                "EINPROGRESS requires an explicitly nonblocking socket",
            ));
        }
        if let Action::BlockingConnect(deadline) = event.action {
            if open.nonblocking {
                return Err(problem(
                    event.line,
                    "blocking connect on nonblocking socket",
                ));
            }
            self.connect_deadline = Some(deadline);
        }
        self.subject
            .tcp_connect(
                open.socket,
                SocketAddr::new(IpAddr::V4(Ipv4Addr::from(PEER_IP)), PEER_PORT),
                LOCAL_PORT,
            )
            .map_err(|e| match self.binding {
                Binding::Pending(bind_line) => problem(
                    event.line,
                    format!("bind on line {bind_line} asserted 0, but OPEN was refused: {e}"),
                ),
                _ => problem(event.line, format!("connect refused: {e}")),
            })?;
        self.take_binding();
        if self.subject.tcp_state(open.socket) != crate::stack::TcpState::SynSent {
            return Err(problem(event.line, "connect did not enter SYN-SENT"));
        }
        Ok(())
    }

    fn descriptor(&self, fd: i32, line: usize) -> Result<Descriptor, Diagnostic> {
        if let Some(open) = self.fds[slot(fd)] {
            return Ok(open);
        }
        match (&self.listener_refused, fd) {
            (Some(reason), 3) => Err(unsupported(
                line,
                format!("the stack refused a second listener on the port after accept: {reason}"),
            )),
            _ => Err(problem(line, format!("socket fd {fd} is not open"))),
        }
    }

    fn socket(&self, fd: i32, line: usize) -> Result<usize, Diagnostic> {
        Ok(self.descriptor(fd, line)?.socket)
    }
}

/// An emitted segment in the script's relative numbers, without its payload.
fn describe(actual: &Tcp, isn: u32, remote: u32) -> String {
    format!(
        "flags {:#04x} ports {}>{} seq {} ack {} win {} length {} options {:?}",
        actual.flags,
        actual.sport,
        actual.dport,
        actual.seq.wrapping_sub(isn),
        actual.ack.wrapping_sub(remote),
        actual.window,
        actual.payload.len(),
        actual.options
    )
}

const fn slot(fd: i32) -> usize {
    if fd == 4 { 1 } else { 0 }
}

/// Run every parsed assertion on an existing stack, with exact simulated times.
///
/// # Errors
/// A mismatched packet, syscall outcome, unexpected output, or lack of progress.
pub fn run(script: &Script, subject: &mut dyn Stack) -> Result<(), Diagnostic> {
    let mut runner = Runner {
        subject,
        fds: [None; 2],
        created: false,
        accepted: false,
        binding: Binding::Unbound,
        listening: false,
        listener_refused: None,
        local_isn: None,
        remote_isn: None,
        timestamp_origin: None,
        output: VecDeque::new(),
        now_us: 0,
        connect_deadline: None,
        options: script.options,
        layout: script.layout,
    };
    for event in &script.events {
        runner.event(event)?;
    }
    if runner.connect_deadline.is_some() {
        return Err(problem(
            script.events.last().map_or(1, |e| e.line),
            "script ended before blocking connect completed",
        ));
    }
    if let Binding::Pending(line) = runner.binding {
        return Err(unsupported(
            line,
            "bind result was never exercised by a stack LISTEN or OPEN",
        ));
    }
    if !runner.output.is_empty() {
        return Err(problem(
            script.events.last().map_or(1, |e| e.line),
            "unexpected unconsumed TCP output",
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn captured(segment: &Segment) -> (Vec<u8>, Tcp) {
        let IpAddr::V4(local) = SUBJECT_V4 else {
            panic!("packetdrill uses IPv4")
        };
        let frame = wire::build_tcp4((SUBJECT_MAC, PEER_MAC), local.octets(), PEER_IP, segment);
        let wire::Packet::Ip(ip) = wire::parse(&frame).expect("TCP frame").packet else {
            panic!("expected IP")
        };
        let Transport::Tcp(tcp) = ip.transport else {
            panic!("expected TCP")
        };
        (frame, tcp)
    }

    #[test]
    fn offload_requires_compatible_headers_for_every_segment() {
        let mut segment = Segment {
            sport: LOCAL_PORT,
            dport: PEER_PORT,
            seq: u32::MAX,
            ack: 20,
            flags: flag::ACK | flag::PSH,
            window: 32,
            options: vec![1, 1, 0, 0],
            payload: vec![0, 0],
            bad_checksum: false,
        };
        let (first_frame, first) = captured(&segment);
        segment.seq = 1;
        let (frame, next) = captured(&segment);
        assert!(offload_continuation(&first, &first_frame, &next, &frame));

        let mut wrong = next.clone();
        wrong.window += 1;
        assert!(!offload_continuation(&first, &first_frame, &wrong, &frame));
        wrong = next.clone();
        wrong.dport += 1;
        assert!(!offload_continuation(&first, &first_frame, &wrong, &frame));
        wrong = next;
        wrong.flags = flag::ACK;
        assert!(!offload_continuation(&first, &first_frame, &wrong, &frame));

        segment.options = vec![1, 0, 0, 0];
        let (frame, next) = captured(&segment);
        assert!(!offload_continuation(&first, &first_frame, &next, &frame));
    }
}

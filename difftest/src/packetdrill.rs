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

/// A source-located unsupported statement or failed assertion.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Diagnostic {
    /// One-based original source line.
    pub line: usize,
    /// Exact unsupported operation or failed assertion.
    pub message: String,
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

#[derive(Debug, Clone)]
enum Action {
    Socket { nonblocking: bool },
    ReuseAddress,
    GetFlags { nonblocking: bool },
    Nonblocking,
    Connect,
    BlockingConnect(i64),
    Write,
    Close,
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
            if integer::<u32>(echo, line)? != 0 {
                return Err(problem(line, "timestamp echo mapping is unsupported"));
            }
            bytes.extend([8, 10]);
            bytes.extend(integer::<u32>(value, line)?.to_be_bytes());
            bytes.extend(0_u32.to_be_bytes());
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
        "socket(..., SOCK_STREAM, IPPROTO_TCP) = 3" => Ok(Action::Socket { nonblocking: false }),
        "socket(..., SOCK_STREAM|SOCK_NONBLOCK, IPPROTO_TCP) = 3" => {
            Ok(Action::Socket { nonblocking: true })
        }
        "setsockopt(3, SOL_SOCKET, SO_REUSEADDR, [1], 4) = 0" => Ok(Action::ReuseAddress),
        "fcntl(3, F_GETFL) = 0x2 (flags O_RDWR)" => Ok(Action::GetFlags { nonblocking: false }),
        "fcntl(3, F_GETFL) = 0x802 (flags O_RDWR|O_NONBLOCK)" => {
            Ok(Action::GetFlags { nonblocking: true })
        }
        "fcntl(3, F_SETFL, O_RDWR|O_NONBLOCK) = 0" => Ok(Action::Nonblocking),
        "connect(3, ..., ...) = -1 EINPROGRESS (Operation now in progress)" => Ok(Action::Connect),
        "write(3, ..., 1000) = 1000" => Ok(Action::Write),
        "close(3) = 0" => Ok(Action::Close),
        _ => Err(problem(
            line,
            format!("unsupported syscall or statement: {text}"),
        )),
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
                action: Action::Nonblocking,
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
                action: Action::Close,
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
        || !matches!(events[5].action, Action::Write)
        || !matches!(events[8].action, Action::Close)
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

const fn read_timestamp(options: &[u8], offset: usize) -> u32 {
    u32::from_be_bytes([
        options[offset],
        options[offset + 1],
        options[offset + 2],
        options[offset + 3],
    ])
}

struct Runner<'a> {
    subject: &'a mut dyn Stack,
    socket: Option<usize>,
    created: bool,
    nonblocking: bool,
    local_isn: Option<u32>,
    timestamp_origin: Option<(u32, u32)>,
    output: VecDeque<(i64, Vec<u8>, Tcp)>,
    now_us: i64,
    connect_deadline: Option<i64>,
    options: TcpOptions,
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
            let socket = self.socket(line)?;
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
                .wrapping_add(relative),
            None => 0,
        };
        let options = packet
            .options
            .clone()
            .ok_or_else(|| problem(line, "incoming wildcard options have no concrete encoding"))?;
        let segment = Segment {
            sport: PEER_PORT,
            dport: LOCAL_PORT,
            seq: PEER_ISN.wrapping_add(packet.seq),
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

    fn outgoing(&mut self, expected: &Packet, line: usize) -> Result<(), Diagnostic> {
        let (sent_us, frame, actual) = self
            .output
            .pop_front()
            .ok_or_else(|| problem(line, "expected TCP packet was not emitted"))?;
        if sent_us != self.now_us {
            return Err(problem(
                line,
                format!(
                    "TCP packet emitted at {sent_us}us, expected {}us",
                    self.now_us
                ),
            ));
        }
        if self.local_isn.is_none() && expected.flags & flag::SYN != 0 {
            self.local_isn = Some(actual.seq.wrapping_sub(expected.seq));
        }
        let isn = self
            .local_isn
            .ok_or_else(|| problem(line, "outgoing packet has no established sequence origin"))?;
        if actual.sport != LOCAL_PORT
            || actual.dport != PEER_PORT
            || actual.flags != expected.flags
            || actual.seq != isn.wrapping_add(expected.seq)
            || actual.payload.len() != expected.length
            || actual.payload.iter().any(|byte| *byte != 0)
        {
            return Err(problem(
                line,
                format!("TCP flags/sequence/ports/length mismatch: {actual:?}"),
            ));
        }
        if expected
            .ack
            .is_some_and(|n| actual.ack != PEER_ISN.wrapping_add(n))
            || expected.window.is_some_and(|n| actual.window != n)
        {
            return Err(problem(
                line,
                format!("TCP ACK/window mismatch: {actual:?}"),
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
        let start = 14 + usize::from(frame[14] & 15) * 4;
        let end = start + usize::from(frame[start + 12] >> 4) * 4;
        let mut actual = frame[start + 20..end].to_vec();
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
        if actual != options {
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
        match &event.action {
            Action::Socket { nonblocking } => {
                if self.created {
                    return Err(problem(event.line, "multiple sockets are unsupported"));
                }
                self.created = true;
                self.nonblocking = *nonblocking;
                self.socket = Some(self.subject.tcp_socket(&self.options));
            }
            Action::ReuseAddress => {
                // The one client socket has an exclusive local endpoint.
                self.socket(event.line)?;
            }
            Action::GetFlags { nonblocking } => {
                self.socket(event.line)?;
                if self.nonblocking != *nonblocking {
                    return Err(problem(event.line, "F_GETFL flags differ from the socket"));
                }
            }
            Action::Nonblocking => {
                self.socket(event.line)?;
                self.nonblocking = true;
            }
            Action::Connect | Action::BlockingConnect(_) => self.connect(event)?,
            Action::Write => {
                let socket = self.socket(event.line)?;
                if self.subject.tcp_send(socket, &[0; 1000]) != 1000 {
                    return Err(problem(
                        event.line,
                        "write did not accept the asserted 1000 octets",
                    ));
                }
            }
            Action::Close => {
                let socket = self.socket(event.line)?;
                self.subject.tcp_close(socket);
                self.socket = None;
            }
            Action::Incoming(packet) => self.incoming(packet, event.line)?,
            Action::Outgoing(packet) => return self.outgoing(packet, event.line),
        }
        self.poll(self.now_us, event.line)?;
        self.poll(self.now_us, event.line)
    }

    fn connect(&mut self, event: &Event) -> Result<(), Diagnostic> {
        if matches!(event.action, Action::Connect) && !self.nonblocking {
            return Err(problem(
                event.line,
                "EINPROGRESS requires an explicitly nonblocking socket",
            ));
        }
        if let Action::BlockingConnect(deadline) = event.action {
            if self.nonblocking {
                return Err(problem(
                    event.line,
                    "blocking connect on nonblocking socket",
                ));
            }
            self.connect_deadline = Some(deadline);
        }
        let socket = self.socket(event.line)?;
        self.subject
            .tcp_connect(
                socket,
                SocketAddr::new(IpAddr::V4(Ipv4Addr::from(PEER_IP)), PEER_PORT),
                LOCAL_PORT,
            )
            .map_err(|e| problem(event.line, format!("connect refused: {e}")))?;
        if self.subject.tcp_state(socket) != crate::stack::TcpState::SynSent {
            return Err(problem(event.line, "connect did not enter SYN-SENT"));
        }
        Ok(())
    }

    fn socket(&self, line: usize) -> Result<usize, Diagnostic> {
        self.socket
            .ok_or_else(|| problem(line, "socket fd is not open"))
    }
}

/// Run every parsed assertion on an existing stack, with exact simulated times.
///
/// # Errors
/// A mismatched packet, syscall outcome, unexpected output, or lack of progress.
pub fn run(script: &Script, subject: &mut dyn Stack) -> Result<(), Diagnostic> {
    let mut runner = Runner {
        subject,
        socket: None,
        created: false,
        nonblocking: false,
        local_isn: None,
        timestamp_origin: None,
        output: VecDeque::new(),
        now_us: 0,
        connect_deadline: None,
        options: script.options,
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
    if !runner.output.is_empty() {
        return Err(problem(
            script.events.last().map_or(1, |e| e.line),
            "unexpected unconsumed TCP output",
        ));
    }
    Ok(())
}

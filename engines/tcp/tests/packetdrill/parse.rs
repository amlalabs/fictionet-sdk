//! A reader for the packetdrill script language (the subset the TCP
//! scripts use). It turns a script into statements: timed packets, timed
//! socket calls and shell commands. It reads text only; what a statement
//! means for the engine is decided in `run.rs`.

use std::string::{String, ToString};
use std::vec::Vec;

/// When a statement happens, in microseconds.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum When {
    /// At this script time.
    At(i64),
    /// This long after the previous statement.
    After(i64),
    /// Any time (`*`).
    Any,
}

/// A statement's time: its start, and the end of a `~` range if it has one.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Time {
    pub start: When,
    pub end: Option<When>,
}

/// Which way a packet travels, seen from the engine under test.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Dir {
    /// `<`: the script's peer sends it to the engine.
    In,
    /// `>`: the script expects the engine to send it.
    Out,
}

/// The ECN field of the IP header, when the script names it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ecn {
    NotEct,
    Ect0,
    Ect1,
    /// `[ect01]`: either ECT codepoint.
    Either,
    Ce,
}

/// One TCP option as a script writes it.
#[derive(Clone, Debug, PartialEq)]
pub enum Opt {
    Nop,
    Eol,
    Mss(u16),
    Wscale(u8),
    SackOk,
    Ts {
        val: u32,
        ecr: u32,
    },
    Sack(Vec<(u32, u32)>),
    /// An option this reader does not model (TFO, MD5, AccECN, raw bytes).
    Other(String),
}

/// A TCP packet line.
#[derive(Clone, Debug)]
pub struct Packet {
    pub dir: Dir,
    pub ecn: Option<Ecn>,
    /// The flag letters, as written (`S`, `.`, `P`, `F`, `R`, `E`, `W`,
    /// `U`, `A`, `-`).
    pub flags: String,
    /// Relative sequence numbers: `start:end(len)`.
    pub start: u32,
    pub end: u32,
    pub len: u32,
    pub ack: Option<u32>,
    pub win: Option<u32>,
    pub urg: Option<u32>,
    /// `None`: no option list. `Some(None)`: `<...>`, any options.
    pub opts: Option<Option<Vec<Opt>>>,
}

/// A socket call: `name(args) = result`.
#[derive(Clone, Debug)]
pub struct Call {
    pub name: String,
    pub args: Vec<String>,
    /// The expected return value.
    pub ret: i64,
    /// The errno name when `ret` is -1.
    pub errno: Option<String>,
}

#[derive(Clone, Debug)]
pub enum Kind {
    Packet(Packet),
    /// An ICMP packet (`< icmp ...`): kept as text.
    Icmp(String),
    Call(Call),
    Shell(String),
    /// An embedded Python block (`%{ ... }%`), which reads Linux's
    /// TCP_INFO.
    Python(String),
    /// A packet form or option this reader does not model.
    Unknown(String),
}

#[derive(Clone, Debug)]
pub struct Stmt {
    /// The line in the script where the statement starts.
    pub line: usize,
    pub time: Option<Time>,
    pub kind: Kind,
}

/// Removes `//` and `/* */` comments, keeping line breaks.
fn strip_comments(text: &str) -> String {
    let b = text.as_bytes();
    let mut out = String::with_capacity(text.len());
    let mut i = 0;
    let mut in_str = false;
    while i < b.len() {
        let c = b[i];
        if in_str {
            out.push(c as char);
            if c == b'"' {
                in_str = false;
            }
            i += 1;
        } else if c == b'"' {
            in_str = true;
            out.push('"');
            i += 1;
        } else if c == b'/' && i + 1 < b.len() && b[i + 1] == b'/' {
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
        } else if c == b'/' && i + 1 < b.len() && b[i + 1] == b'*' {
            i += 2;
            while i + 1 < b.len() && !(b[i] == b'*' && b[i + 1] == b'/') {
                if b[i] == b'\n' {
                    out.push('\n');
                }
                i += 1;
            }
            i += 2;
        } else {
            out.push(c as char);
            i += 1;
        }
    }
    out
}

/// Seconds as written (`.04`, `+1.5`, `0`) to microseconds.
fn micros(s: &str) -> Option<i64> {
    let s = s.trim();
    if s.is_empty() {
        return None;
    }
    let (whole, frac) = match s.find('.') {
        Some(i) => (&s[..i], &s[i + 1..]),
        None => (s, ""),
    };
    let w: i64 = if whole.is_empty() {
        0
    } else {
        whole.parse().ok()?
    };
    let mut f: i64 = 0;
    let mut digits = 0;
    for ch in frac.chars() {
        if digits == 6 {
            break;
        }
        f = f * 10 + i64::from(ch.to_digit(10)? as u8);
        digits += 1;
    }
    while digits < 6 {
        f *= 10;
        digits += 1;
    }
    Some(w * 1_000_000 + f)
}

fn when(s: &str) -> Option<When> {
    if s == "*" {
        Some(When::Any)
    } else if let Some(r) = s.strip_prefix('+') {
        micros(r).map(When::After)
    } else if s.starts_with('-') {
        None
    } else {
        micros(s).map(When::At)
    }
}

/// Reads a leading time token, returning the time and the rest.
fn split_time(line: &str) -> Option<(Time, &str)> {
    let t = line.trim_start();
    let end = t.find(|c: char| c.is_whitespace()).unwrap_or(t.len());
    let token = &t[..end];
    if token.is_empty() {
        return None;
    }
    let first = token.as_bytes()[0];
    if !(first == b'+' || first == b'*' || first == b'.' || first.is_ascii_digit()) {
        return None;
    }
    // `a~b` is a window for a packet; `a...b` the span of a blocking call.
    let (a, b) = match (token.find('~'), token.find("...")) {
        (Some(i), _) => (&token[..i], Some(&token[i + 1..])),
        (None, Some(i)) => (&token[..i], Some(&token[i + 3..])),
        (None, None) => (token, None),
    };
    let start = when(a)?;
    let mut end_when = match b {
        Some(b) => Some(when(b)?),
        None => None,
    };
    let mut rest = &t[end..];
    // `a ... b`, spaced: the span of a blocking call.
    if let Some(r) = rest.trim_start().strip_prefix("...") {
        let r = r.trim_start();
        let e = r.find(char::is_whitespace).unwrap_or(r.len());
        end_when = Some(when(&r[..e])?);
        rest = &r[e..];
    }
    Some((
        Time {
            start,
            end: end_when,
        },
        rest,
    ))
}

/// Splits on top-level commas, respecting brackets, braces, parentheses
/// and strings.
pub fn split_args(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut depth = 0i32;
    let mut cur = String::new();
    let mut in_str = false;
    for ch in s.chars() {
        if in_str {
            cur.push(ch);
            if ch == '"' {
                in_str = false;
            }
            continue;
        }
        match ch {
            '"' => {
                in_str = true;
                cur.push(ch);
            }
            '(' | '[' | '{' => {
                depth += 1;
                cur.push(ch);
            }
            ')' | ']' | '}' => {
                depth -= 1;
                cur.push(ch);
            }
            ',' if depth == 0 => {
                out.push(cur.trim().to_string());
                cur.clear();
            }
            _ => cur.push(ch),
        }
    }
    if !cur.trim().is_empty() || !out.is_empty() {
        out.push(cur.trim().to_string());
    }
    out
}

fn number(s: &str) -> Option<i64> {
    let s = s.trim();
    if let Some(h) = s.strip_prefix("0x") {
        i64::from_str_radix(h, 16).ok()
    } else if let Some(n) = s.strip_prefix('-') {
        n.parse::<i64>().ok().map(|v| -v)
    } else {
        s.parse().ok()
    }
}

fn u32_of(s: &str) -> Option<u32> {
    let v = number(s)?;
    if (0..=i64::from(u32::MAX)).contains(&v) {
        Some(v as u32)
    } else {
        None
    }
}

fn parse_opts(body: &str) -> Option<Vec<Opt>> {
    let mut out = Vec::new();
    for item in body.split(',') {
        let item = item.trim();
        if item.is_empty() {
            continue;
        }
        let words: Vec<&str> = item.split_whitespace().collect();
        let opt = match words.as_slice() {
            ["nop"] => Opt::Nop,
            ["eol"] => Opt::Eol,
            ["mss", v] => Opt::Mss(u32_of(v)? as u16),
            ["wscale", v] => Opt::Wscale(u32_of(v)? as u8),
            ["sackOK"] => Opt::SackOk,
            ["TS", "val", v, "ecr", e] => Opt::Ts {
                val: u32_of(v)?,
                ecr: u32_of(e)?,
            },
            ["sack", blocks @ ..] => {
                let mut list = Vec::new();
                for b in blocks {
                    let (l, r) = b.split_once(':')?;
                    list.push((u32_of(l)?, u32_of(r)?));
                }
                Opt::Sack(list)
            }
            _ => Opt::Other(item.to_string()),
        };
        out.push(opt);
    }
    Some(out)
}

fn parse_packet(dir: Dir, rest: &str) -> Option<Packet> {
    let mut s = rest.trim();
    let mut ecn = None;
    if let Some(r) = s.strip_prefix('[') {
        let close = r.find(']')?;
        ecn = Some(match &r[..close] {
            "noecn" => Ecn::NotEct,
            "ect0" => Ecn::Ect0,
            "ect1" => Ecn::Ect1,
            "ect01" => Ecn::Either,
            "ce" => Ecn::Ce,
            _ => return None,
        });
        s = r[close + 1..].trim_start();
    }
    let fl_end = s.find(char::is_whitespace)?;
    let flags = s[..fl_end].to_string();
    if !flags.chars().all(|c| "SPFR.EWUA-".contains(c)) {
        return None;
    }
    s = s[fl_end..].trim_start();
    // start:end(len)
    let colon = s.find(':')?;
    let open = s.find('(')?;
    let close = s.find(')')?;
    let start = u32_of(&s[..colon])?;
    let end = u32_of(&s[colon + 1..open])?;
    let len = u32_of(&s[open + 1..close])?;
    s = s[close + 1..].trim_start();
    let mut p = Packet {
        dir,
        ecn,
        flags,
        start,
        end,
        len,
        ack: None,
        win: None,
        urg: None,
        opts: None,
    };
    loop {
        s = s.trim_start();
        if s.is_empty() {
            break;
        }
        if let Some(r) = s.strip_prefix('<') {
            let close = r.rfind('>')?;
            let body = r[..close].trim();
            p.opts = Some(if body == "..." {
                None
            } else {
                Some(parse_opts(body)?)
            });
            s = &r[close + 1..];
            continue;
        }
        let (word, after) = match s.find(char::is_whitespace) {
            Some(i) => (&s[..i], s[i..].trim_start()),
            None => (s, ""),
        };
        let (value, after) = match after.find(char::is_whitespace) {
            Some(i) => (&after[..i], &after[i..]),
            None => (after, ""),
        };
        match word {
            "ack" => p.ack = Some(u32_of(value)?),
            "win" => p.win = Some(u32_of(value)?),
            "urg" => p.urg = Some(u32_of(value)?),
            _ => return None,
        }
        s = after;
    }
    Some(p)
}

fn parse_call(s: &str) -> Option<Call> {
    let open = s.find('(')?;
    let name = s[..open].trim().to_string();
    if name.is_empty() || !name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
        return None;
    }
    // Find the matching close parenthesis.
    let b = s.as_bytes();
    let mut depth = 0;
    let mut close = None;
    let mut in_str = false;
    for (i, &c) in b.iter().enumerate().skip(open) {
        if in_str {
            if c == b'"' {
                in_str = false;
            }
            continue;
        }
        match c {
            b'"' => in_str = true,
            b'(' => depth += 1,
            b')' => {
                depth -= 1;
                if depth == 0 {
                    close = Some(i);
                    break;
                }
            }
            _ => {}
        }
    }
    let close = close?;
    let args = split_args(&s[open + 1..close]);
    let rest = s[close + 1..].trim();
    let rest = rest.strip_prefix('=')?.trim();
    let mut words = rest.split_whitespace();
    let ret = number(words.next()?)?;
    let errno = if ret == -1 {
        words.next().map(|w| w.to_string())
    } else {
        None
    };
    Some(Call {
        name,
        args,
        ret,
        errno,
    })
}

fn classify(rest: &str) -> Kind {
    let r = rest.trim();
    if let Some(cmd) = r.strip_prefix('`') {
        return Kind::Shell(cmd.trim_end().trim_end_matches('`').to_string());
    }
    if r.starts_with("%{") {
        return Kind::Python(r.to_string());
    }
    if let Some(p) = r.strip_prefix('<') {
        if p.trim_start().starts_with("icmp") {
            return Kind::Icmp(r.to_string());
        }
        return match parse_packet(Dir::In, p) {
            Some(p) => Kind::Packet(p),
            None => Kind::Unknown(r.to_string()),
        };
    }
    if let Some(p) = r.strip_prefix('>') {
        if p.trim_start().starts_with("icmp") {
            return Kind::Icmp(r.to_string());
        }
        return match parse_packet(Dir::Out, p) {
            Some(p) => Kind::Packet(p),
            None => Kind::Unknown(r.to_string()),
        };
    }
    match parse_call(r) {
        Some(c) => Kind::Call(c),
        None => Kind::Unknown(r.to_string()),
    }
}

/// Reads a whole script.
pub fn parse(text: &str) -> Vec<Stmt> {
    let clean = strip_comments(text);
    // Join each statement's continuation lines: a statement starts at a
    // line with a time, a backtick command, `%{`, or a `--` option.
    let mut pieces: Vec<(usize, String)> = Vec::new();
    let mut in_python = false;
    for (n, line) in clean.lines().enumerate() {
        let t = line.trim();
        if t.is_empty() {
            continue;
        }
        if in_python {
            if let Some(last) = pieces.last_mut() {
                last.1.push('\n');
                last.1.push_str(t);
            }
            if t.contains("}%") {
                in_python = false;
            }
            continue;
        }
        let starts = split_time(t).is_some()
            || t.starts_with('`')
            || t.starts_with("--")
            || t.starts_with("%{");
        if starts || pieces.is_empty() {
            pieces.push((n + 1, t.to_string()));
        } else if let Some(last) = pieces.last_mut() {
            // A backtick block keeps one command per line.
            let shell = last.1.starts_with('`')
                || split_time(&last.1).is_some_and(|(_, r)| r.trim_start().starts_with('`'));
            last.1.push(if shell { '\n' } else { ' ' });
            last.1.push_str(t);
        }
        if pieces
            .last()
            .is_some_and(|p| p.1.contains("%{") && !p.1.contains("}%"))
        {
            in_python = true;
        }
    }
    let mut out = Vec::new();
    for (line, text) in pieces {
        if text.starts_with("--") {
            continue;
        }
        match split_time(&text) {
            Some((time, rest)) => out.push(Stmt {
                line,
                time: Some(time),
                kind: classify(rest),
            }),
            None => out.push(Stmt {
                line,
                time: None,
                kind: classify(&text),
            }),
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_packets_calls_and_times() {
        let s = parse(
            "// c\n 0 socket(..., SOCK_STREAM, IPPROTO_TCP) = 3\n\
             +.04 < S 0:0(0) win 65535 <mss 1000,sackOK,TS val 7 ecr 0,nop,wscale 8>\n\
             +0 > S. 0:0(0) ack 1 <...>\n\
             +0~+0.2 > [ect0] P. 1:1001(1000) ack 1\n\
             +0 read(4, ..., 1000) = -1 EAGAIN (Resource temporarily unavailable)\n",
        );
        assert_eq!(s.len(), 5);
        assert!(matches!(&s[0].kind, Kind::Call(c) if c.name == "socket" && c.ret == 3));
        let Kind::Packet(p) = &s[1].kind else {
            panic!()
        };
        assert_eq!(s[1].time.unwrap().start, When::After(40_000));
        assert_eq!(p.dir, Dir::In);
        assert_eq!(p.win, Some(65535));
        let opts = p.opts.clone().unwrap().unwrap();
        assert!(opts.contains(&Opt::Ts { val: 7, ecr: 0 }));
        assert!(opts.contains(&Opt::Wscale(8)));
        let Kind::Packet(q) = &s[2].kind else {
            panic!()
        };
        assert_eq!(q.ack, Some(1));
        assert!(q.opts.as_ref().unwrap().is_none());
        let Kind::Packet(r) = &s[3].kind else {
            panic!()
        };
        assert_eq!(r.ecn, Some(Ecn::Ect0));
        assert_eq!((r.start, r.end, r.len), (1, 1001, 1000));
        assert!(s[3].time.unwrap().end.is_some());
        assert!(
            matches!(&s[4].kind, Kind::Call(c) if c.ret == -1 && c.errno.as_deref() == Some("EAGAIN"))
        );
    }
}

use crate::{
    Error, Limits, SequenceSet, Value as V, command, nonzero, number,
    send::{a, atoms},
    tag,
    wire::{self, text},
    words,
};
use alloc::{
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};

/// Status indicator.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    /// Successful command or informational status.
    Ok,
    /// Valid command that could not be performed.
    No,
    /// Protocol error.
    Bad,
    /// Authenticated greeting.
    PreAuth,
    /// Closing connection.
    Bye,
}

impl Status {
    fn parse(s: &str) -> Option<Self> {
        match s.to_ascii_uppercase().as_str() {
            "OK" => Some(Self::Ok),
            "NO" => Some(Self::No),
            "BAD" => Some(Self::Bad),
            "PREAUTH" => Some(Self::PreAuth),
            "BYE" => Some(Self::Bye),
            _ => None,
        }
    }
    const fn name(self) -> &'static str {
        match self {
            Self::Ok => "OK",
            Self::No => "NO",
            Self::Bad => "BAD",
            Self::PreAuth => "PREAUTH",
            Self::Bye => "BYE",
        }
    }
}

/// Status text, keeping unrecognized codes for the application.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Text {
    /// Response class.
    pub status: Status,
    /// Contents of the optional brackets, without delimiters.
    pub code: Option<crate::Code>,
    /// Human-readable text.
    pub message: String,
}

/// A complete server response.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Response {
    /// Tagged command completion.
    Done(String, Text),
    /// Untagged status, including greetings.
    Status(Text),
    /// Untagged mailbox, message or extension data.
    Data(Data),
    /// Continuation text or encoded challenge.
    Continue(String),
}

/// Untagged data. Values retain lists and binary octets without conversions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Data {
    /// Advertised capabilities.
    Capability(Vec<String>),
    /// Enabled extensions.
    Enabled(Vec<String>),
    /// ID list or NIL.
    Id(V),
    /// Personal, other and shared namespaces.
    Namespace([V; 3]),
    /// LIST or LSUB, attributes, delimiter, name and optional extended data.
    List(bool, Vec<String>, Option<char>, String, Vec<V>),
    /// Mailbox name and status counters.
    Status(String, Vec<(String, u64)>),
    /// Available flags.
    Flags(Vec<String>),
    /// Current message count.
    Exists(u32),
    /// Rev1 recent count.
    Recent(u32),
    /// Removed sequence number.
    Expunge(u32),
    /// Historical marker and removed UIDs.
    Vanished(bool, SequenceSet),
    /// Message sequence number and attribute/value pairs.
    Fetch(u32, Vec<(String, V)>),
    /// Search results with optional modification sequence.
    Search(Vec<u32>, Option<u64>),
    /// Extended search with correlator and result items.
    ESearch(ESearch),
    /// Unrecognized response, including its name.
    Other(Vec<V>),
}

/// Results of an extended search. Missing fields differ from a zero count.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ESearch {
    /// Correlator matching the request tag.
    pub tag: Option<String>,
    /// The result contains UIDs.
    pub uid: bool,
    /// Smallest match.
    pub min: Option<u32>,
    /// Largest match.
    pub max: Option<u32>,
    /// All matches, without expanding ranges.
    pub all: Option<SequenceSet>,
    /// Number of matches.
    pub count: Option<u32>,
    /// Highest applicable modification sequence.
    pub mod_seq: Option<u64>,
    /// Other name and value pairs supplied by an extension.
    pub extra: Vec<(String, V)>,
}

impl ESearch {
    fn parse(mut args: &[V]) -> Result<Self, Error> {
        let mut result = Self::default();
        if let [V::List(c), rest @ ..] = args {
            let [k, t] = c.as_slice() else {
                return Err(Error::Syntax);
            };
            if !k.is("TAG") || !tag(t.string()?) {
                return Err(Error::Syntax);
            }
            result.tag = Some(String::from(t.string()?));
            args = rest;
        }
        if let [k, rest @ ..] = args
            && k.is("UID")
        {
            result.uid = true;
            args = rest;
        }
        while let [k, v, rest @ ..] = args {
            let k = k.atom()?.to_ascii_uppercase();
            match k.as_str() {
                "MIN" => result.min = Some(nonzero(v.atom()?)?),
                "MAX" => result.max = Some(nonzero(v.atom()?)?),
                "ALL" => result.all = Some(SequenceSet::concrete(v.atom()?)?),
                "COUNT" => {
                    result.count =
                        Some(u32::try_from(number(v.atom()?)?).map_err(|_| Error::Number)?);
                }
                "MODSEQ" => result.mod_seq = Some(number(v.atom()?)?),
                _ => result.extra.push((k, v.clone())),
            }
            args = rest;
        }
        if !args.is_empty() {
            return Err(Error::Syntax);
        }
        Ok(result)
    }

    fn write(&self, out: &mut Vec<V>) {
        out.push(a("ESEARCH"));
        if let Some(t) = &self.tag {
            out.push(V::List(vec![a("TAG"), V::Quoted(t.clone())]));
        }
        if self.uid {
            out.push(a("UID"));
        }
        if let Some(n) = self.min {
            out.extend([a("MIN"), a(n)]);
        }
        if let Some(n) = self.max {
            out.extend([a("MAX"), a(n)]);
        }
        if let Some(set) = &self.all {
            out.extend([a("ALL"), a(set)]);
        }
        if let Some(n) = self.count {
            out.extend([a("COUNT"), a(n)]);
        }
        if let Some(n) = self.mod_seq {
            out.extend([a("MODSEQ"), a(n)]);
        }
        for (k, v) in &self.extra {
            out.extend([a(k), v.clone()]);
        }
    }
}

fn split(s: &[u8]) -> (&[u8], &[u8]) {
    match s.iter().position(|&c| c == b' ') {
        None => (s, &[]),
        Some(i) => (&s[..i], &s[i + 1..]),
    }
}

impl Response {
    pub(crate) fn parse(bytes: &[u8], limits: Limits) -> Result<Self, Error> {
        let line = bytes.strip_suffix(b"\r\n").ok_or(Error::Syntax)?;
        let (t, rest) = split(line);
        if t == b"+" {
            return Ok(Self::Continue(text(rest)?.to_string()));
        }
        let (key, tail) = split(rest);
        if let Some(status) = Status::parse(text(key)?) {
            let (code, message) = if let Some(s) = text(tail)?.strip_prefix('[') {
                let (code, msg) = s.split_once(']').ok_or(Error::Syntax)?;
                (Some(code.parse()?), msg.strip_prefix(' ').unwrap_or(msg))
            } else {
                (None, text(tail)?)
            };
            let info = Text {
                status,
                code,
                message: String::from(message),
            };
            if t == b"*" {
                return Ok(Self::Status(info));
            }
            if !tag(text(t)?) || matches!(status, Status::Bye | Status::PreAuth) {
                return Err(Error::Syntax);
            }
            return Ok(Self::Done(text(t)?.to_string(), info));
        }
        if t != b"*" {
            return Err(Error::Syntax);
        }
        let v = wire::values(bytes, limits, true)?;
        Ok(Self::Data(Data::parse(&v[1..])?))
    }

    /// Write one reply including CRLF and any counted literals.
    ///
    /// # Errors
    /// Rejects invalid values, tags and line breaks outside literals.
    pub fn encode(&self) -> Result<Vec<u8>, Error> {
        let line = match self {
            Self::Data(d) => {
                let data = d.values();
                Data::parse(&data)?;
                let mut v = vec![a("*")];
                v.extend(data);
                return wire::encode(&v, None)?.pop().ok_or(Error::Syntax);
            }
            Self::Continue(s) => format!("+ {s}"),
            Self::Done(t, info)
                if tag(t) && !matches!(info.status, Status::Bye | Status::PreAuth) =>
            {
                status_line(t, info)?
            }
            Self::Status(info) => status_line("*", info)?,
            Self::Done(..) => return Err(Error::Syntax),
        };
        if line.contains(['\r', '\n', '\0']) {
            return Err(Error::LineEnding);
        }
        let mut bytes = line.into_bytes();
        bytes.extend_from_slice(b"\r\n");
        Ok(bytes)
    }
}

fn status_line(t: &str, info: &Text) -> Result<String, Error> {
    let mut out = format!("{t} {} ", info.status.name());
    if let Some(code) = &info.code {
        let wire = code.to_string();
        if wire.parse::<crate::Code>()?.ne(code) {
            return Err(Error::Syntax);
        }
        out.push('[');
        out.push_str(&wire);
        out.push_str("] ");
    } else if info.message.starts_with('[') {
        return Err(Error::Syntax);
    }
    out.push_str(&info.message);
    Ok(out)
}

fn pairs(v: &V) -> Result<Vec<(String, V)>, Error> {
    let list = v.list()?;
    if list.len() % 2 != 0 {
        return Err(Error::Syntax);
    }
    let mut pairs = Vec::new();
    for pair in list.as_chunks::<2>().0 {
        pairs.push((String::from(pair[0].atom()?), pair[1].clone()));
    }
    Ok(pairs)
}

impl Data {
    fn parse(v: &[V]) -> Result<Self, Error> {
        let [first, args @ ..] = v else {
            return Err(Error::Syntax);
        };
        let key = first.atom()?.to_ascii_uppercase();
        if key.as_bytes().first().is_some_and(u8::is_ascii_digit) {
            let n = number(&key)?;
            if n > u64::from(u32::MAX) {
                return Err(Error::Number);
            }
            return Ok(match args {
                [k] if k.is("EXISTS") => Self::Exists(n as u32),
                [k] if k.is("RECENT") => Self::Recent(n as u32),
                [k] if k.is("EXPUNGE") => Self::Expunge(nonzero(&key)?),
                [k, l] if k.is("FETCH") => Self::Fetch(nonzero(&key)?, fetch_items(l)?),
                _ => Self::Other(v.to_vec()),
            });
        }
        Ok(match (key.as_str(), args) {
            ("CAPABILITY", _) => Self::Capability(words(args)?),
            ("ENABLED", _) => Self::Enabled(words(args)?),
            ("ID", [id]) => {
                command::id(id)?;
                Self::Id(id.clone())
            }
            ("NAMESPACE", [p, o, s]) => Self::Namespace([p.clone(), o.clone(), s.clone()]),
            ("FLAGS", [v]) => Self::Flags(words(v.list()?)?),
            ("LIST" | "LSUB", [flags, d, m, extra @ ..]) => {
                let delim = if d.is("NIL") {
                    None
                } else {
                    let mut chars = d.string()?.chars();
                    let c = chars.next().ok_or(Error::Syntax)?;
                    if chars.next().is_some() {
                        return Err(Error::Syntax);
                    }
                    Some(c)
                };
                Self::List(
                    key == "LSUB",
                    words(flags.list()?)?,
                    delim,
                    m.string()?.to_string(),
                    extra.to_vec(),
                )
            }
            ("STATUS", [m, list]) => {
                let mut fields = Vec::new();
                for (k, n) in pairs(list)? {
                    fields.push((k, number(n.atom()?)?));
                }
                Self::Status(m.string()?.to_string(), fields)
            }
            ("VANISHED", [set]) => Self::Vanished(false, SequenceSet::concrete(set.atom()?)?),
            ("VANISHED", [l, set]) if matches!(l.list()?,[k] if k.is("EARLIER")) => {
                Self::Vanished(true, SequenceSet::concrete(set.atom()?)?)
            }
            ("SEARCH", _) => search(args)?,
            ("ESEARCH", _) => Self::ESearch(ESearch::parse(args)?),
            _ => Self::Other(v.to_vec()),
        })
    }

    fn values(&self) -> Vec<V> {
        let mut out = Vec::new();
        match self {
            Self::Capability(c) | Self::Enabled(c) => {
                out.push(a(if matches!(self, Self::Enabled(_)) {
                    "ENABLED"
                } else {
                    "CAPABILITY"
                }));
                out.extend(atoms(c));
            }
            Self::Id(v) => out.extend([a("ID"), v.clone()]),
            Self::Namespace(v) => {
                out.push(a("NAMESPACE"));
                out.extend_from_slice(v);
            }
            Self::Flags(flags) => out.extend([a("FLAGS"), V::List(atoms(flags))]),
            Self::List(lsub, flags, d, m, extra) => {
                let delim = match d {
                    None => a("NIL"),
                    Some(c) => V::Quoted(c.to_string()),
                };
                out.extend([
                    a(if *lsub { "LSUB" } else { "LIST" }),
                    V::List(atoms(flags)),
                    delim,
                    V::Quoted(m.clone()),
                ]);
                out.extend_from_slice(extra);
            }
            Self::Status(m, fields) => {
                let mut l = Vec::new();
                for (k, n) in fields {
                    l.extend([a(k), a(n)]);
                }
                out.extend([a("STATUS"), V::Quoted(m.clone()), V::List(l)]);
            }
            Self::Exists(n) => out.extend([a(n), a("EXISTS")]),
            Self::Recent(n) => out.extend([a(n), a("RECENT")]),
            Self::Expunge(n) => out.extend([a(n), a("EXPUNGE")]),
            Self::Vanished(earlier, set) => {
                out.push(a("VANISHED"));
                if *earlier {
                    out.push(V::List(vec![a("EARLIER")]));
                }
                out.push(a(set));
            }
            Self::Fetch(n, fields) => {
                let mut l = Vec::new();
                for (k, v) in fields {
                    l.extend([a(k), v.clone()]);
                }
                out.extend([a(n), a("FETCH"), V::List(l)]);
            }
            Self::Search(ids, seq) => {
                out.push(a("SEARCH"));
                for id in ids {
                    out.push(a(id));
                }
                if let Some(n) = seq {
                    out.push(V::List(vec![a("MODSEQ"), a(n)]));
                }
            }
            Self::ESearch(v) => v.write(&mut out),
            Self::Other(v) => out.extend_from_slice(v),
        }
        out
    }
}

fn fetch_items(list: &V) -> Result<Vec<(String, V)>, Error> {
    let items = pairs(list)?;
    if items.is_empty() {
        return Err(Error::Syntax);
    }
    for (name, v) in &items {
        match name.to_ascii_uppercase().as_str() {
            "UID" => {
                nonzero(v.atom()?)?;
            }
            "INTERNALDATE" => {
                let V::Quoted(s) = v else {
                    return Err(Error::Syntax);
                };
                command::date_time(s)?;
            }
            "MODSEQ" => {
                let [n] = v.list()? else {
                    return Err(Error::Syntax);
                };
                if number(n.atom()?)? == 0 {
                    return Err(Error::Number);
                }
            }
            "FLAGS" => {
                words(v.list()?)?;
            }
            s if s == "RFC822.SIZE" || s.starts_with("BINARY.SIZE[") => {
                number(v.atom()?)?;
            }
            _ => (),
        }
    }
    Ok(items)
}

fn search(mut args: &[V]) -> Result<Data, Error> {
    let mut ids = Vec::new();
    let mut seq = None;
    if let [rest @ .., V::List(v)] = args {
        let [k, n] = v.as_slice() else {
            return Err(Error::Syntax);
        };
        if !k.is("MODSEQ") {
            return Err(Error::Syntax);
        }
        seq = Some(number(n.atom()?)?);
        args = rest;
    }
    for id in args {
        ids.push(nonzero(id.atom()?)?);
    }
    Ok(Data::Search(ids, seq))
}

use crate::{Attribute, Error, SequenceSet, Value, atom, nonzero, number, tag, words};
use alloc::{string::String, vec::Vec};
use base64ct::{Base64, Encoding};

/// One client command with its original case-sensitive tag.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Request {
    /// Echoed exactly at completion.
    pub tag: String,
    /// Parsed command.
    pub command: Command,
}

/// IMAP commands. Mailbox strings retain their wire encoding.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Command {
    /// Discover extensions.
    Capability,
    /// Poll for changes.
    Noop,
    /// End the session.
    Logout,
    /// Switch transport protection.
    StartTls,
    /// Username and password.
    Login(String, String),
    /// Mechanism and decoded initial response.
    Authenticate(String, Option<Vec<u8>>),
    /// Identification fields or NIL.
    Id(Value),
    /// Enable negotiated options.
    Enable(Vec<String>),
    /// Wait for updates until DONE.
    Idle,
    /// Discover mailbox prefixes.
    Namespace,
    /// Select or examine a mailbox.
    Select(Select),
    /// Name and requested special uses.
    Create(String, Vec<String>),
    /// Remove a mailbox.
    Delete(String),
    /// Old and new name.
    Rename(String, String),
    /// Subscribe to a name.
    Subscribe(String),
    /// Remove a subscription.
    Unsubscribe(String),
    /// LIST or legacy LSUB.
    List(List),
    /// Name and requested counters.
    Status(String, Vec<String>),
    /// Deliver a message to a mailbox.
    Append(Append),
    /// Checkpoint the selected mailbox.
    Check,
    /// Expunge deleted messages and deselect when writable.
    Close,
    /// Deselect without expunging.
    Unselect,
    /// All deleted messages or only deleted messages in a UID set.
    Expunge(Option<SequenceSet>),
    /// Find matching messages.
    Search(Search),
    /// Read message attributes.
    Fetch(Fetch),
    /// Modify flags.
    Store(Store),
    /// UID mode, set and destination.
    Copy(bool, SequenceSet, String),
    /// UID mode, set and destination.
    Move(bool, SequenceSet, String),
}

/// A mailbox selection.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Select {
    /// Name to open.
    pub mailbox: String,
    /// EXAMINE instead of SELECT.
    pub examine: bool,
    /// CONDSTORE selection parameter.
    pub condstore: bool,
    /// Quick resynchronization parameters.
    pub qresync: Option<Sync>,
}

/// The client's last known state.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sync {
    /// UID validity.
    pub validity: u32,
    /// Last known modification sequence.
    pub mod_seq: u64,
    /// Optional known UIDs.
    pub known: Option<SequenceSet>,
    /// Equal-length ascending sequence and UID sets.
    pub matches: Option<(SequenceSet, SequenceSet)>,
}

/// Mailbox query.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct List {
    /// LSUB.
    pub lsub: bool,
    /// Selection options such as SUBSCRIBED and SPECIAL-USE.
    pub select: Vec<String>,
    /// Reference name.
    pub reference: String,
    /// Patterns, with * and % wildcards.
    pub patterns: Vec<String>,
    /// Return options, including nested STATUS items.
    pub returns: Vec<Value>,
}

/// One appended message.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Append {
    /// Destination.
    pub mailbox: String,
    /// Initial flags.
    pub flags: Vec<String>,
    /// Optional quoted internal date.
    pub date: Option<String>,
    /// UTF8 wrapped literal8.
    pub utf8: bool,
    /// Original message octets.
    pub message: Vec<u8>,
}

/// A FETCH or UID FETCH.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fetch {
    /// Interpret set as UIDs.
    pub uid: bool,
    /// Target messages.
    pub set: SequenceSet,
    /// Attributes in request order.
    pub items: Vec<Attribute>,
    /// Return only changes after this point.
    pub changed_since: Option<u64>,
    /// Include historical removals.
    pub vanished: bool,
}

/// How to change a set of flags.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StoreMode {
    /// Add flags.
    Add,
    /// Remove flags.
    Remove,
    /// Replace flags.
    Replace,
}

/// A STORE or UID STORE.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Store {
    /// Interpret set as UIDs.
    pub uid: bool,
    /// Target messages.
    pub set: SequenceSet,
    /// Skip newer metadata and report MODIFIED.
    pub unchanged_since: Option<u64>,
    /// Requested operation.
    pub mode: StoreMode,
    /// Suppress ordinary flag echoes.
    pub silent: bool,
    /// Flag names.
    pub flags: Vec<String>,
}

/// A SEARCH or UID SEARCH.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Search {
    /// Return UIDs.
    pub uid: bool,
    /// RETURN options. None means absent.
    pub returns: Option<Vec<String>>,
    /// Explicit character set.
    pub charset: Option<String>,
    /// Intersect all top-level keys.
    pub keys: Vec<crate::Key>,
}

fn name(v: &Value) -> Result<String, Error> {
    let s = v.string()?;
    if matches!(v, Value::Atom(_)) && !atom(&s.replace(']', "x")) {
        return Err(Error::Syntax);
    }
    for c in s.chars() {
        if c.is_control() || matches!(c, '\u{2028}' | '\u{2029}') {
            return Err(Error::Encoding);
        }
    }
    Ok(String::from(s))
}

pub fn id(v: &Value) -> Result<(), Error> {
    if v.is("NIL") {
        return Ok(());
    }
    let list = v.list()?;
    if list.len() > 60 || list.len() % 2 != 0 {
        return Err(Error::Syntax);
    }
    let mut seen = Vec::new();
    for pair in list.as_chunks::<2>().0 {
        let key = pair[0].string()?.to_ascii_lowercase();
        if matches!(pair[0], Value::Atom(_)) || key.len() > 30 || seen.contains(&key) {
            return Err(Error::Syntax);
        }
        seen.push(key);
        if !pair[1].is("NIL")
            && (matches!(pair[1], Value::Atom(_)) || pair[1].string()?.len() > 1024)
        {
            return Err(Error::Syntax);
        }
    }
    Ok(())
}

impl Request {
    pub(crate) fn parse(v: &[Value]) -> Result<Self, Error> {
        let [t, verb, args @ ..] = v else {
            return Err(Error::Syntax);
        };
        let t = t.atom()?;
        if !tag(t) {
            return Err(Error::Syntax);
        }
        let command = if verb.is("UID") {
            let [op, tail @ ..] = args else {
                return Err(Error::Syntax);
            };
            sequence(&op.atom()?.to_ascii_uppercase(), true, tail)?
        } else {
            parse(&verb.atom()?.to_ascii_uppercase(), args)?
        };
        Ok(Self {
            tag: String::from(t),
            command,
        })
    }
}

fn parse(verb: &str, args: &[Value]) -> Result<Command, Error> {
    use Command as C;
    Ok(match (verb, args) {
        ("CAPABILITY", []) => C::Capability,
        ("NOOP", []) => C::Noop,
        ("LOGOUT", []) => C::Logout,
        ("STARTTLS", []) => C::StartTls,
        ("LOGIN", [a, b]) => C::Login(name(a)?, name(b)?),
        ("AUTHENTICATE", [m, tail @ ..]) if atom(m.atom()?) => {
            let initial = match tail {
                [] => None,
                [v] if v.is("=") => Some(Vec::new()),
                [v] => Some(Base64::decode_vec(v.atom()?).map_err(|_| Error::Base64)?),
                _ => return Err(Error::Syntax),
            };
            C::Authenticate(m.atom()?.to_ascii_uppercase(), initial)
        }
        ("ID", [v]) => {
            id(v)?;
            C::Id(v.clone())
        }
        ("ENABLE", [_, ..]) => {
            let names = words(args)?;
            for name in &names {
                if !atom(name) {
                    return Err(Error::Syntax);
                }
            }
            C::Enable(names)
        }
        ("IDLE", []) => C::Idle,
        ("NAMESPACE", []) => C::Namespace,
        ("SELECT" | "EXAMINE", [m, tail @ ..]) => C::Select(select(m, verb == "EXAMINE", tail)?),
        ("CREATE", [m]) => C::Create(name(m)?, Vec::new()),
        ("CREATE", [m, params]) => {
            let [k, uses] = params.list()? else {
                return Err(Error::Syntax);
            };
            if !k.is("USE") {
                return Err(Error::Syntax);
            }
            C::Create(name(m)?, words(uses.list()?)?)
        }
        ("DELETE", [m]) => C::Delete(name(m)?),
        ("RENAME", [a, b]) => C::Rename(name(a)?, name(b)?),
        ("SUBSCRIBE", [m]) => C::Subscribe(name(m)?),
        ("UNSUBSCRIBE", [m]) => C::Unsubscribe(name(m)?),
        ("LIST" | "LSUB", _) => C::List(list(verb == "LSUB", args)?),
        ("STATUS", [m, v]) => C::Status(name(m)?, status_items(v)?),
        ("APPEND", [m, tail @ ..]) => C::Append(append(m, tail)?),
        ("CHECK", []) => C::Check,
        ("CLOSE", []) => C::Close,
        ("UNSELECT", []) => C::Unselect,
        _ => sequence(verb, false, args)?,
    })
}

fn sequence(verb: &str, uid: bool, args: &[Value]) -> Result<Command, Error> {
    Ok(match (verb, args) {
        ("EXPUNGE", []) if !uid => Command::Expunge(None),
        ("EXPUNGE", [set]) if uid => Command::Expunge(Some(set.atom()?.parse()?)),
        ("FETCH", [set, v, tail @ ..]) => {
            Command::Fetch(fetch(uid, set.atom()?.parse()?, v, tail)?)
        }
        ("STORE", [set, tail @ ..]) => Command::Store(store(uid, set.atom()?.parse()?, tail)?),
        ("COPY", [set, m]) => Command::Copy(uid, set.atom()?.parse()?, name(m)?),
        ("MOVE", [set, m]) => Command::Move(uid, set.atom()?.parse()?, name(m)?),
        ("SEARCH", _) => Command::Search(search(uid, args)?),
        _ => return Err(Error::Syntax),
    })
}

fn select(mailbox: &Value, examine: bool, tail: &[Value]) -> Result<Select, Error> {
    let mut s = Select {
        mailbox: name(mailbox)?,
        examine,
        condstore: false,
        qresync: None,
    };
    let mut opts = match tail {
        [] => return Ok(s),
        [list] => list.list()?,
        _ => return Err(Error::Syntax),
    };
    if opts.is_empty() {
        return Err(Error::Syntax);
    }
    while !opts.is_empty() {
        match opts {
            [k, t @ ..] if k.is("CONDSTORE") && !s.condstore => {
                s.condstore = true;
                opts = t;
            }
            [k, params, t @ ..] if k.is("QRESYNC") && s.qresync.is_none() => {
                s.qresync = Some(sync(params.list()?)?);
                opts = t;
            }
            _ => return Err(Error::Syntax),
        }
    }
    Ok(s)
}

fn sync(args: &[Value]) -> Result<Sync, Error> {
    let [a, b, tail @ ..] = args else {
        return Err(Error::Syntax);
    };
    let validity = nonzero(a.atom()?)?;
    let mod_seq = number(b.atom()?)?;
    if mod_seq == 0 {
        return Err(Error::Number);
    }
    let (known, tail) = match tail {
        [Value::Atom(s), t @ ..] => {
            let set: SequenceSet = s.parse()?;
            set.ascending_len().ok_or(Error::Syntax)?;
            (Some(set), t)
        }
        _ => (None, tail),
    };
    let matches = match tail {
        [] => None,
        [p] => {
            let [seq, ids] = p.list()? else {
                return Err(Error::Syntax);
            };
            let seq: SequenceSet = seq.atom()?.parse()?;
            let ids: SequenceSet = ids.atom()?.parse()?;
            if seq.ascending_len().ok_or(Error::Syntax)?
                != ids.ascending_len().ok_or(Error::Syntax)?
            {
                return Err(Error::Syntax);
            }
            Some((seq, ids))
        }
        _ => return Err(Error::Syntax),
    };
    Ok(Sync {
        validity,
        mod_seq,
        known,
        matches,
    })
}

fn list(lsub: bool, args: &[Value]) -> Result<List, Error> {
    let (select, args) = match args {
        [Value::List(opts), t @ ..] if !lsub => (words(opts)?, t),
        _ => (Vec::new(), args),
    };
    let mut recursive = false;
    let mut base = false;
    for s in &select {
        match s.to_ascii_uppercase().as_str() {
            "SUBSCRIBED" | "SPECIAL-USE" => base = true,
            "REMOTE" => (),
            "RECURSIVEMATCH" => recursive = true,
            _ => return Err(Error::Syntax),
        }
    }
    if recursive && !base {
        return Err(Error::Syntax);
    }
    let [r, p, tail @ ..] = args else {
        return Err(Error::Syntax);
    };
    let mut patterns = Vec::new();
    match p {
        Value::List(l) if !lsub => {
            for x in l {
                patterns.push(String::from(x.string()?));
            }
        }
        _ => patterns.push(String::from(p.string()?)),
    }
    if patterns.is_empty() {
        return Err(Error::Syntax);
    }
    let returns = match tail {
        [] => Vec::new(),
        [k, v] if k.is("RETURN") && !lsub => return_options(v.list()?)?,
        _ => return Err(Error::Syntax),
    };
    Ok(List {
        lsub,
        select,
        reference: name(r)?,
        patterns,
        returns,
    })
}

fn status_items(v: &Value) -> Result<Vec<String>, Error> {
    let fields = words(v.list()?)?;
    if fields.is_empty() {
        return Err(Error::Syntax);
    }
    for field in &fields {
        if !matches!(
            field.to_ascii_uppercase().as_str(),
            "MESSAGES"
                | "RECENT"
                | "UIDNEXT"
                | "UIDVALIDITY"
                | "UNSEEN"
                | "DELETED"
                | "SIZE"
                | "HIGHESTMODSEQ"
        ) {
            return Err(Error::Syntax);
        }
    }
    Ok(fields)
}

fn return_options(v: &[Value]) -> Result<Vec<Value>, Error> {
    let mut rest = v;
    while let [key, tail @ ..] = rest {
        rest = tail;
        match key.atom()?.to_ascii_uppercase().as_str() {
            "CHILDREN" | "SUBSCRIBED" | "SPECIAL-USE" => (),
            "STATUS" => {
                let [items, more @ ..] = rest else {
                    return Err(Error::Syntax);
                };
                status_items(items)?;
                rest = more;
            }
            _ => return Err(Error::Syntax),
        }
    }
    Ok(v.to_vec())
}

pub fn date_time(s: &str) -> Result<(), Error> {
    if !s.is_ascii() || s.len() != 26 {
        return Err(Error::Syntax);
    }
    let bytes = s.as_bytes();
    crate::search::date(s[..11].trim_start_matches(' '))?;
    if bytes[11] != b' '
        || bytes[14] != b':'
        || bytes[17] != b':'
        || bytes[20] != b' '
        || !matches!(bytes[21], b'+' | b'-')
        || number(&s[12..14])? > 23
        || number(&s[15..17])? > 59
        || number(&s[18..20])? > 60
        || number(&s[22..26]).is_err()
    {
        return Err(Error::Syntax);
    }
    Ok(())
}

fn append(m: &Value, args: &[Value]) -> Result<Append, Error> {
    let (flags, args) = match args {
        [Value::List(f), t @ ..] => (words(f)?, t),
        _ => (Vec::new(), args),
    };
    check_flags(&flags)?;
    let (date, args) = match args {
        [Value::Quoted(d), t @ ..] => {
            date_time(d)?;
            (Some(d.clone()), t)
        }
        _ => (None, args),
    };
    let (utf8, message) = match args {
        [Value::Literal(b)] => (false, b.clone()),
        [k, v] if k.is("UTF8") => {
            let [Value::Binary(b)] = v.list()? else {
                return Err(Error::Syntax);
            };
            (true, b.clone())
        }
        _ => return Err(Error::Syntax),
    };
    Ok(Append {
        mailbox: name(m)?,
        flags,
        date,
        utf8,
        message,
    })
}

fn fetch(uid: bool, set: SequenceSet, v: &Value, tail: &[Value]) -> Result<Fetch, Error> {
    let mut items = Vec::new();
    match v {
        Value::List(l) => {
            for a in l {
                let attr = a.atom()?.parse()?;
                if matches!(attr, Attribute::Macro(_)) {
                    return Err(Error::Syntax);
                }
                items.push(attr);
            }
        }
        _ => items.push(v.atom()?.parse()?),
    }
    if items.is_empty() {
        return Err(Error::Syntax);
    }
    let mut changed_since = None;
    let mut vanished = false;
    let mut mods = match tail {
        [] => &[][..],
        [m] if !m.list()?.is_empty() => m.list()?,
        _ => return Err(Error::Syntax),
    };
    while !mods.is_empty() {
        match mods {
            [k, n, t @ ..] if k.is("CHANGEDSINCE") && changed_since.is_none() => {
                changed_since = Some(number(n.atom()?)?);
                mods = t;
            }
            [k, t @ ..] if k.is("VANISHED") && !vanished => {
                vanished = true;
                mods = t;
            }
            _ => return Err(Error::Syntax),
        }
    }
    if vanished && (!uid || changed_since.is_none()) {
        return Err(Error::Syntax);
    }
    Ok(Fetch {
        uid,
        set,
        items,
        changed_since,
        vanished,
    })
}

fn store(uid: bool, set: SequenceSet, args: &[Value]) -> Result<Store, Error> {
    let (unchanged_since, tail) = match args {
        [Value::List(l), t @ ..] => {
            let [k, n] = l.as_slice() else {
                return Err(Error::Syntax);
            };
            if !k.is("UNCHANGEDSINCE") {
                return Err(Error::Syntax);
            }
            (Some(number(n.atom()?)?), t)
        }
        _ => (None, args),
    };
    let [k, flags @ ..] = tail else {
        return Err(Error::Syntax);
    };
    let op = k.atom()?.to_ascii_uppercase();
    let silent = op.ends_with(".SILENT");
    let mode = match op.strip_suffix(".SILENT").unwrap_or(&op) {
        "FLAGS" => StoreMode::Replace,
        "+FLAGS" => StoreMode::Add,
        "-FLAGS" => StoreMode::Remove,
        _ => return Err(Error::Syntax),
    };
    let flags = match flags {
        [Value::List(l)] => words(l)?,
        [] => return Err(Error::Syntax),
        _ => words(flags)?,
    };
    check_flags(&flags)?;
    Ok(Store {
        uid,
        set,
        unchanged_since,
        mode,
        silent,
        flags,
    })
}

fn check_flags(flags: &[String]) -> Result<(), Error> {
    for f in flags {
        if !atom(f.strip_prefix('\\').unwrap_or(f)) || f.eq_ignore_ascii_case("\\Recent") {
            return Err(Error::Syntax);
        }
    }
    Ok(())
}

fn search(uid: bool, args: &[Value]) -> Result<Search, Error> {
    let (returns, args) = match args {
        [k, v, t @ ..] if k.is("RETURN") => (Some(words(v.list()?)?), t),
        _ => (None, args),
    };
    let (charset, keys) = match args {
        [k, v, t @ ..] if k.is("CHARSET") => (Some(String::from(v.string()?)), t),
        _ => (None, args),
    };
    if let Some(options) = &returns {
        for option in options {
            if !matches!(
                option.to_ascii_uppercase().as_str(),
                "MIN" | "MAX" | "ALL" | "COUNT" | "SAVE"
            ) {
                return Err(Error::Syntax);
            }
        }
    }
    Ok(Search {
        uid,
        returns,
        charset,
        keys: crate::search::keys(keys, 0)?,
    })
}

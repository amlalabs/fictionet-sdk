use crate::{Error, SequenceSet, Value, atom, number, send::a};
use alloc::{boxed::Box, string::String, vec::Vec};

/// A single search criterion. Adjacent criteria are intersected.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Key {
    /// All messages.
    All,
    /// A named system flag or keyword and whether it must be present.
    Flag(String, bool),
    /// Recent and unseen.
    New,
    /// Match a substring in an address, subject, body or whole message.
    Contains(String, Value),
    /// Header name and substring.
    Header(String, Value),
    /// A date criterion such as SENTSINCE and its day-month-year date.
    Date(String, String),
    /// Strictly larger than the given number of octets.
    Larger(u64),
    /// Strictly smaller than the given number of octets.
    Smaller(u64),
    /// Match a sequence set even in UID SEARCH.
    Sequence(SequenceSet),
    /// Match UIDs.
    Uid(SequenceSet),
    /// Modification sequence threshold and optional entry name and scope.
    ModSeq(u64, Option<(String, String)>),
    /// Negate a single key.
    Not(Box<Self>),
    /// Inclusive disjunction.
    Or(Box<Self>, Box<Self>),
    /// A parenthesized intersection.
    Group(Vec<Self>),
}

fn take<'a>(args: &mut &'a [Value]) -> Result<&'a Value, Error> {
    let (head, tail) = args.split_first().ok_or(Error::Syntax)?;
    *args = tail;
    Ok(head)
}

fn substring(args: &mut &[Value]) -> Result<Value, Error> {
    let value = take(args)?;
    match value {
        Value::Quoted(_) | Value::Literal(_) => Ok(value.clone()),
        Value::Atom(s) if atom(&s.replace(']', "x")) => Ok(value.clone()),
        _ => Err(Error::Syntax),
    }
}

fn mod_seq(args: &mut &[Value]) -> Result<Key, Error> {
    let entry = if let Some(Value::Quoted(name)) = args.first() {
        if !name.starts_with("/flags/") || name.len() == 7 {
            return Err(Error::Syntax);
        }
        take(args)?;
        let scope = take(args)?.atom()?.to_ascii_lowercase();
        if !matches!(scope.as_str(), "priv" | "shared" | "all") {
            return Err(Error::Syntax);
        }
        Some((name.clone(), scope))
    } else {
        None
    };
    Ok(Key::ModSeq(number(take(args)?.atom()?)?, entry))
}

pub fn date(s: &str) -> Result<String, Error> {
    let mut parts = s.split('-');
    let day = parts.next().ok_or(Error::Syntax)?;
    let month = parts.next().ok_or(Error::Syntax)?.to_ascii_uppercase();
    let year = parts.next().ok_or(Error::Syntax)?;
    if parts.next().is_some()
        || day.len() > 2
        || !(1..=31).contains(&number(day)?)
        || !matches!(
            month.as_str(),
            "JAN"
                | "FEB"
                | "MAR"
                | "APR"
                | "MAY"
                | "JUN"
                | "JUL"
                | "AUG"
                | "SEP"
                | "OCT"
                | "NOV"
                | "DEC"
        )
        || year.len() != 4
        || number(year).is_err()
    {
        return Err(Error::Syntax);
    }
    Ok(String::from(s))
}

pub fn keys(mut args: &[Value], depth: usize) -> Result<Vec<Key>, Error> {
    if args.is_empty() {
        return Err(Error::Syntax);
    }
    let mut out = Vec::new();
    while !args.is_empty() {
        out.push(key(&mut args, depth)?);
    }
    Ok(out)
}

fn key(args: &mut &[Value], depth: usize) -> Result<Key, Error> {
    if depth >= 32 {
        return Err(Error::Limit);
    }
    let first = take(args)?;
    if let Value::List(items) = first {
        return Ok(Key::Group(keys(items, depth + 1)?));
    }
    let word = first.atom()?.to_ascii_uppercase();
    Ok(match word.as_str() {
        "ALL" => Key::All,
        "NEW" => Key::New,
        "OLD" => Key::Flag(String::from("\\RECENT"), false),
        "KEYWORD" | "UNKEYWORD" => {
            let flag = take(args)?.atom()?;
            if !atom(flag) {
                return Err(Error::Syntax);
            }
            Key::Flag(String::from(flag), word == "KEYWORD")
        }
        "FROM" | "TO" | "CC" | "BCC" | "SUBJECT" | "BODY" | "TEXT" => {
            Key::Contains(word, substring(args)?)
        }
        "HEADER" => Key::Header(String::from(take(args)?.string()?), substring(args)?),
        "ON" | "BEFORE" | "SINCE" | "SENTON" | "SENTBEFORE" | "SENTSINCE" => {
            Key::Date(word, date(take(args)?.string()?)?)
        }
        "LARGER" => Key::Larger(number(take(args)?.atom()?)?),
        "SMALLER" => Key::Smaller(number(take(args)?.atom()?)?),
        "UID" => Key::Uid(take(args)?.atom()?.parse()?),
        "MODSEQ" => mod_seq(args)?,
        "NOT" => Key::Not(Box::new(key(args, depth + 1)?)),
        "OR" => Key::Or(
            Box::new(key(args, depth + 1)?),
            Box::new(key(args, depth + 1)?),
        ),
        _ => {
            let flag = word.strip_prefix("UN").unwrap_or(&word);
            match flag {
                "SEEN" | "DELETED" | "FLAGGED" | "ANSWERED" | "DRAFT" | "RECENT"
                    if word != "UNRECENT" =>
                {
                    let mut name = String::from("\\");
                    name.push_str(flag);
                    Key::Flag(name, flag == word)
                }
                _ => Key::Sequence(word.parse()?),
            }
        }
    })
}

impl Key {
    pub(crate) fn write(&self, out: &mut Vec<Value>, depth: usize) -> Result<(), Error> {
        if depth >= 32 {
            return Err(Error::Limit);
        }
        match self {
            Self::All => out.push(a("ALL")),
            Self::New => out.push(a("NEW")),
            Self::Flag(name, yes) => {
                if let Some(flag) = name.strip_prefix('\\') {
                    if !yes && flag.eq_ignore_ascii_case("recent") {
                        out.push(a("OLD"));
                    } else {
                        let mut key = String::from(if *yes { "" } else { "UN" });
                        key.push_str(&flag.to_ascii_uppercase());
                        out.push(Value::Atom(key));
                    }
                } else {
                    out.extend([a(if *yes { "KEYWORD" } else { "UNKEYWORD" }), a(name)]);
                }
            }
            Self::Contains(name, v) => out.extend([a(name), v.clone()]),
            Self::Header(name, v) => {
                out.extend([a("HEADER"), Value::Quoted(name.clone()), v.clone()]);
            }
            Self::Date(name, v) => out.extend([a(name), a(v)]),
            Self::Larger(n) => out.extend([a("LARGER"), a(n)]),
            Self::Smaller(n) => out.extend([a("SMALLER"), a(n)]),
            Self::Sequence(set) => out.push(a(set)),
            Self::Uid(set) => out.extend([a("UID"), a(set)]),
            Self::ModSeq(n, entry) => {
                out.push(a("MODSEQ"));
                if let Some((name, scope)) = entry {
                    out.extend([Value::Quoted(name.clone()), a(scope)]);
                }
                out.push(a(n));
            }
            Self::Not(k) => {
                out.push(a("NOT"));
                k.write(out, depth + 1)?;
            }
            Self::Or(left, right) => {
                out.push(a("OR"));
                left.write(out, depth + 1)?;
                right.write(out, depth + 1)?;
            }
            Self::Group(g) => {
                let mut list = Vec::new();
                for k in g {
                    k.write(&mut list, depth + 1)?;
                }
                out.push(Value::List(list));
            }
        }
        Ok(())
    }
}

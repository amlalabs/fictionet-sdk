use crate::{Error, SequenceSet, atom, nonzero, number};
use alloc::{string::String, vec::Vec};
use core::fmt;

/// Structured response codes. Unknown extensions retain their spelling.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Code {
    /// Current capability set.
    Capability(Vec<String>),
    /// Selected read-only.
    ReadOnly,
    /// Selected read-write.
    ReadWrite,
    /// Previous mailbox closed.
    Closed,
    /// First unseen sequence number.
    Unseen(u32),
    /// Persistent flags, including the keyword wildcard.
    PermanentFlags(Vec<String>),
    /// UID validity.
    UidValidity(u32),
    /// Predicted next UID.
    UidNext(u32),
    /// UID validity and assigned UID for one APPEND.
    AppendUid(u32, u32),
    /// Destination UID validity and corresponding source and destination UID sets.
    CopyUid(u32, SequenceSet, SequenceSet),
    /// A destination mailbox may need creation.
    TryCreate,
    /// The mailbox has no persistent modification sequences.
    NoModSeq,
    /// Current modification sequence.
    HighestModSeq(u64),
    /// Conditional STORE conflicts.
    Modified(SequenceSet),
    /// Other code with any arguments, without the brackets.
    Other(String),
}

fn uid_count(set: &SequenceSet) -> Result<u64, Error> {
    let SequenceSet::Ranges(ranges) = set else {
        return Err(Error::Syntax);
    };
    let mut count = 0u64;
    for &(start, end) in ranges {
        let (Some(a), Some(b)) = (start, end) else {
            return Err(Error::Syntax);
        };
        count += u64::from(a.abs_diff(b)) + 1;
        if count > u64::from(u32::MAX) {
            return Err(Error::Number);
        }
    }
    Ok(count)
}

fn copy(args: &str) -> Result<Code, Error> {
    let (v, tail) = args.split_once(' ').ok_or(Error::Syntax)?;
    let (src, dst) = tail.split_once(' ').ok_or(Error::Syntax)?;
    let source = src.parse()?;
    let destination = dst.parse()?;
    if uid_count(&source)? != uid_count(&destination)? {
        return Err(Error::Syntax);
    }
    Ok(Code::CopyUid(nonzero(v)?, source, destination))
}

impl core::str::FromStr for Code {
    type Err = Error;
    fn from_str(s: &str) -> Result<Self, Error> {
        if s.contains(['\r', '\n', ']', '\0']) {
            return Err(Error::Syntax);
        }
        let (name, args) = s.split_once(' ').unwrap_or((s, ""));
        if !atom(name) {
            return Err(Error::Syntax);
        }
        Ok(match name.to_ascii_uppercase().as_str() {
            "CAPABILITY" => {
                let mut names = Vec::new();
                for name in args.split_ascii_whitespace() {
                    if !atom(name) {
                        return Err(Error::Syntax);
                    }
                    names.push(String::from(name));
                }
                Self::Capability(names)
            }
            "PERMANENTFLAGS" => {
                let mut flags = Vec::new();
                let inner = args
                    .strip_prefix('(')
                    .ok_or(Error::Syntax)?
                    .strip_suffix(')')
                    .ok_or(Error::Syntax)?;
                for flag in inner.split_ascii_whitespace() {
                    if flag != "\\*" && !atom(flag.strip_prefix('\\').unwrap_or(flag)) {
                        return Err(Error::Syntax);
                    }
                    flags.push(String::from(flag));
                }
                Self::PermanentFlags(flags)
            }
            "READ-ONLY" if args.is_empty() => Self::ReadOnly,
            "READ-WRITE" if args.is_empty() => Self::ReadWrite,
            "CLOSED" if args.is_empty() => Self::Closed,
            "TRYCREATE" if args.is_empty() => Self::TryCreate,
            "NOMODSEQ" if args.is_empty() => Self::NoModSeq,
            "UIDNEXT" => Self::UidNext(nonzero(args)?),
            "UIDVALIDITY" => Self::UidValidity(nonzero(args)?),
            "UNSEEN" => Self::Unseen(nonzero(args)?),
            "MODIFIED" => Self::Modified(SequenceSet::concrete(args)?),
            "HIGHESTMODSEQ" => {
                let n = number(args)?;
                if n == 0 {
                    return Err(Error::Number);
                }
                Self::HighestModSeq(n)
            }
            "APPENDUID" => {
                let (validity, uid) = args.split_once(' ').ok_or(Error::Syntax)?;
                Self::AppendUid(nonzero(validity)?, nonzero(uid)?)
            }
            "COPYUID" => copy(args)?,
            _ => Self::Other(String::from(s)),
        })
    }
}

impl fmt::Display for Code {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Capability(names) => write!(f, "CAPABILITY {}", names.join(" ")),
            Self::PermanentFlags(flags) => write!(f, "PERMANENTFLAGS ({})", flags.join(" ")),
            Self::ReadOnly => f.write_str("READ-ONLY"),
            Self::ReadWrite => f.write_str("READ-WRITE"),
            Self::Closed => f.write_str("CLOSED"),
            Self::TryCreate => f.write_str("TRYCREATE"),
            Self::NoModSeq => f.write_str("NOMODSEQ"),
            Self::UidNext(uid) => write!(f, "UIDNEXT {uid}"),
            Self::UidValidity(v) => write!(f, "UIDVALIDITY {v}"),
            Self::Unseen(n) => write!(f, "UNSEEN {n}"),
            Self::Modified(set) => write!(f, "MODIFIED {set}"),
            Self::HighestModSeq(n) => write!(f, "HIGHESTMODSEQ {n}"),
            Self::AppendUid(v, n) => write!(f, "APPENDUID {v} {n}"),
            Self::CopyUid(v, src, dst) => write!(f, "COPYUID {v} {src} {dst}"),
            Self::Other(s) => f.write_str(s),
        }
    }
}

use crate::{Data, Enabled, Error, Imap, State, Status, Text, proto};
use alloc::{string::String, vec::Vec};
use proto::{Code, Command as C, Key, SequenceSet, Value};

/// Facts reported for the current selection. Missing and empty values differ.
/// Per-message flags, saved search results and durable history live in the store.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Mailbox {
    /// Total messages after applying removals.
    pub exists: Option<u32>,
    /// Rev1 recent messages.
    pub recent: Option<u32>,
    /// Available flags.
    pub flags: Option<Vec<String>>,
    /// Writable flags, possibly including the keyword wildcard.
    pub permanent: Option<Vec<String>>,
    /// UID validity of this mailbox incarnation.
    pub uid_validity: Option<u32>,
    /// Predicted next UID.
    pub uid_next: Option<u32>,
    /// Highest modification sequence from the server or completed updates.
    pub highest_mod_seq: Option<u64>,
    /// Server explicitly reported that modification sequences are not persistent.
    pub no_mod_seq: bool,
    /// Name in the selection LIST response.
    pub name: Option<String>,
}

#[derive(Clone, Copy, Default)]
pub enum Changes {
    #[default]
    None,
    Observed(u64),
    Explicit,
}

impl Changes {
    pub(super) fn observe(&mut self, pairs: &[(String, Value)]) {
        if matches!(self, Self::Explicit) {
            return;
        }
        for (key, value) in pairs {
            if key.eq_ignore_ascii_case("MODSEQ")
                && let Value::List(items) = value
                && let [Value::Atom(n)] = items.as_slice()
                && let Ok(seq) = n.parse::<u64>()
            {
                let old = match self {
                    Self::Observed(v) => *v,
                    _ => 0,
                };
                *self = Self::Observed(old.max(seq));
            }
        }
    }
}

impl Mailbox {
    pub(super) const fn ready(&self, enabled: Enabled) -> bool {
        self.exists.is_some()
            && self.flags.is_some()
            && self.permanent.is_some()
            && self.uid_validity.is_some()
            && self.uid_next.is_some()
            && (if enabled.rev2 {
                self.name.is_some()
            } else {
                self.recent.is_some()
            })
            && (!enabled.condstore || self.no_mod_seq || self.highest_mod_seq.is_some())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Operation {
    Authenticate,
    Tls,
    Logout,
    Select {
        examine: bool,
        validity: Option<u32>,
    },
    Close,
    Unselect,
    Idle,
    Fetch {
        uid: bool,
        vanished: bool,
    },
    Store(bool),
    Search {
        uid: bool,
        sequence: bool,
    },
    Copy(bool),
    Move(bool),
    Expunge(bool),
    Other,
}

impl Operation {
    pub(super) fn new(command: &C) -> Self {
        match command {
            C::Login(..) | C::Authenticate(..) => Self::Authenticate,
            C::StartTls => Self::Tls,
            C::Logout => Self::Logout,
            C::Select(s) => Self::Select {
                examine: s.examine,
                validity: s.qresync.as_ref().map(|sync| sync.validity),
            },
            C::Close => Self::Close,
            C::Unselect => Self::Unselect,
            C::Idle => Self::Idle,
            C::Fetch(f) => Self::Fetch {
                uid: f.uid,
                vanished: f.vanished,
            },
            C::Store(s) => Self::Store(s.uid),
            C::Search(s) => Self::Search {
                uid: s.uid,
                sequence: uses(&s.keys, false),
            },
            C::Copy(uid, ..) => Self::Copy(*uid),
            C::Move(uid, ..) => Self::Move(*uid),
            C::Expunge(ids) => Self::Expunge(ids.is_some()),
            _ => Self::Other,
        }
    }

    const fn uid(self) -> bool {
        match self {
            Self::Store(uid)
            | Self::Copy(uid)
            | Self::Move(uid)
            | Self::Expunge(uid)
            | Self::Fetch { uid, .. }
            | Self::Search { uid, .. } => uid,
            _ => false,
        }
    }
}

pub fn uses(keys: &[Key], mod_seq: bool) -> bool {
    for key in keys {
        match key {
            Key::ModSeq(..) if mod_seq => return true,
            Key::Sequence(_) if !mod_seq => return true,
            Key::Or(a, b) => {
                if uses(core::slice::from_ref(a.as_ref()), mod_seq)
                    || uses(core::slice::from_ref(b.as_ref()), mod_seq)
                {
                    return true;
                }
            }
            Key::Not(k) if uses(core::slice::from_ref(k.as_ref()), mod_seq) => return true,
            Key::Group(g) if uses(g, mod_seq) => return true,
            _ => (),
        }
    }
    false
}

#[derive(Clone)]
pub struct Pending {
    pub tag: String,
    pub op: Operation,
    pub fetched: bool,
    pub removed: bool,
    pub search: Option<Results>,
}

#[derive(Clone)]
pub struct Results {
    pub options: Option<Vec<String>>,
    pub mod_seq: bool,
}

impl Results {
    pub(super) fn new(c: &C) -> Option<Self> {
        let C::Search(s) = c else {
            return None;
        };
        Some(Self {
            options: s.returns.clone(),
            mod_seq: uses(&s.keys, true),
        })
    }
}

impl Imap {
    pub(super) fn observe(&mut self, data: &Data) {
        if matches!(data, Data::Expunge(_) | Data::Vanished(false, _))
            && let Some(p) = &mut self.pending
        {
            p.removed = true;
        }
        match data {
            Data::Capability(names) => self.capabilities_from(names.clone()),
            Data::Enabled(names) => {
                for name in names {
                    self.enabled.enable(name);
                }
            }
            Data::Flags(flags) => self.mailbox.flags = Some(flags.clone()),
            Data::List(false, _, _, name, _)
                if matches!(
                    self.pending.as_ref().map(|p| p.op),
                    Some(Operation::Select { .. })
                ) =>
            {
                self.mailbox.name = Some(name.clone());
            }
            Data::Recent(n) => self.mailbox.recent = Some(*n),
            Data::Exists(n) => self.mailbox.exists = Some(*n),
            Data::Expunge(_) => self.mailbox.exists = Some(self.exists().saturating_sub(1)),
            Data::Vanished(false, set) => {
                self.mailbox.exists = Some(self.exists().saturating_sub(cardinality(set)));
            }
            Data::Fetch(..) => {
                if let Some(p) = &mut self.pending {
                    p.fetched = true;
                }
            }
            _ => (),
        }
    }

    pub(super) fn code(&mut self, info: &Text) {
        if info.status != Status::Ok && info.status != Status::PreAuth {
            return;
        }
        match &info.code {
            Some(Code::NoModSeq) => {
                self.changes = Changes::Explicit;
                self.mailbox.no_mod_seq = true;
                self.mailbox.highest_mod_seq = None;
            }
            Some(Code::HighestModSeq(n)) => {
                self.changes = Changes::Explicit;
                self.mailbox.highest_mod_seq = Some(*n);
                self.mailbox.no_mod_seq = false;
            }
            Some(Code::Capability(caps)) => self.capabilities_from(caps.clone()),
            Some(Code::UidNext(n)) => self.mailbox.uid_next = Some(*n),
            Some(Code::UidValidity(n)) => {
                if self.mailbox.uid_validity.is_some_and(|v| v != *n) {
                    self.mailbox.highest_mod_seq = None;
                    self.mailbox.no_mod_seq = false;
                    self.changes = Changes::None;
                }
                self.mailbox.uid_validity = Some(*n);
            }
            Some(Code::PermanentFlags(names)) => self.mailbox.permanent = Some(names.clone()),
            _ => (),
        }
    }

    pub(super) fn check_data(&self, data: &Data) -> Result<(), Error> {
        let p = self.pending.as_ref().ok_or(Error::State)?;
        let op = p.op;
        let selected =
            matches!(self.state, State::Selected(_)) || matches!(op, Operation::Select { .. });
        match data {
            Data::Enabled(_)
            | Data::Capability(_)
            | Data::Search(..)
            | Data::ESearch(_)
            | Data::Other(_) => return Err(Error::State),
            Data::Recent(_) if self.enabled.rev2 => return Err(Error::State),
            Data::Exists(n) if !selected || *n < self.exists() => return Err(Error::State),
            Data::Expunge(n) if self.enabled.qresync || *n > self.exists() => {
                return Err(Error::State);
            }
            Data::Vanished(_, _) if !self.enabled.qresync => return Err(Error::State),
            Data::Expunge(_) | Data::Vanished(..)
                if !selected
                    || matches!(op, Operation::Close | Operation::Unselect)
                    || (!op.uid()
                        && matches!(
                            op,
                            Operation::Fetch { .. }
                                | Operation::Store(_)
                                | Operation::Search { .. }
                        )) =>
            {
                return Err(Error::State);
            }
            Data::Vanished(true, _) => {
                if p.fetched || self.mailbox.no_mod_seq {
                    return Err(Error::State);
                }
                match op {
                    Operation::Select {
                        validity: Some(n), ..
                    } if Some(n) == self.mailbox.uid_validity => (),
                    Operation::Fetch { vanished: true, .. } => (),
                    _ => return Err(Error::State),
                }
            }
            Data::Vanished(false, set)
                if cardinality(set) > self.exists()
                    || matches!(op, Operation::Search { sequence: true, .. }) =>
            {
                return Err(Error::State);
            }
            Data::Fetch(n, pairs) => {
                if !selected || *n > self.exists() {
                    return Err(Error::State);
                }
                if let Operation::Select {
                    validity: Some(v), ..
                } = op
                    && (self.mailbox.uid_validity != Some(v) || self.mailbox.no_mod_seq)
                {
                    return Err(Error::State);
                }
                let unsolicited = !matches!(op, Operation::Fetch { .. } | Operation::Store(_));
                self.check_items(
                    pairs,
                    op.uid()
                        || op == Operation::Idle
                        || (self.enabled.condstore && !self.mailbox.no_mod_seq)
                        || (self.enabled.rev2 && unsolicited),
                )?;
            }
            _ => (),
        }
        Ok(())
    }

    fn check_items(&self, pairs: &[(String, Value)], uid: bool) -> Result<(), Error> {
        let mut got_uid = false;
        let mut got_mod = false;
        for (name, value) in pairs {
            if name.eq_ignore_ascii_case("UID") && matches!(value, Value::Atom(_)) {
                got_uid = true;
            }
            if name.eq_ignore_ascii_case("MODSEQ") && matches!(value, Value::List(_)) {
                got_mod = true;
            }
        }
        if uid && !got_uid {
            return Err(Error::State);
        }
        if self.enabled.condstore && !self.mailbox.no_mod_seq && !got_mod {
            return Err(Error::State);
        }
        Ok(())
    }
}
fn cardinality(set: &SequenceSet) -> u32 {
    let SequenceSet::Ranges(ranges) = set else {
        return 0;
    };
    let mut sorted = Vec::new();
    for &(a, b) in ranges {
        if let (Some(a), Some(b)) = (a, b) {
            sorted.push((a.min(b), a.max(b)));
        }
    }
    sorted.sort_unstable();
    let mut last = 0;
    let mut total = 0;
    for (lo, hi) in sorted {
        if hi > last {
            total += hi - last.max(lo.saturating_sub(1));
            last = hi;
        }
    }
    total
}

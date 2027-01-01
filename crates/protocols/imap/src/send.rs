use crate::{
    Command as C, Error, Fetch, List, Literals, Request, Select, Store, StoreMode, Value as V, wire,
};
use alloc::{
    string::{String, ToString},
    vec,
    vec::Vec,
};
use base64ct::{Base64, Encoding};

pub fn a(s: impl ToString + Copy) -> V {
    V::Atom(s.to_string())
}
fn q(s: &str) -> V {
    V::Quoted(String::from(s))
}
pub fn atoms(names: &[String]) -> Vec<V> {
    let mut v = Vec::new();
    for n in names {
        v.push(a(n));
    }
    v
}

impl Request {
    /// Encode in wire order. Send one piece and then wait for a continuation
    /// before each subsequent piece. An early completion cancels the rest.
    ///
    /// # Errors
    /// Rejects illegal tags, invalid arguments and line breaks outside literals.
    pub fn encode(&self, literals: Literals) -> Result<Vec<Vec<u8>>, Error> {
        let mut v = vec![a(&self.tag)];
        let (uid, op, args) = parts(&self.command)?;
        if uid {
            v.push(a("UID"));
        }
        v.push(a(op));
        v.extend(args);
        Self::parse(&v)?;
        wire::encode(&v, Some(literals))
    }
}

fn parts(c: &C) -> Result<(bool, &'static str, Vec<V>), Error> {
    let (name, args) = match c {
        C::Capability => ("CAPABILITY", vec![]),
        C::Noop => ("NOOP", vec![]),
        C::Logout => ("LOGOUT", vec![]),
        C::StartTls => ("STARTTLS", vec![]),
        C::Login(user, pass) => ("LOGIN", vec![q(user), q(pass)]),
        C::Authenticate(mechanism, data) => ("AUTHENTICATE", auth(mechanism, data.as_deref())),
        C::Id(id) => ("ID", vec![id.clone()]),
        C::Enable(names) => ("ENABLE", atoms(names)),
        C::Idle => ("IDLE", vec![]),
        C::Namespace => ("NAMESPACE", vec![]),
        C::Select(s) => (if s.examine { "EXAMINE" } else { "SELECT" }, select(s)),
        C::Create(m, uses) => {
            let mut args = vec![q(m)];
            if !uses.is_empty() {
                args.push(V::List(vec![a("USE"), V::List(atoms(uses))]));
            }
            ("CREATE", args)
        }
        C::Delete(m) => ("DELETE", vec![q(m)]),
        C::Rename(m, n) => ("RENAME", vec![q(m), q(n)]),
        C::Subscribe(m) => ("SUBSCRIBE", vec![q(m)]),
        C::Unsubscribe(m) => ("UNSUBSCRIBE", vec![q(m)]),
        C::List(l) => (if l.lsub { "LSUB" } else { "LIST" }, list(l)),
        C::Status(m, items) => ("STATUS", vec![q(m), V::List(atoms(items))]),
        C::Append(p) => {
            let mut args = vec![q(&p.mailbox)];
            if !p.flags.is_empty() {
                args.push(V::List(atoms(&p.flags)));
            }
            if let Some(d) = &p.date {
                args.push(q(d));
            }
            if p.utf8 {
                args.push(a("UTF8"));
                args.push(V::List(vec![V::Binary(p.message.clone())]));
            } else {
                args.push(V::Literal(p.message.clone()));
            }
            ("APPEND", args)
        }
        C::Check => ("CHECK", vec![]),
        C::Close => ("CLOSE", vec![]),
        C::Unselect => ("UNSELECT", vec![]),
        C::Expunge(None) => ("EXPUNGE", vec![]),
        C::Expunge(Some(set)) => return Ok((true, "EXPUNGE", vec![a(set)])),
        C::Search(s) => {
            let mut args = Vec::new();
            if let Some(opts) = &s.returns {
                args.extend([a("RETURN"), V::List(atoms(opts))]);
            }
            if let Some(cs) = &s.charset {
                args.extend([a("CHARSET"), a(cs)]);
            }
            for key in &s.keys {
                key.write(&mut args, 0)?;
            }
            return Ok((s.uid, "SEARCH", args));
        }
        C::Fetch(f) => return Ok((f.uid, "FETCH", fetch(f))),
        C::Store(s) => return Ok((s.uid, "STORE", store(s))),
        C::Copy(uid, set, m) => return Ok((*uid, "COPY", vec![a(set), q(m)])),
        C::Move(uid, set, m) => return Ok((*uid, "MOVE", vec![a(set), q(m)])),
    };
    Ok((false, name, args))
}

fn select(s: &Select) -> Vec<V> {
    let mut args = vec![q(&s.mailbox)];
    let mut opts = Vec::new();
    if s.condstore {
        opts.push(a("CONDSTORE"));
    }
    if let Some(sync) = &s.qresync {
        let mut data = vec![a(sync.validity), a(sync.mod_seq)];
        if let Some(known) = &sync.known {
            data.push(a(known));
        }
        if let Some((seq, ids)) = &sync.matches {
            data.push(V::List(vec![a(seq), a(ids)]));
        }
        opts.extend([a("QRESYNC"), V::List(data)]);
    }
    if !opts.is_empty() {
        args.push(V::List(opts));
    }
    args
}

fn list(l: &List) -> Vec<V> {
    let mut args = Vec::new();
    if !l.select.is_empty() {
        args.push(V::List(atoms(&l.select)));
    }
    args.push(q(&l.reference));
    if let [s] = l.patterns.as_slice() {
        args.push(q(s));
    } else {
        let mut patterns = Vec::new();
        for p in &l.patterns {
            patterns.push(q(p));
        }
        args.push(V::List(patterns));
    }
    if !l.returns.is_empty() {
        args.extend([a("RETURN"), V::List(l.returns.clone())]);
    }
    args
}

fn fetch(f: &Fetch) -> Vec<V> {
    let mut items = Vec::new();
    for attr in &f.items {
        items.push(a(attr));
    }
    let mut args = vec![a(&f.set)];
    if items.len() == 1 {
        args.extend(items);
    } else {
        args.push(V::List(items));
    }
    let mut mods = Vec::new();
    if let Some(n) = f.changed_since {
        mods.extend([a("CHANGEDSINCE"), a(n)]);
    }
    if f.vanished {
        mods.push(a("VANISHED"));
    }
    if !mods.is_empty() {
        args.push(V::List(mods));
    }
    args
}

fn store(s: &Store) -> Vec<V> {
    let mut args = vec![a(&s.set)];
    if let Some(n) = s.unchanged_since {
        args.push(V::List(vec![a("UNCHANGEDSINCE"), a(n)]));
    }
    let mut op = String::from(match s.mode {
        StoreMode::Add => "+FLAGS",
        StoreMode::Remove => "-FLAGS",
        StoreMode::Replace => "FLAGS",
    });
    if s.silent {
        op.push_str(".SILENT");
    }
    args.extend([a(&op), V::List(atoms(&s.flags))]);
    args
}

fn auth(mechanism: &str, data: Option<&[u8]>) -> Vec<V> {
    let mut args = vec![a(mechanism)];
    if let Some(bytes) = data {
        args.push(if bytes.is_empty() {
            a("=")
        } else {
            a(&Base64::encode_string(bytes))
        });
    }
    args
}

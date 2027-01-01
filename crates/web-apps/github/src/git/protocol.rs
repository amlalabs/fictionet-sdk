//! Stateless upload-pack version 2 and receive-pack.

use super::{BTreeSet, Error, Git, Oid, String, Vec, format, valid_ref};
use alloc::borrow::ToOwned;
use core::fmt::Write;
use serde::{Deserialize, Serialize};

fn packet(out: &mut Vec<u8>, data: impl AsRef<[u8]>) {
    let data = data.as_ref();
    out.extend(format!("{:04x}", data.len() + 4).bytes());
    out.extend(data);
}

fn lines<'a>(data: &mut &'a [u8]) -> Result<Vec<&'a str>, Error> {
    let mut lines = Vec::new();
    loop {
        let (size, rest) = data.split_at_checked(4).ok_or(Error::Invalid)?;
        let size = str::from_utf8(size)
            .ok()
            .and_then(|s| usize::from_str_radix(s, 16).ok())
            .ok_or(Error::Invalid)?;
        *data = rest;
        if size == 0 {
            return Ok(lines);
        }
        if size == 1 {
            continue;
        }
        let (line, rest) = rest
            .split_at_checked(size.checked_sub(4).ok_or(Error::Invalid)?)
            .ok_or(Error::Invalid)?;
        *data = rest;
        lines.push(
            str::from_utf8(line)
                .map_err(|_| Error::Invalid)?
                .trim_end_matches('\n'),
        );
    }
}

/// A command in a receive-pack request.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Update {
    /// Full ref name.
    pub name: String,
    /// Expected tip, zero for creation.
    pub old: Oid,
    /// Requested tip, zero for deletion.
    pub new: Oid,
}

/// A batch of ref edits with a shared pack.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Push {
    /// All updates take effect together.
    pub updates: Vec<Update>,
    /// A complete or thin Git pack. Empty for deletion.
    pub pack: Vec<u8>,
}

impl Push {
    /// Reads a receive-pack request body.
    ///
    /// # Errors
    /// Commands must supply both object names and a full reference.
    pub fn read(mut data: &[u8]) -> Result<Self, Error> {
        let mut updates = Vec::new();
        for line in lines(&mut data)? {
            let line = line.split_once('\0').map_or(line, |(cmd, _)| cmd);
            let mut fields = line.split(' ');
            let old = fields.next().ok_or(Error::Invalid)?.parse()?;
            let new = fields.next().ok_or(Error::Invalid)?.parse()?;
            let name = fields.next().ok_or(Error::Invalid)?;
            if !valid_ref(name) || fields.next().is_some() {
                return Err(Error::Invalid);
            }
            updates.push(Update {
                name: name.to_owned(),
                old,
                new,
            });
        }
        if updates.is_empty() {
            return Err(Error::Invalid);
        }
        Ok(Self {
            updates,
            pack: data.to_vec(),
        })
    }

    /// The report-status body after applying or refusing this push.
    #[must_use]
    pub fn report(&self, result: &Result<(), Error>) -> Vec<u8> {
        let mut out = Vec::new();
        if result == &Err(Error::Pack) {
            packet(&mut out, "unpack invalid pack\n");
        } else {
            packet(&mut out, "unpack ok\n");
        }
        for update in &self.updates {
            let name = &update.name;
            packet(
                &mut out,
                match result {
                    Ok(()) => format!("ok {name}\n"),
                    Err(error) => format!("ng {name} {error}\n"),
                },
            );
        }
        out.extend(b"0000");
        out
    }
}

impl Git {
    /// Advertisement for an HTTP GET with `Git-Protocol: version=2`.
    #[must_use]
    pub fn upload_advertisement() -> Vec<u8> {
        let mut out = Vec::new();
        for line in [
            "version 2\n",
            "ls-refs=unborn\n",
            "fetch\n",
            "object-format=sha1\n",
        ] {
            packet(&mut out, line);
        }
        out.extend(b"0000");
        out
    }

    /// Advertisement for a push.
    #[must_use]
    pub fn receive_advertisement(&self) -> Vec<u8> {
        let mut out = Vec::new();
        packet(&mut out, "# service=git-receive-pack\n");
        out.extend(b"0000");
        let mut caps = "\0report-status delete-refs ofs-delta atomic object-format=sha1";
        for (name, id) in &self.refs {
            packet(&mut out, format!("{id} {name}{caps}\n"));
            caps = "";
        }
        if self.refs.is_empty() {
            packet(&mut out, format!("{} capabilities^{{}}{caps}\n", Oid::ZERO));
        }
        out.extend(b"0000");
        out
    }

    /// Handles an HTTP upload-pack request, with the short default branch name.
    ///
    /// # Errors
    /// Rejects invalid packets, unknown commands and unreachable wants.
    pub fn upload(&self, default: &str, mut data: &[u8]) -> Result<Vec<u8>, Error> {
        let args = lines(&mut data)?;
        match args.first().copied() {
            Some("command=ls-refs") => Ok(self.list(default, &args)),
            Some("command=fetch") => self.fetch(&args),
            _ => Err(Error::Invalid),
        }
    }

    fn list(&self, default: &str, args: &[&str]) -> Vec<u8> {
        let prefixes: Vec<_> = args
            .iter()
            .filter_map(|s| s.strip_prefix("ref-prefix "))
            .collect();
        let include =
            |name: &str| prefixes.is_empty() || prefixes.iter().any(|p| name.starts_with(p));
        let mut out = Vec::new();
        let head = format!("refs/heads/{default}");
        if include("HEAD") {
            let sym = if args.contains(&"symrefs") {
                format!(" symref-target:{head}")
            } else {
                String::new()
            };
            if let Some(id) = self.refs.get(&head) {
                packet(&mut out, format!("{id} HEAD{sym}\n"));
            } else if args.contains(&"unborn") {
                packet(&mut out, format!("unborn HEAD{sym}\n"));
            }
        }
        for (name, id) in &self.refs {
            if include(name) {
                let mut line = format!("{id} {name}");
                if args.contains(&"peel")
                    && let Some(target) = self.resolve(name)
                    && target != *id
                {
                    let _ = write!(line, " peeled:{target}");
                }
                packet(&mut out, line + "\n");
            }
        }
        out.extend(b"0000");
        out
    }

    fn fetch(&self, args: &[&str]) -> Result<Vec<u8>, Error> {
        let ids = |prefix: &str| {
            args.iter()
                .filter_map(|line| line.strip_prefix(prefix))
                .map(str::parse)
                .collect::<Result<Vec<Oid>, Error>>()
        };
        let want = ids("want ")?;
        let mut have = ids("have ")?;
        let visible = self.reachable(self.refs.values().copied())?;
        if want.is_empty() || want.iter().any(|id| !visible.contains(id)) {
            return Err(Error::Missing);
        }
        have.retain(|id| visible.contains(id));
        let mut out = Vec::new();
        if !args.contains(&"done") {
            packet(&mut out, "acknowledgments\n");
            if have.is_empty() {
                packet(&mut out, "NAK\n");
                out.extend(b"0000");
                return Ok(out);
            }
            for id in &have {
                packet(&mut out, format!("ACK {id}\n"));
            }
            packet(&mut out, "ready\n");
            out.extend(b"0001");
        }
        packet(&mut out, "packfile\n");
        for chunk in self.pack(&want, &have)?.chunks(65515) {
            out.extend(format!("{:04x}\x01", chunk.len() + 5).bytes());
            out.extend(chunk);
        }
        out.extend(b"0000");
        Ok(out)
    }

    /// Installs a validated pack and edits its refs atomically. The policy
    /// sees every command before any object becomes visible.
    ///
    /// # Errors
    /// Stale tips, denied commands, invalid packs and missing objects leave
    /// the repository unchanged.
    pub fn receive(
        &mut self,
        push: &Push,
        mut policy: impl FnMut(&Update) -> Result<(), Error>,
    ) -> Result<(), Error> {
        let mut names = BTreeSet::new();
        for update in &push.updates {
            if !names.insert(&update.name) {
                return Err(Error::Invalid);
            }
            policy(update)?;
        }
        if names.is_empty() {
            return Err(Error::Invalid);
        }
        let mut staged = self.clone();
        if !push.pack.is_empty() {
            staged.unpack(&push.pack)?;
        }
        let tip = |id| (id != Oid::ZERO).then_some(id);
        for update in &push.updates {
            staged.update(&update.name, tip(update.old), tip(update.new))?;
        }
        *self = staged;
        Ok(())
    }
}

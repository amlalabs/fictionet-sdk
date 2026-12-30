//! What a client sends on one connection, and how it is cut.

use std::fmt;

/// One request as octets, in the pieces that the shrinker may take out.
#[derive(Clone, Debug, Default)]
pub struct Message {
    /// The lines of the head, each with its end.
    pub head: Vec<Vec<u8>>,
    /// The parts of the body: the content, or the lines and data of chunks.
    pub body: Vec<Vec<u8>>,
    /// The client waits for a 100 (Continue) before the body.
    pub waits: bool,
}

impl Message {
    /// A request without fields.
    #[must_use]
    pub fn new(method: &str, target: &[u8], version: &str) -> Self {
        let line = [
            method.as_bytes(),
            b" ",
            target,
            b" HTTP/",
            version.as_bytes(),
            b"\r\n",
        ];
        Self {
            head: vec![line.concat(), b"\r\n".to_vec()],
            ..Self::default()
        }
    }

    /// Adds a line at the end of the head.
    pub fn field(&mut self, line: &[u8]) {
        let end = self.head.len() - 1;
        self.head.insert(end, [line, b"\r\n"].concat());
    }

    /// Takes out the lines of a field.
    pub fn remove(&mut self, name: &str) {
        let start = format!("{name}:");
        self.head.retain(|line| {
            let text = line.get(..start.len()).unwrap_or_default();
            !text.eq_ignore_ascii_case(start.as_bytes())
        });
    }

    /// Takes out the body and what announces it.
    pub fn unframe(&mut self) {
        for name in ["content-length", "transfer-encoding", "expect"] {
            self.remove(name);
        }
        self.body.clear();
        self.waits = false;
    }

    /// Puts another request line in place of the first one.
    pub fn request_line(&mut self, line: &[u8]) {
        let first = self.head.iter_mut().find(|line| *line != b"\r\n");
        if let Some(first) = first {
            *first = [line, b"\r\n"].concat();
        }
    }
}

/// What a client sends on one connection.
#[derive(Clone, Debug, Default)]
pub struct Run {
    /// The requests.
    pub messages: Vec<Message>,
    /// Where the octets are cut into pieces.
    pub cuts: Vec<usize>,
    /// How many octets at the end are never sent.
    pub missing: usize,
    /// The client leaves it to the server to close.
    pub stays: bool,
    /// The server's application answers only when nothing else can happen.
    pub late: bool,
    /// The request that was changed after it was drawn, and how.
    pub odd: Option<(usize, &'static str)>,
}

impl Run {
    /// Everything that is sent.
    #[must_use]
    pub fn octets(&self) -> Vec<u8> {
        let parts = self
            .messages
            .iter()
            .flat_map(|m| m.head.iter().chain(&m.body));
        let mut all: Vec<u8> = parts.flatten().copied().collect();
        all.truncate(all.len().saturating_sub(self.missing));
        all
    }

    /// Where each request starts, and where its body does.
    fn places(&self) -> Vec<(usize, usize)> {
        let length = |parts: &[Vec<u8>]| parts.iter().map(Vec::len).sum::<usize>();
        let mut at = 0;
        let mut places = Vec::new();
        for message in &self.messages {
            let body = at + length(&message.head);
            places.push((at, body));
            at = body + length(&message.body);
        }
        places
    }

    /// Where the requests start whose client waits for a 100 (Continue).
    #[must_use]
    pub fn waits(&self) -> Vec<usize> {
        let places = self.places();
        let waiting = self.messages.iter().zip(places).filter(|(m, _)| m.waits);
        waiting.map(|(_, (start, _))| start).collect()
    }

    /// The pieces in their order. With a number, the client waits after the
    /// piece until the request of that number has some answer.
    #[must_use]
    pub fn pieces(&self) -> Vec<(Vec<u8>, Option<usize>)> {
        let octets = self.octets();
        let places = self.places();
        let waits: Vec<(usize, usize)> = (0..places.len())
            .filter(|i| self.messages[*i].waits)
            .map(|i| (places[i].1, i))
            .collect();
        let mut ends = self.cuts.clone();
        ends.extend(waits.iter().map(|(at, _)| *at));
        ends.push(octets.len());
        ends.sort_unstable();
        ends.dedup();
        let mut start = 0;
        let mut pieces = Vec::new();
        for end in ends.into_iter().filter(|end| *end <= octets.len()) {
            if end > start {
                let wait = waits.iter().find(|(at, _)| *at == end).map(|(_, i)| *i);
                pieces.push((octets[start..end].to_vec(), wait));
            }
            start = end;
        }
        pieces
    }

    /// Whether each request is HEAD, as the client knows.
    #[must_use]
    pub fn heads(&self) -> Vec<bool> {
        let line = |m: &Message| m.head.iter().any(|line| line.starts_with(b"HEAD "));
        self.messages.iter().map(line).collect()
    }

    /// Runs with one thing less, the largest first.
    #[must_use]
    pub fn smaller(&self) -> Vec<Self> {
        let mut all = Vec::new();
        let mut with = |change: &dyn Fn(&mut Self)| {
            let mut run = self.clone();
            change(&mut run);
            all.push(run);
        };
        for i in 0..self.messages.len() {
            with(&|run| drop(run.messages.remove(i)));
        }
        if !self.cuts.is_empty() {
            with(&|run| run.cuts.clear());
            for i in 0..self.cuts.len() {
                with(&|run| {
                    run.cuts.remove(i);
                });
            }
        }
        if self.late {
            with(&|run| run.late = false);
        }
        for (i, message) in self.messages.iter().enumerate() {
            if message.waits {
                with(&|run| run.messages[i].waits = false);
            }
            for line in 0..message.head.len() {
                with(&|run| drop(run.messages[i].head.remove(line)));
            }
            for part in 0..message.body.len() {
                with(&|run| drop(run.messages[i].body.remove(part)));
            }
        }
        all
    }
}

impl fmt::Display for Run {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (piece, wait) in self.pieces() {
            writeln!(f, "    > {}", piece.escape_ascii())?;
            if wait.is_some() {
                writeln!(f, "    (waits for an answer)")?;
            }
        }
        let end = if self.stays {
            "waits for the close"
        } else {
            "ends"
        };
        writeln!(
            f,
            "    ({end}{})",
            if self.late { ", late answers" } else { "" }
        )
    }
}

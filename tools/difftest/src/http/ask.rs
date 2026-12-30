//! What an application asks of a client, and what it gets back.

use std::fmt;

use super::draw;
use super::reply::Reply;
use super::seen::{FIELD, Fields, Line, Seen};
use crate::dst::plan::Rng;

/// The authority that every request is for.
pub const AUTHORITY: &str = "example.test";

/// A request for a client to send.
#[derive(Clone, Debug)]
pub struct Ask {
    /// The request. A client adds the fields that delimit the content.
    pub seen: Seen,
    /// The content goes in chunks.
    pub chunked: bool,
    /// The client waits for a 100 (Continue) before the content.
    pub waits: bool,
}

/// A response as a client understood it.
#[derive(Clone, Default, PartialEq, Eq)]
pub struct Got {
    /// The code.
    pub status: u16,
    /// What the server's application says it understood.
    pub seen: Option<Seen>,
    /// The content.
    pub content: Vec<u8>,
}

impl fmt::Debug for Got {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (status, content) = (self.status, self.content.escape_ascii());
        write!(f, "{status} {content} to {:?}", self.seen)
    }
}

impl Ask {
    /// The answer that a server's application gives to it.
    #[must_use]
    pub fn reply(&self) -> Reply {
        Reply::to(&self.seen.target)
    }

    /// The field lines that a client is told to send, without Host.
    #[must_use]
    pub fn lines(&self) -> Vec<Line> {
        let fields = self.seen.fields.iter();
        let mut lines: Vec<Line> = fields.map(|(n, v)| (n.clone(), v.clone())).collect();
        if self.waits {
            lines.push((b"expect".to_vec(), b"100-continue".to_vec()));
        }
        lines
    }
}

/// The value of the field that says what the server understood.
#[must_use]
pub fn said(lines: &[Line]) -> Option<Seen> {
    let (_, text) = lines
        .iter()
        .find(|(name, _)| name.eq_ignore_ascii_case(FIELD.as_bytes()))?;
    Seen::read(std::str::from_utf8(text).ok()?)
}

/// The requests of a seed.
#[must_use]
pub fn draw(seed: u64) -> Vec<Ask> {
    let mut rng = Rng::new(seed);
    (0..rng.range(1, 5)).map(|_| ask(&mut rng)).collect()
}

fn ask(rng: &mut Rng) -> Ask {
    let method = rng.pick(&[
        "GET", "GET", "HEAD", "POST", "POST", "PUT", "DELETE", "REPORT",
    ]);
    let target = if rng.chance(70) {
        draw::reply(rng)
    } else {
        draw::path(rng)
    };
    let mut fields = Fields::new();
    for _ in 0..rng.pick(&[0, 1, 3]) {
        let name = rng.pick(&["x-a", "x-b", "x!#$%&'*+.^`|~", "q"]);
        fields.insert(name.into(), draw::value(rng));
    }
    let has_content = matches!(method, "POST" | "PUT" | "REPORT") && rng.chance(90);
    let content = if has_content {
        let most = rng.pick(&[1, 30, 600]);
        draw::content(rng, 1, most)
    } else {
        Vec::new()
    };
    Ask {
        seen: Seen {
            method: method.into(),
            target,
            version: b"1.1".to_vec(),
            authority: AUTHORITY.into(),
            content,
            fields,
            trailers: Fields::new(),
        },
        chunked: has_content && rng.chance(50),
        waits: has_content && rng.chance(20),
    }
}

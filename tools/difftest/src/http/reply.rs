//! What every server's application answers. A target `/r/STATUS/FRAMING/LENGTH`
//! chooses it, and any other gets [`Reply::DEFAULT`].

/// How the content of a response is delimited.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Framing {
    /// By Content-Length.
    Length,
    /// By the chunked coding, or by the close for HTTP/1.0.
    Chunked,
    /// By the end of the connection.
    Close,
}

/// A response.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Reply {
    /// The code.
    pub status: u16,
    /// How the content is delimited.
    pub framing: Framing,
    /// How many octets of content there are.
    pub length: usize,
}

impl Reply {
    /// The answer to a target that asks for nothing.
    pub const DEFAULT: Self = Self {
        status: 200,
        framing: Framing::Length,
        length: 3,
    };

    /// The answer that `target` asks for.
    #[must_use]
    pub fn to(target: &[u8]) -> Self {
        Self::asked(target).unwrap_or(Self::DEFAULT)
    }

    fn asked(target: &[u8]) -> Option<Self> {
        let mut parts = std::str::from_utf8(target)
            .ok()?
            .strip_prefix("/r/")?
            .split('/');
        let reply = Self {
            status: parts.next()?.parse().ok()?,
            framing: match parts.next()? {
                "length" => Framing::Length,
                "chunked" => Framing::Chunked,
                "close" => Framing::Close,
                _ => return None,
            },
            length: parts.next()?.parse().ok()?,
        };
        Some(reply)
    }

    /// The target that asks for this answer.
    #[must_use]
    pub fn target(&self) -> Vec<u8> {
        let framing = match self.framing {
            Framing::Length => "length",
            Framing::Chunked => "chunked",
            Framing::Close => "close",
        };
        format!("/r/{}/{framing}/{}", self.status, self.length).into_bytes()
    }

    /// Whether the code allows no content (RFC 9110 6.4.1).
    #[must_use]
    pub const fn empty(&self) -> bool {
        matches!(self.status, 204 | 304)
    }

    /// The content that a client gets.
    #[must_use]
    pub fn content(&self, head: bool) -> Vec<u8> {
        let length = if head || self.empty() { 0 } else { self.length };
        (b'a'..=b'z').cycle().take(length).collect()
    }
}

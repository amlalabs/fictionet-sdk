//! The small grammars of RFC 9110 and RFC 3986 that the judge needs.

/// A request target (RFC 9112 3.2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Target {
    /// The origin form or `*`.
    Path,
    /// The absolute form, with the authority it names.
    Absolute(Vec<u8>),
    /// It has none of the forms that its method takes.
    Invalid,
    /// An http or https URI without a host.
    NoHost,
    /// An http or https URI with a user's name.
    Userinfo,
}

impl Target {
    /// Reads the target of a request with `method`, which is not CONNECT.
    #[must_use]
    pub fn read(method: &[u8], target: &[u8]) -> Self {
        if target == b"*" && method == b"OPTIONS" {
            return Self::Path;
        }
        if target.starts_with(b"/") {
            return if path_and_query(target) {
                Self::Path
            } else {
                Self::Invalid
            };
        }
        let lower = target.to_ascii_lowercase();
        let Some(scheme) = [&b"http://"[..], b"https://"]
            .into_iter()
            .find(|scheme| lower.starts_with(scheme))
        else {
            return Self::Invalid;
        };
        let rest = &target[scheme.len()..];
        let end = rest.iter().position(|b| matches!(b, b'/' | b'?' | b'#'));
        let (authority, path) = rest.split_at(end.unwrap_or(rest.len()));
        if authority.contains(&b'@') {
            return Self::Userinfo;
        }
        if authority.is_empty() || authority.starts_with(b":") {
            return Self::NoHost;
        }
        if host_and_port(authority) && path_and_query(path) {
            Self::Absolute(authority.to_vec())
        } else {
            Self::Invalid
        }
    }
}

/// The authority in the target of a request, if it has one.
#[must_use]
pub fn authority(target: &[u8]) -> Vec<u8> {
    match Target::read(b"", target) {
        Target::Absolute(authority) => authority,
        _ => Vec::new(),
    }
}

const fn unreserved(b: u8) -> bool {
    b.is_ascii_alphanumeric() || matches!(b, b'-' | b'.' | b'_' | b'~')
}

const fn sub_delimiter(b: u8) -> bool {
    matches!(
        b,
        b'!' | b'$' | b'&' | b'\'' | b'(' | b')' | b'*' | b'+' | b',' | b';' | b'='
    )
}

/// Whether every octet is `allowed` or part of a percent-encoded octet.
fn encoded(octets: &[u8], allowed: impl Fn(u8) -> bool) -> bool {
    let mut rest = octets;
    while let Some((first, tail)) = rest.split_first() {
        rest = match (first, tail) {
            (b'%', [a, b, tail @ ..]) if a.is_ascii_hexdigit() && b.is_ascii_hexdigit() => tail,
            (b, tail) if allowed(*b) => tail,
            _ => return false,
        };
    }
    true
}

fn path_and_query(octets: &[u8]) -> bool {
    // The first "?" starts the query, which may have more of them.
    encoded(octets, |b| {
        unreserved(b) || sub_delimiter(b) || matches!(b, b':' | b'@' | b'/' | b'?')
    })
}

/// `uri-host [ ":" port ]` (RFC 9110 7.2).
#[must_use]
pub fn host_and_port(octets: &[u8]) -> bool {
    let (host, port) = if octets.starts_with(b"[") {
        let end = octets.iter().position(|b| *b == b']');
        octets.split_at(end.map_or(octets.len(), |end| end + 1))
    } else {
        let end = octets.iter().position(|b| *b == b':');
        octets.split_at(end.unwrap_or(octets.len()))
    };
    let host_is_right = if let Some(literal) = host.strip_prefix(b"[") {
        let address = literal
            .strip_suffix(b"]")
            .and_then(|a| std::str::from_utf8(a).ok());
        address.is_some_and(|a| a.parse::<std::net::Ipv6Addr>().is_ok())
    } else {
        encoded(host, |b| unreserved(b) || sub_delimiter(b))
    };
    let port_is_right = match port.split_first() {
        None => true,
        Some((colon, digits)) => *colon == b':' && digits.iter().all(u8::is_ascii_digit),
    };
    host_is_right && port_is_right
}

/// `token` (RFC 9110 5.6.2).
#[must_use]
pub fn token(octets: &[u8]) -> bool {
    let tchar = |b: &u8| b.is_ascii_alphanumeric() || b"!#$%&'*+-.^_`|~".contains(b);
    !octets.is_empty() && octets.iter().all(tchar)
}

/// `chunk-ext` (RFC 9112 7.1.1).
#[must_use]
pub fn chunk_extensions(octets: &[u8]) -> bool {
    let mut rest = octets;
    while !rest.is_empty() {
        let Some(after) = blank(rest).strip_prefix(b";") else {
            return false;
        };
        let (name, after) = word(blank(after));
        if !token(name) {
            return false;
        }
        rest = after;
        let Some(after) = blank(after).strip_prefix(b"=") else {
            continue;
        };
        let after = blank(after);
        let end = if after.starts_with(b"\"") {
            quoted(after)
        } else {
            Some(word(after).0.len()).filter(|length| *length > 0)
        };
        let Some(end) = end else {
            return false;
        };
        rest = &after[end..];
    }
    true
}

/// `octets` after the whitespace they start with.
fn blank(octets: &[u8]) -> &[u8] {
    let space = octets.iter().take_while(|b| matches!(b, b' ' | b'\t'));
    &octets[space.count()..]
}

/// The characters of a token that `octets` start with, and the rest.
fn word(octets: &[u8]) -> (&[u8], &[u8]) {
    let length = octets.iter().take_while(|b| token(&[**b])).count();
    octets.split_at(length)
}

/// The length of the quoted string that `octets` start with.
fn quoted(octets: &[u8]) -> Option<usize> {
    let mut at = 1;
    loop {
        match octets.get(at)? {
            b'"' => return Some(at + 1),
            b'\\' => at += 2,
            b if b.is_ascii_control() && *b != b'\t' => return None,
            _ => at += 1,
        }
    }
}

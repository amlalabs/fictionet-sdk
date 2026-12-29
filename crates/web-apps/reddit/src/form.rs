//! What a request carries: the fields of its path and of its body.

use alloc::borrow::ToOwned;
use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

/// The fields of a form, or of the query of a path.
#[derive(Clone, Debug, Default)]
pub struct Form(pub(crate) BTreeMap<String, String>);

impl Form {
    /// Reads `name=value&name=value`.
    pub(crate) fn read(text: &str) -> Self {
        let pairs = text.split('&').filter(|pair| !pair.is_empty());
        let fields = pairs.map(|pair| {
            let (name, value) = pair.split_once('=').unwrap_or((pair, ""));
            let decode = |text: &str| decode(&text.replace('+', " "));
            (decode(name), decode(value))
        });
        Self(fields.collect())
    }

    /// The field `name`. One left out is as good as an empty one.
    pub(crate) fn get(&self, name: &str) -> &str {
        self.0.get(name).map_or("", |value| value.trim())
    }

    /// The field `name`, unless it is left out or empty.
    pub(crate) fn given(&self, name: &str) -> Option<&str> {
        Some(self.get(name)).filter(|value| !value.is_empty())
    }

    /// Whether the field `name` says yes, as a box that is ticked does.
    pub(crate) fn yes(&self, name: &str) -> bool {
        matches!(self.get(name), "true" | "True" | "1" | "on")
    }

    /// The field `name` for a text in Markdown, where the spaces before the first line
    /// mean something.
    pub(crate) fn text(&self, name: &str) -> &str {
        let text = self.0.get(name).map_or("", |value| value.trim_end());
        text.trim_start_matches(['\r', '\n'])
    }
}

/// The fields and the file of the form `body`, when it is one of the kind that
/// has files: `multipart/form-data`. There is no file when none was chosen.
pub fn multipart(body: &[u8]) -> Option<(Form, &[u8])> {
    let (boundary, _) = cut(body, b"\r\n").filter(|_| body.starts_with(b"--"))?;
    let end = [b"\r\n", boundary].concat();
    let (mut form, mut file) = (Form::default(), &body[..0]);
    let mut rest = &body[boundary.len()..];
    // The last boundary has two dashes after it.
    while let Some(part) = rest.strip_prefix(b"\r\n") {
        let (part, after) = cut(part, &end)?;
        let (head, content) = cut(part, b"\r\n\r\n")?;
        let head = String::from_utf8_lossy(head);
        let (_, name) = head.split_once(" name=\"")?;
        let (name, _) = name.split_once('"')?;
        if head.contains(" filename=\"") {
            file = content;
        } else {
            let text = String::from_utf8_lossy(content).into_owned();
            form.0.insert(name.to_owned(), text);
        }
        rest = after;
    }
    Some((form, file))
}

/// What `octets` has before the first `mark`, and after it.
fn cut<'a>(octets: &'a [u8], mark: &[u8]) -> Option<(&'a [u8], &'a [u8])> {
    let mut places = octets.windows(mark.len());
    let place = places.position(|octets| octets == mark)?;
    Some((&octets[..place], &octets[place + mark.len()..]))
}

/// `text` with each `%41` as the octet it stands for.
pub fn decode(text: &str) -> String {
    let mut octets = Vec::new();
    let mut rest = text.as_bytes();
    while let [first, tail @ ..] = rest {
        let escaped = tail.get(..2).filter(|_| *first == b'%');
        let escaped = escaped.and_then(|hex| {
            let digit = |octet: u8| char::from(octet).to_digit(16);
            u8::try_from(digit(hex[0])? * 16 + digit(hex[1])?).ok()
        });
        octets.push(escaped.unwrap_or(*first));
        rest = if escaped.is_some() { &tail[2..] } else { tail };
    }
    String::from_utf8_lossy(&octets).into_owned()
}

/// The hexadecimal digit of `value`, which is at most 15.
fn digit(value: u8) -> char {
    char::from(b"0123456789ABCDEF"[usize::from(value)])
}

/// `text` for one part of a path or a query.
pub fn encode(text: &str) -> String {
    let mut encoded = String::new();
    for octet in text.bytes() {
        if octet.is_ascii_alphanumeric() || b"-_.~".contains(&octet) {
            encoded.push(octet.into());
        } else {
            encoded.extend(['%', digit(octet >> 4), digit(octet & 15)]);
        }
    }
    encoded
}

/// What a request asks for.
#[derive(Clone, Debug)]
pub struct Url {
    /// The parts of the path between its slashes.
    pub(crate) path: Vec<String>,
    pub(crate) query: Form,
}

impl Url {
    pub(crate) fn read(target: &str) -> Self {
        let target = target.split_once('#').map_or(target, |(target, _)| target);
        let (path, query) = target.split_once('?').unwrap_or((target, ""));
        let parts = path.split('/');
        Self {
            path: parts.filter(|part| !part.is_empty()).map(decode).collect(),
            query: Form::read(query),
        }
    }

    pub(crate) fn parts(&self) -> Vec<&str> {
        self.path.iter().map(String::as_str).collect()
    }
}

impl Url {
    /// Whether the path ends in `.json`, which asks for what a program reads.
    /// Takes that off.
    pub(crate) fn take_json(&mut self) -> bool {
        let last = self.path.last_mut();
        let Some((last, bare)) = last.and_then(|last| {
            let bare = last.strip_suffix(".json")?.to_owned();
            Some((last, bare))
        }) else {
            return false;
        };
        *last = bare;
        if last.is_empty() {
            self.path.pop();
        }
        true
    }

    /// The path, to say what is not there.
    pub(crate) fn shown(&self) -> String {
        format!("/{}", self.path.join("/"))
    }
}

/// The path that the field `name` of `form` says to go to next. Only a path of
/// this site will do.
pub fn next<'a>(form: &'a Form, name: &str) -> Option<&'a str> {
    let path = form.get(name);
    let good = path.starts_with('/')
        && !path.starts_with("//")
        && path.len() < 2_000
        && path.bytes().all(|o| o.is_ascii_graphic() && o != b'\\');
    good.then_some(path)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_text_is_decoded_as_a_form_encodes_it() {
        let form = Form::read("title=a+b%26c%C3%A9&text=100%&empty=&alone&%zz=1%4");
        assert_eq!(form.get("title"), "a b&c\u{e9}");
        assert_eq!(form.get("text"), "100%");
        assert_eq!(form.get("%zz"), "1%4");
        assert_eq!((form.get("empty"), form.get("alone")), ("", ""));
    }
}

//! How RFC 9112 and RFC 9110 let a server read a request: the judge's own
//! reader. It is written from the RFC text, and shares no code with the
//! engine or its rules.
//!
//! Where the RFC leaves a server a choice, the reader asks [`Choices`], and
//! [`readings`] runs it once for each way to choose. So a request has as many
//! readings as there are things that a server may do with it.

use super::passage::{self as rfc, Passage};
use super::seen::{Fields, Line, Seen, add};
use super::uri::{self, Target};

/// What a server does with a request.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Act {
    /// It hands the request to its application.
    Serve(Seen),
    /// It answers with one of these codes itself. None are listed where any
    /// code of an error will do.
    Refuse(&'static [u16]),
    /// It sends nothing.
    Nothing,
}

/// What happens to the connection after the answer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum After {
    /// The next request is read.
    Persists,
    /// The server may close.
    MayClose(Passage),
    /// The server closes.
    Closes(Passage),
}

/// One thing that a server may do with a request.
#[derive(Clone, Debug)]
pub struct Reading {
    /// What it does.
    pub act: Act,
    /// The passage that it follows in this.
    pub why: Passage,
    /// The choices that it made on the way.
    pub choices: Vec<(Passage, bool)>,
    /// The connection after the answer.
    pub after: After,
    /// Where the next request starts, if the server can know.
    pub next: Option<usize>,
    /// The method is HEAD.
    pub head: bool,
    /// The request is of HTTP/1.0.
    pub old: bool,
    /// The client is owed a 100 (Continue) unless content came first.
    pub expects: bool,
}

/// Any code of an error.
const ANY: &[u16] = &[];

/// The answers to the RFC's questions, one way to choose at a time.
#[derive(Default)]
struct Choices {
    path: Vec<bool>,
    asked: Vec<(Passage, bool)>,
}

impl Choices {
    /// Whether the server does what `passage` allows it to. It does the same
    /// throughout a request.
    fn may(&mut self, passage: Passage) -> bool {
        if let Some((_, taken)) = self.asked.iter().find(|(p, _)| *p == passage) {
            return *taken;
        }
        let at = self.asked.len();
        if at == self.path.len() {
            self.path.push(true);
        }
        self.asked.push((passage, self.path[at]));
        self.path[at]
    }

    /// The next way to choose, if there is one.
    fn next(mut self) -> Option<Self> {
        while self.path.last() == Some(&false) {
            self.path.pop();
        }
        *self.path.last_mut()? = false;
        Some(Self {
            path: self.path,
            asked: Vec::new(),
        })
    }
}

/// Everything that a server may do with the request that `octets` start
/// with. The stream ends after `octets`.
#[must_use]
pub fn readings(octets: &[u8]) -> Vec<Reading> {
    let mut all = Vec::new();
    let mut choices = Some(Choices::default());
    while let Some(now) = choices {
        let mut reader = Reader {
            octets,
            at: 0,
            choices: now,
            why: rfc::READING,
            after: After::Persists,
            head: false,
            old: false,
            expects: false,
        };
        let reading = reader.request().unwrap_or_else(|refused| *refused);
        all.push(reading);
        choices = reader.choices.next();
    }
    all
}

/// A reading that ended early.
type Stop = Box<Reading>;

/// How the content is delimited.
enum Length {
    Fixed(u64),
    Chunked,
}

struct Reader<'a> {
    octets: &'a [u8],
    at: usize,
    choices: Choices,
    why: Passage,
    after: After,
    head: bool,
    old: bool,
    expects: bool,
}

impl Reader<'_> {
    fn reading(&self, act: Act, why: Passage, next: Option<usize>) -> Reading {
        Reading {
            act,
            why,
            choices: self.choices.asked.clone(),
            after: self.after,
            next,
            head: self.head,
            old: self.old,
            expects: self.expects,
        }
    }

    /// Whether the header section has its end.
    fn head_ends(&self) -> bool {
        let mut head = self.octets;
        while let Some(rest) = head.strip_prefix(b"\r\n") {
            head = rest;
        }
        let ends = |end: &[u8]| head.windows(end.len()).any(|octets| octets == end);
        ends(b"\n\r\n") || ends(b"\n\n")
    }

    fn refuse<T>(&mut self, why: Passage, codes: &'static [u16]) -> Result<T, Stop> {
        if !self.head_ends() {
            self.after = After::MayClose(rfc::SHORT_BODY);
            if !self.choices.may(rfc::INCOMPLETE) {
                return Err(Box::new(self.reading(Act::Nothing, rfc::INCOMPLETE, None)));
            }
        }
        Err(Box::new(self.reading(Act::Refuse(codes), why, None)))
    }

    /// Refuses a request that was read to its end, so that the next one can
    /// be found.
    fn refuse_whole<T>(&self, why: Passage, codes: &'static [u16]) -> Result<T, Stop> {
        let next = Some(self.at);
        Err(Box::new(self.reading(Act::Refuse(codes), why, next)))
    }

    /// The stream ended inside the request.
    fn incomplete<T>(&mut self) -> Result<T, Stop> {
        self.after = After::MayClose(rfc::SHORT_BODY);
        if self.choices.may(rfc::INCOMPLETE) {
            return self.refuse(rfc::INCOMPLETE, ANY);
        }
        Err(Box::new(self.reading(Act::Nothing, rfc::SHORT_BODY, None)))
    }

    fn rest(&self) -> &[u8] {
        &self.octets[self.at..]
    }

    /// The octets up to the next LF, without it.
    fn until_lf(&mut self) -> Result<Vec<u8>, Stop> {
        let Some(end) = self.rest().iter().position(|b| *b == b'\n') else {
            return self.incomplete();
        };
        let line = self.rest()[..end].to_vec();
        self.at += end + 1;
        Ok(line)
    }

    /// The next line of the start-line or a field section.
    fn line(&mut self) -> Result<Vec<u8>, Stop> {
        let mut line = self.until_lf()?;
        if line.pop_if(|last| *last == b'\r').is_none() && !self.choices.may(rfc::BARE_LF) {
            return self.refuse(rfc::GRAMMAR, &[400]);
        }
        Ok(line)
    }

    fn request(&mut self) -> Result<Reading, Stop> {
        let line = self.first_line()?;
        let mut seen = self.request_line(&line)?;
        let target = self.target(&seen.method, &seen.target)?;
        let lines = self.fields(true)?;
        self.persistence(&lines);
        let length = self.length(&lines)?;
        self.expects = !self.old
            && !matches!(length, Length::Fixed(0))
            && members(&lines, b"expect").contains(&b"100-continue".to_vec());
        let (content, trailers) = match length {
            Length::Fixed(length) => (self.octets_of(length)?, Vec::new()),
            Length::Chunked => self.chunks()?,
        };
        seen.authority = self.authority(&lines, target)?;
        self.willing(&seen.method, &lines)?;
        let joined = |lines: &[Line]| {
            let mut all = Fields::new();
            for (name, value) in lines.iter().filter(|(name, _)| name != b"host") {
                add(&mut all, name, value);
            }
            all
        };
        seen.content = content;
        seen.fields = joined(&lines);
        seen.trailers = joined(&trailers);
        Ok(self.reading(Act::Serve(seen), self.why, Some(self.at)))
    }

    /// The request line, after the empty lines before it.
    fn first_line(&mut self) -> Result<Vec<u8>, Stop> {
        let mut empty = 0;
        loop {
            if self.rest().is_empty() {
                return Err(Box::new(self.reading(Act::Nothing, self.why, None)));
            }
            let line = self.line()?;
            if !line.is_empty() {
                return Ok(line);
            }
            empty += 1;
            self.why = rfc::EMPTY_LINE;
            // "At least one": more than one is the server's choice.
            if empty > 1 && !self.choices.may(rfc::EMPTY_LINE) {
                return self.refuse(rfc::GRAMMAR, &[400]);
            }
        }
    }

    /// The method, the target and the version of the request.
    fn request_line(&mut self, line: &[u8]) -> Result<Seen, Stop> {
        const INVALID: &[u16] = &[400, 301];
        let space = |b: &u8| matches!(b, b' ' | b'\t' | 0x0b | 0x0c | b'\r');
        let mut words: Vec<&[u8]> = line.split(|b| *b == b' ').collect();
        let strict =
            words.len() == 3 && words.iter().all(|w| !w.is_empty() && !w.iter().any(space));
        if !strict {
            words = line.split(space).filter(|w| !w.is_empty()).collect();
            if words.len() != 3 || !self.choices.may(rfc::LINE_SPACE) {
                return self.refuse(rfc::REQUEST_LINE, INVALID);
            }
        }
        let [method, target, version] = words[..] else {
            return self.refuse(rfc::REQUEST_LINE, INVALID);
        };
        self.head = method == b"HEAD";
        let digits = version.strip_prefix(b"HTTP/").unwrap_or_default();
        let [major @ b'0'..=b'9', b'.', minor @ b'0'..=b'9'] = *digits else {
            return self.refuse(rfc::REQUEST_LINE, INVALID);
        };
        if !uri::token(method) {
            return self.refuse(rfc::REQUEST_LINE, INVALID);
        }
        if major != b'1' && self.choices.may(rfc::MAJOR) {
            return self.refuse(rfc::MAJOR, ANY);
        }
        if major == b'1' && minor > b'1' {
            self.why = rfc::LATER_MINOR;
        }
        self.old = major < b'1' || (major, minor) == (b'1', b'0');
        Ok(Seen {
            method: method.to_vec(),
            target: target.to_vec(),
            version: digits.to_vec(),
            ..Seen::default()
        })
    }

    fn target(&mut self, method: &[u8], target: &[u8]) -> Result<Target, Stop> {
        let target = Target::read(method, target);
        match &target {
            Target::Invalid => self.refuse(rfc::REQUEST_LINE, &[400, 301]),
            Target::NoHost => self.refuse(rfc::EMPTY_HOST, ANY),
            Target::Userinfo => self.refuse(rfc::USERINFO, ANY),
            Target::Path | Target::Absolute(_) => Ok(target),
        }
    }

    /// A field section: the names in lower case, and the values.
    fn fields(&mut self, header: bool) -> Result<Vec<Line>, Stop> {
        let mut all: Vec<Line> = Vec::new();
        loop {
            let line = self.line()?;
            if line.is_empty() {
                return Ok(all);
            }
            if matches!(line[0], b' ' | b'\t') {
                let value = self.value(&line)?;
                match all.last_mut() {
                    None if self.choices.may(rfc::LEADING_SPACE) => {}
                    None => return self.refuse(rfc::LEADING_SPACE, ANY),
                    Some((_, folded)) if self.choices.may(rfc::OBS_FOLD) => {
                        folded.push(b' ');
                        folded.extend_from_slice(&value);
                        *folded = trimmed(folded).to_vec();
                    }
                    Some(_) => return self.refuse(rfc::OBS_FOLD, &[400]),
                }
                continue;
            }
            let Some(colon) = line.iter().position(|b| *b == b':') else {
                return self.refuse(rfc::GRAMMAR, &[400]);
            };
            let (name, value) = (&line[..colon], &line[colon + 1..]);
            if header && matches!(name.last(), Some(b' ' | b'\t')) {
                return self.refuse(rfc::COLON_SPACE, &[400]);
            }
            if !uri::token(name) {
                return self.refuse(rfc::GRAMMAR, &[400]);
            }
            let value = self.value(value)?;
            all.push((name.to_ascii_lowercase(), value));
        }
    }

    /// A field value without the whitespace around it.
    fn value(&mut self, raw: &[u8]) -> Result<Vec<u8>, Stop> {
        let mut value = raw.to_vec();
        if value.iter().any(|b| matches!(b, b'\r' | 0)) {
            if !self.choices.may(rfc::FIELD_NUL) {
                return self.refuse(rfc::FIELD_NUL, ANY);
            }
            for octet in value.iter_mut().filter(|b| matches!(b, b'\r' | 0)) {
                *octet = b' ';
            }
        }
        let control = |b: &u8| b.is_ascii_control() && *b != b'\t';
        if value.iter().any(control) && !self.choices.may(rfc::FIELD_CONTROL) {
            return self.refuse(rfc::FIELD_CONTROL, ANY);
        }
        Ok(trimmed(&value).to_vec())
    }

    fn persistence(&mut self, lines: &[Line]) {
        let options = members(lines, b"connection");
        let has = |option: &[u8]| options.iter().any(|o| o == option);
        self.after = if has(b"close") {
            After::Closes(rfc::CLOSE)
        } else if !self.old {
            After::Persists
        } else if has(b"keep-alive") {
            After::MayClose(rfc::KEEP_ALIVE)
        } else {
            After::Closes(rfc::OLD_CLOSE)
        };
    }

    /// RFC 9112 6.3, for a request.
    fn length(&mut self, lines: &[Line]) -> Result<Length, Stop> {
        let has = |name: &[u8]| lines.iter().any(|(n, _)| n == name);
        if !has(b"transfer-encoding") {
            return if has(b"content-length") {
                self.content_length(lines)
            } else {
                Ok(Length::Fixed(0))
            };
        }
        if self.old {
            self.after = After::Closes(rfc::OLD_CODING);
            if !self.choices.may(rfc::OLD_CODING) {
                return self.refuse(rfc::OLD_CODING, ANY);
            }
        }
        if has(b"content-length") {
            self.after = After::Closes(rfc::BOTH_CLOSE);
            if !self.choices.may(rfc::BOTH_FRAMINGS) {
                return self.refuse(rfc::BOTH_FRAMINGS, ANY);
            }
        }
        let codings = members(lines, b"transfer-encoding");
        let last = codings.last().map_or(&b""[..], |coding| coding);
        let name = last.split(|b| *b == b';').next().unwrap_or_default();
        if trimmed(name) != b"chunked" {
            self.after = After::Closes(rfc::NOT_LAST);
            return self.refuse(rfc::NOT_LAST, &[400, 501]);
        }
        if name.len() != last.len() {
            return self.refuse(rfc::CHUNKED_PARAMETERS, &[400, 501]);
        }
        let coding = |(name, value): &&Line| name == b"transfer-encoding" && *value != last;
        if lines.iter().any(|line| coding(&line)) {
            self.why = rfc::EMPTY_MEMBERS;
        }
        if codings.len() > 1 {
            // No sender may apply chunked twice, so 400 fits too. A server that
            // takes off the last one only hands over chunks as content.
            let twice = codings.iter().all(|coding| coding == b"chunked");
            if !twice {
                return self.refuse(rfc::CODING, &[501]);
            }
            if !self.choices.may(rfc::LAST_CHUNKED) {
                return self.refuse(rfc::CODING, &[400, 501]);
            }
        }
        if !self.choices.may(rfc::NO_LENGTH) {
            return self.refuse(rfc::NO_LENGTH, &[411]);
        }
        Ok(Length::Chunked)
    }

    fn content_length(&mut self, lines: &[Line]) -> Result<Length, Stop> {
        let values = members(lines, b"content-length");
        let valid = |v: &Vec<u8>| v.iter().all(u8::is_ascii_digit);
        let Some(first) = values
            .first()
            .filter(|first| values.iter().all(valid) && values.iter().all(|value| value == *first))
        else {
            self.after = After::Closes(rfc::BAD_LENGTH);
            return self.refuse(rfc::BAD_LENGTH, &[400]);
        };
        let single = |(name, value): &Line| name != b"content-length" || value == first;
        let list = values.len() > 1 || !lines.iter().all(single);
        if list && !self.choices.may(rfc::SAME_LENGTH) {
            return self.refuse(rfc::SAME_LENGTH, &[400]);
        }
        let number = first.iter().fold(0u64, |number, digit| {
            number
                .saturating_mul(10)
                .saturating_add(u64::from(digit - b'0'))
        });
        Ok(Length::Fixed(number))
    }

    fn octets_of(&mut self, length: u64) -> Result<Vec<u8>, Stop> {
        if (self.rest().len() as u64) < length {
            return self.incomplete();
        }
        let content = self.rest()[..length as usize].to_vec();
        self.at += content.len();
        Ok(content)
    }

    /// The content and the trailer fields of a chunked body.
    fn chunks(&mut self) -> Result<(Vec<u8>, Vec<Line>), Stop> {
        let mut content = Vec::new();
        loop {
            let size = self.chunk_size()?;
            if size == 0 {
                return Ok((content, self.fields(false)?));
            }
            content.extend(self.octets_of(size)?);
            let end = &self.rest()[..self.rest().len().min(2)];
            if !b"\r\n".starts_with(end) {
                return self.refuse(rfc::GRAMMAR, &[400]);
            }
            self.octets_of(2)?;
        }
    }

    /// The line before a chunk. RFC 9112 2.2 lets LF alone end a line of the
    /// start-line and the fields only, so here it breaks the grammar.
    fn chunk_size(&mut self) -> Result<u64, Stop> {
        let mut line = self.until_lf()?;
        if line.pop_if(|last| *last == b'\r').is_none() {
            return self.refuse(rfc::GRAMMAR, &[400]);
        }
        if line.contains(&b'\r') {
            if !self.choices.may(rfc::BARE_CR) {
                return self.refuse(rfc::BARE_CR, ANY);
            }
            line.iter_mut()
                .filter(|b| **b == b'\r')
                .for_each(|b| *b = b' ');
        }
        let digits = line.iter().take_while(|b| b.is_ascii_hexdigit()).count();
        let (size, extensions) = line.split_at(digits);
        if digits == 0 || !uri::chunk_extensions(extensions) {
            return self.refuse(rfc::GRAMMAR, &[400]);
        }
        if extensions.iter().any(|b| matches!(b, b' ' | b'\t')) {
            self.why = rfc::BAD_SPACE;
        }
        Ok(size.iter().fold(0u64, |size, digit| {
            let digit = char::from(*digit).to_digit(16).unwrap_or(0);
            size.saturating_mul(16).saturating_add(u64::from(digit))
        }))
    }

    /// The authority that the request is for.
    fn authority(&mut self, lines: &[Line], target: Target) -> Result<Vec<u8>, Stop> {
        let mut hosts = lines.iter().filter(|(name, _)| name == b"host");
        let host = hosts.next();
        if hosts.next().is_some() || (!self.old && host.is_none()) {
            return self.refuse_whole(rfc::HOST, &[400]);
        }
        let host = host.map_or(&b""[..], |(_, value)| value);
        let absolute = matches!(target, Target::Absolute(_));
        let fine = uri::host_and_port(host) || (absolute && self.choices.may(rfc::ABSOLUTE_HOST));
        if !fine {
            return self.refuse_whole(rfc::HOST, &[400]);
        }
        if let Target::Absolute(authority) = target {
            return Ok(authority);
        }
        if host.is_empty() && !self.choices.may(rfc::NO_AUTHORITY) {
            return self.refuse_whole(rfc::NO_AUTHORITY, ANY);
        }
        Ok(host.to_vec())
    }

    /// What a server may refuse of a request that is right.
    fn willing(&mut self, method: &[u8], lines: &[Line]) -> Result<(), Stop> {
        const KNOWN: [&[u8]; 7] = [
            b"GET", b"HEAD", b"POST", b"PUT", b"DELETE", b"OPTIONS", b"PATCH",
        ];
        if !KNOWN.contains(&method) && !self.choices.may(rfc::METHOD) {
            return self.refuse_whole(rfc::METHOD, &[501, 405]);
        }
        let unknown = |expectation: &Vec<u8>| expectation != b"100-continue";
        if members(lines, b"expect").iter().any(unknown) && !self.choices.may(rfc::EXPECTATION) {
            return self.refuse_whole(rfc::EXPECTATION, &[417]);
        }
        Ok(())
    }
}

/// `octets` without the whitespace around them.
#[must_use]
pub fn trimmed(octets: &[u8]) -> &[u8] {
    let space = |b: &u8| matches!(b, b' ' | b'\t');
    let start = octets.iter().take_while(|b| space(b)).count();
    let octets = &octets[start..];
    let end = octets.iter().rev().take_while(|b| space(b)).count();
    &octets[..octets.len() - end]
}

/// The members of a list-based field in lower case, without the empty ones
/// (RFC 9110 5.6.1.2).
#[must_use]
pub fn members(lines: &[Line], name: &[u8]) -> Vec<Vec<u8>> {
    let values = lines.iter().filter(|(n, _)| n == name);
    values
        .flat_map(|(_, value)| value.split(|b| *b == b','))
        .map(|member| trimmed(member).to_ascii_lowercase())
        .filter(|member| !member.is_empty())
        .collect()
}

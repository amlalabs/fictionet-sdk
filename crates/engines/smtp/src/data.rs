use crate::{
    Body, Config, End, Event, Mail, Message, Phase, Service, Smtp, server::qualified_domain,
};
use alloc::vec::Vec;
use fictionet_proto_message as mime;
use fictionet_proto_smtp::decimal;

fn valid_headers(part: &mime::Message<'_>, utf8: bool) -> bool {
    if !part.headers.is_ascii() && (!utf8 || core::str::from_utf8(part.headers).is_err()) {
        return false;
    }
    for child in &part.parts {
        if !valid_headers(child, utf8) {
            return false;
        }
    }
    true
}

fn submission_headers(message: &mime::Message<'_>) -> bool {
    for field in &message.fields {
        let Ok(name) = core::str::from_utf8(field.name) else {
            return false;
        };
        let lower = name.to_ascii_lowercase();
        match lower.strip_prefix("resent-").unwrap_or(&lower) {
            "from" | "sender" | "reply-to" | "to" | "cc" | "bcc" => {}
            _ => continue,
        }
        let Ok(addresses) = mime::addresses(&field.unfolded()) else {
            return false;
        };
        for address in &addresses {
            let mailboxes = match address {
                mime::Address::Mailbox(m) => core::slice::from_ref(m),
                mime::Address::Group { members, .. } => members.as_slice(),
            };
            for m in mailboxes {
                if !qualified_domain(&m.domain) {
                    return false;
                }
            }
        }
    }
    true
}

pub fn valid(bytes: &[u8], mail: &Mail, config: &Config) -> bool {
    let limits = config.limits;
    if bytes.len() > limits.message {
        return false;
    }
    let mut header = true;
    let mut start = 0;
    let mut prev = false;
    for (i, &b) in bytes.iter().enumerate() {
        if b == 0 || prev != (b == b'\n') {
            return false;
        }
        prev = b == b'\r';
        if b == b'\n' {
            if i - start > limits.line.min(998) + 1 {
                return false;
            }
            if header {
                if i >= limits.headers {
                    return false;
                }
                if i == start + 1 {
                    header = false;
                } else if core::str::from_utf8(&bytes[start..i - 1]).is_err() {
                    return false;
                }
            }
            start = i + 1;
        }
        if b >= 128 && (header && !mail.utf8 || !header && mail.body != Some(Body::EightBit)) {
            return false;
        }
    }
    if start != bytes.len() {
        return false;
    }
    let bounds = mime::Limits {
        bytes: limits.message,
        headers: limits.headers,
        line: limits.line.min(998),
        parts: limits.parts,
        depth: limits.depth,
    };
    match mime::Message::parse(bytes, bounds) {
        Ok(part) => {
            valid_headers(&part, mail.utf8)
                && (config.service != Service::Submission || submission_headers(&part))
        }
        Err(_) => false,
    }
}

pub fn transparent(bytes: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut at_start = true;
    for &b in bytes {
        if at_start && b == b'.' {
            out.push(b);
        }
        out.push(b);
        at_start = b == b'\n';
    }
    out.extend_from_slice(b".\r\n");
    out
}

impl Smtp {
    pub(super) fn data(&mut self) {
        if self.server.recipients.is_empty() || self.server.chunked {
            self.reply(503, "5.5.1 Need recipients before DATA");
            if self.server.chunked {
                self.phase = Phase::FailedChunk;
            }
            return;
        }
        self.phase = Phase::Content;
        self.reply(354, "End with <CRLF>.<CRLF>");
    }

    pub(super) fn data_line(&mut self, line: &[u8]) {
        if line == b"." {
            self.complete_message();
            return;
        }
        if self.server.reject.is_some() {
            return;
        }
        let line = line.strip_prefix(b".").unwrap_or(line);
        if line.len() > self.config.limits.line.min(998)
            || line.len() + 2
                > self
                    .config
                    .limits
                    .message
                    .saturating_sub(self.server.bytes.len())
        {
            self.server.reject = Some(552);
            return;
        }
        self.server.bytes.extend_from_slice(line);
        self.server.bytes.extend_from_slice(b"\r\n");
    }

    pub(super) fn bdat(&mut self, arg: &str) {
        let (n, tail) = arg.split_once(' ').unwrap_or((arg, ""));
        let Ok(count) = decimal(n) else {
            self.finish(End::Protocol);
            return;
        };
        self.server.last = tail.eq_ignore_ascii_case("LAST");
        self.server.remaining = count;
        self.server.chunked = true;
        if !tail.is_empty() && !self.server.last {
            self.server.reject = Some(501);
        } else if !self.extended
            || self.server.recipients.is_empty()
            || self.phase == Phase::FailedChunk
        {
            self.server.reject = Some(503);
        } else if count
            > self
                .config
                .limits
                .message
                .saturating_sub(self.server.bytes.len()) as u64
        {
            self.server.reject = Some(552);
        }
        self.phase = Phase::Chunk;
        self.consume_chunk();
    }

    pub(super) fn consume_chunk(&mut self) {
        let count = self
            .server
            .remaining
            .min((self.input.len() - self.pos) as u64) as usize;
        if self.server.reject.is_none() {
            self.server
                .bytes
                .extend_from_slice(&self.input[self.pos..self.pos + count]);
        }
        self.pos += count;
        self.server.remaining -= count as u64;
        if self.server.remaining > 0 {
            return;
        }
        if self.server.last {
            self.complete_message();
        } else if let Some(code) = self.server.reject {
            self.reject_content(code, 1);
        } else {
            self.reply(250, "2.0.0 Chunk received");
            self.phase = Phase::Idle;
        }
    }

    fn reject_content(&mut self, code: u16, count: usize) {
        let text = match code {
            503 => "5.5.1 Bad sequence",
            501 => "5.5.2 Bad chunk syntax",
            552 => "5.3.4 Message too large",
            _ => "5.6.0 Invalid message content",
        };
        for _ in 0..count {
            self.reply(code, text);
        }
        self.finish_delivery(true);
    }

    fn complete_message(&mut self) {
        let count = if self.config.service == Service::Lmtp {
            self.server.recipients.len()
        } else {
            1
        };
        if let Some(code) = self.server.reject {
            self.reject_content(code, count);
            return;
        }
        let Some(mail) = self.server.mail.take() else {
            self.reject_content(503, 1);
            return;
        };
        if !valid(&self.server.bytes, &mail, &self.config) {
            self.reject_content(554, count);
            return;
        }
        self.server.deliveries = count;
        self.phase = Phase::Final;
        self.event = Some(Event::Message(Message {
            mail,
            recipients: core::mem::take(&mut self.server.recipients),
            bytes: core::mem::take(&mut self.server.bytes),
        }));
    }
}

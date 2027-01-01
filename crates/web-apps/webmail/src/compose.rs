//! Compose once, using the caller's date and unique bytes.
use crate::{Error, Folder, Webmail, address, store::Pending};
use alloc::{format, string::String, vec, vec::Vec};
use core::fmt::Write;
use fictionet_interface_http::{Shared, Visit};
use fictionet_proto_message::{Address, Content, Date, Draft, Part, Transfer};
use time::OffsetDateTime;

/// An attachment to a new message.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Attachment {
    /// Name to display. Never a path to open.
    pub name: String,
    /// Original binary data.
    pub bytes: Vec<u8>,
}

/// One outgoing message for a single destination.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Compose {
    /// Envelope and header destination.
    pub to: String,
    /// Plain text.
    pub subject: String,
    /// Plain text with or without CRLF line endings.
    pub text: String,
    /// Stable number of the parent in this account.
    pub reply_to: Option<u32>,
    /// Optional binary attachment.
    pub attachment: Option<Attachment>,
}

pub fn token(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        let _ = write!(s, "{b:02x}");
    }
    s
}

fn date(unix: i64) -> Result<Date, Error> {
    let dt = OffsetDateTime::from_unix_timestamp(unix).map_err(|_| Error::Message)?;
    Ok(Date {
        year: u32::try_from(dt.year()).map_err(|_| Error::Message)?,
        month: dt.month() as u8,
        day: dt.day(),
        hour: dt.hour(),
        minute: dt.minute(),
        second: dt.second(),
        offset: Some(0),
    })
}

fn body(text: &str, file: Option<Attachment>, id: &str) -> Part {
    let mut bytes = text
        .replace("\r\n", "\n")
        .replace('\r', "\n")
        .replace('\n', "\r\n")
        .into_bytes();
    if !bytes.ends_with(b"\r\n") {
        bytes.extend_from_slice(b"\r\n");
    }
    let text = Part {
        filename: None,
        content: Content::Data {
            media: "text/plain".into(),
            transfer: Transfer::QuotedPrintable,
            bytes,
        },
    };
    let Some(file) = file else { return text };
    let attachment = Part {
        filename: Some(file.name),
        content: Content::Data {
            media: "application/octet-stream".into(),
            transfer: Transfer::Base64,
            bytes: file.bytes,
        },
    };
    Part {
        filename: None,
        content: Content::Multipart {
            subtype: "mixed".into(),
            boundary: format!("mail-{id}"),
            parts: vec![text, attachment],
        },
    }
}

impl Webmail {
    /// Save a sent copy and queue the same MIME message for SMTP.
    /// The caller supplies a fresh random value per submission.
    ///
    /// # Errors
    /// Invalid message or address, unknown sender or parent, or storage limit.
    pub fn send(&mut self, sender: &str, compose: Compose, visit: Visit<'_>) -> Result<u32, Error> {
        let sender = sender.to_ascii_lowercase();
        let from = address(&sender)?;
        let recipient = address(&compose.to)?;
        let account = self.accounts.get_mut(&sender).ok_or(Error::Address)?;
        let mut references = Vec::new();
        let mut in_reply_to = Vec::new();
        if let Some(uid) = compose.reply_to {
            let parent = account.letters.get(&uid).ok_or(Error::Missing)?;
            references.clone_from(&parent.references);
            if let Some(id) = &parent.id {
                references.push(id.clone());
                in_reply_to.push(id.clone());
            }
        }
        let key = token(&visit.random);
        let draft = Draft {
            id: Some(format!("{key}@{}", from.domain)),
            from,
            date: date(visit.unix_seconds)?,
            to: vec![Address::Mailbox(recipient)],
            cc: vec![],
            reply_to: vec![],
            subject: compose.subject,
            references,
            in_reply_to,
            body: body(&compose.text, compose.attachment, &key),
        };
        let raw = Shared::from(draft.write().map_err(|_| Error::Message)?);
        let (uid, _) = account.store(raw.clone(), Folder::Sent)?;
        self.outbox.push_back(Pending {
            from: sender,
            to: compose.to,
            raw,
            forward: false,
        });
        Ok(uid)
    }
}

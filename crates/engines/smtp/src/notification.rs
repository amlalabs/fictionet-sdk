use crate::{Body, Mail, Message, Recipient, Refusal, Status};
use alloc::{
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};
use base64ct::{Base64, Encoding};
use core::fmt::Write;
use fictionet_proto_message::Date;
use fictionet_proto_smtp::{Action, Delivery, Notify, Report, Return, domain};

/// A delivery event to consider for notification. Supply one slot per
/// accepted recipient. Leave a slot empty to omit it from this report.
#[derive(Clone, Debug)]
pub struct Attempt {
    /// Delivery outcome.
    pub action: Action,
    /// Reason for this outcome.
    pub status: Status,
    /// Remote host and SMTP diagnostic if this was a relay attempt.
    pub relay: Option<(String, String)>,
}

impl Message {
    /// Build a multipart/report with a null reverse path, or
    /// None when no notification is owed. The original sender is the
    /// recipient. Choose a fresh MIME boundary and a qualified MTA name.
    /// A non-ASCII return address requires SMTPUTF8. Other return paths
    /// get a seven bit report even if the original message was international.
    ///
    /// # Errors
    /// Invalid fields, inconsistent attempts, malformed
    /// original content or a boundary collision.
    pub fn notification(
        &self,
        attempts: &[Option<Attempt>],
        host: &str,
        date: Date,
        boundary: &str,
    ) -> Result<Option<Self>, Refusal> {
        if self.mail.from.is_empty() {
            return Ok(None);
        }
        if attempts.len() != self.recipients.len()
            || !domain(host, false)
            || !host.contains('.')
            || host.starts_with('[')
        {
            return Err(Refusal::Invalid);
        }
        let (report, failed) = self.report(attempts, host);
        if report.deliveries.is_empty() {
            return Ok(None);
        }
        let to = Recipient {
            to: self.mail.from.clone(),
            ..Recipient::default()
        };
        to.write().map_err(|_| Refusal::Invalid)?;
        if date.to_string().parse::<Date>().is_err() {
            return Err(Refusal::Invalid);
        }
        let full = failed
            && self.mail.ret == Some(Return::Full)
            && (self.bytes.is_ascii() || self.mail.utf8);
        let bytes = self.report_bytes(host, date, boundary, &report, full)?;
        let mail = if to.to.is_ascii() {
            Mail::default()
        } else {
            Mail {
                utf8: true,
                body: Some(Body::EightBit),
                ..Mail::default()
            }
        };
        Ok(Some(Self {
            mail,
            recipients: vec![to],
            bytes,
        }))
    }

    fn report(&self, attempts: &[Option<Attempt>], host: &str) -> (Report, bool) {
        let mut report = Report {
            envid: self.mail.envid.clone(),
            reporting_mta: format!("dns; {host}"),
            deliveries: Vec::new(),
        };
        let mut failed = false;
        for (i, attempt) in attempts.iter().enumerate() {
            let Some(a) = attempt else { continue };
            let event = match a.action {
                Action::Delayed => Notify::Delay,
                Action::Failed => Notify::Failure,
                _ => Notify::Success,
            };
            let rcpt = &self.recipients[i];
            if !rcpt.requests(&self.mail, event) {
                continue;
            }
            failed |= event == Notify::Failure;
            let (remote, diagnostic) = match &a.relay {
                Some((name, text)) => (Some(format!("dns; {name}")), Some(format!("smtp; {text}"))),
                None => (None, None),
            };
            report.deliveries.push(Delivery {
                original: rcpt.original.clone(),
                recipient: format!(
                    "{}; {}",
                    if rcpt.to.is_ascii() {
                        "rfc822"
                    } else {
                        "utf-8"
                    },
                    rcpt.to
                ),
                action: a.action,
                status: a.status,
                remote,
                diagnostic,
            });
        }
        (report, failed)
    }

    fn report_bytes(
        &self,
        host: &str,
        date: Date,
        boundary: &str,
        report: &Report,
        full: bool,
    ) -> Result<Vec<u8>, Refusal> {
        if boundary.is_empty() || boundary.len() > 70 {
            return Err(Refusal::Invalid);
        }
        for c in boundary.bytes() {
            if !c.is_ascii_alphanumeric() && !b"'()+_,-./:=?".contains(&c) {
                return Err(Refusal::Invalid);
            }
        }
        let status = report.write().map_err(|_| Refusal::Invalid)?;
        let mut explanation = String::from("Delivery status for your message:\r\n");
        for d in &report.deliveries {
            let _ = write!(
                explanation,
                "{}: {:?} ({})\r\n",
                d.recipient, d.action, d.status
            );
        }
        let utf8 = !self.mail.from.is_ascii();
        let cte = if utf8 {
            "Content-Transfer-Encoding: 8bit\r\n"
        } else {
            ""
        };
        let mut body = format!(
            "Date: {date}\r\nFrom: postmaster@{host}\r\nTo: <{}>\r\nSubject: Delivery status notification\r\nMIME-Version: 1.0\r\nContent-Type: multipart/report; report-type=delivery-status;\r\n boundary=\"{boundary}\"\r\n{cte}\r\n",
            self.mail.from
        );
        let marker = format!("--{boundary}");
        append(
            &mut body,
            &marker,
            "text/plain; charset=utf-8",
            explanation.as_bytes(),
            utf8,
        )?;
        let media = if status.is_ascii() {
            "message/delivery-status"
        } else {
            "message/global-delivery-status"
        };
        append(&mut body, &marker, media, status.as_bytes(), utf8)?;
        if full {
            let media = if self.bytes.is_ascii() {
                "message/rfc822"
            } else {
                "message/global"
            };
            append(&mut body, &marker, media, &self.bytes, utf8)?;
        } else {
            let mut end = 0;
            for line in self.bytes.split_inclusive(|&b| b == b'\n') {
                if line == b"\r\n" {
                    break;
                }
                end += line.len();
            }
            let headers = &self.bytes[..end];
            let media = if headers.is_ascii() {
                "text/rfc822-headers"
            } else {
                "message/global-headers"
            };
            append(&mut body, &marker, media, headers, utf8)?;
        }
        let _ = write!(body, "{marker}--\r\n");
        Ok(body.into_bytes())
    }
}

fn append(
    body: &mut String,
    marker: &str,
    media: &str,
    bytes: &[u8],
    utf8: bool,
) -> Result<(), Refusal> {
    let _ = write!(body, "{marker}\r\nContent-Type: {media}\r\n");
    let text = core::str::from_utf8(bytes);
    if !bytes.is_ascii() && (!utf8 || text.is_err()) {
        body.push_str("Content-Transfer-Encoding: base64\r\n\r\n");
        for chunk in bytes.chunks(57) {
            body.push_str(&Base64::encode_string(chunk));
            body.push_str("\r\n");
        }
        return Ok(());
    }
    let data = text.map_err(|_| Refusal::Invalid)?;
    if !bytes.is_ascii() {
        body.push_str("Content-Transfer-Encoding: 8bit\r\n");
    }
    for line in data.split("\r\n") {
        if line.starts_with(marker) || line.len() > 998 || line.contains(['\0', '\r', '\n']) {
            return Err(Refusal::Invalid);
        }
    }
    let _ = write!(body, "\r\n{data}\r\n");
    Ok(())
}

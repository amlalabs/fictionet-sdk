use crate::{Error, Status, safe};
use alloc::{
    string::{String, ToString},
    vec::Vec,
};
use core::fmt::Write;

/// RFC 3464 action.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Action {
    /// No more attempts.
    Failed,
    /// Another attempt is planned.
    Delayed,
    /// Delivered to a mailbox.
    Delivered,
    /// Relayed without further DSN support.
    Relayed,
    /// Expanded to additional recipients.
    Expanded,
}
impl Action {
    const fn name(self) -> &'static str {
        match self {
            Self::Failed => "failed",
            Self::Delayed => "delayed",
            Self::Delivered => "delivered",
            Self::Relayed => "relayed",
            Self::Expanded => "expanded",
        }
    }
}

/// Per-recipient fields. Typed addresses and diagnostics include their type and semicolon.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Delivery {
    /// Address as submitted, from ORCPT.
    pub original: Option<String>,
    /// Address used in the delivery attempt.
    pub recipient: String,
    /// What happened.
    pub action: Action,
    /// Enhanced status.
    pub status: Status,
    /// Type and name of the remote MTA for a relay attempt.
    pub remote: Option<String>,
    /// Original protocol diagnostic.
    pub diagnostic: Option<String>,
}

/// The machine-readable delivery-status or global-delivery-status MIME body.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Report {
    /// Original-Envelope-Id, preserved case-sensitively.
    pub envid: Option<String>,
    /// Type and name of reporting MTA, for example dns; mail.example.
    pub reporting_mta: String,
    /// One block for each affected recipient.
    pub deliveries: Vec<Delivery>,
}

fn field(block: &[String], key: &str) -> Result<Option<String>, Error> {
    let mut value = None;
    for row in block {
        let (name, text) = row.split_once(':').ok_or(Error::Syntax)?;
        if name.eq_ignore_ascii_case(key) {
            if value.is_some() {
                return Err(Error::Duplicate);
            }
            value = Some(text.trim().to_string());
        }
    }
    Ok(value)
}

fn typed(value: &str) -> Result<(), Error> {
    let (kind, data) = value.split_once(';').ok_or(Error::Syntax)?;
    if kind.trim().is_empty() || data.trim().is_empty() {
        return Err(Error::Syntax);
    }
    Ok(())
}

fn delivery(block: &[String]) -> Result<Delivery, Error> {
    let recipient = field(block, "Final-Recipient")?.ok_or(Error::Syntax)?;
    typed(&recipient)?;
    let original = field(block, "Original-Recipient")?;
    let remote = field(block, "Remote-MTA")?;
    if let Some(s) = &remote {
        typed(s)?;
    }
    let diagnostic = field(block, "Diagnostic-Code")?;
    if let Some(s) = &original {
        typed(s)?;
    }
    if let Some(s) = &diagnostic {
        typed(s)?;
    }
    let action = match field(block, "Action")?
        .ok_or(Error::Syntax)?
        .to_ascii_lowercase()
        .as_str()
    {
        "failed" => Action::Failed,
        "delayed" => Action::Delayed,
        "delivered" => Action::Delivered,
        "relayed" => Action::Relayed,
        "expanded" => Action::Expanded,
        _ => return Err(Error::Syntax),
    };
    let status = field(block, "Status")?.ok_or(Error::Syntax)?;
    let status = status
        .split_ascii_whitespace()
        .next()
        .ok_or(Error::Syntax)?
        .parse()?;
    Ok(Delivery {
        original,
        recipient,
        action,
        status,
        remote,
        diagnostic,
    })
}

impl Report {
    /// Read the machine-readable part, ignoring unrecognized fields.
    ///
    /// # Errors
    /// Malformed lines, missing required fields or duplicate standard fields.
    pub fn parse(body: &str) -> Result<Self, Error> {
        let mut report = Self {
            envid: None,
            reporting_mta: String::new(),
            deliveries: Vec::new(),
        };
        let mut block: Vec<String> = Vec::new();
        for line in body.split("\r\n").chain([""]) {
            if line.len() > 998 {
                return Err(Error::Length);
            }
            if line.is_empty() {
                if block.is_empty() {
                    continue;
                }
                if report.reporting_mta.is_empty() {
                    report.reporting_mta = field(&block, "Reporting-MTA")?.ok_or(Error::Syntax)?;
                    typed(&report.reporting_mta)?;
                    report.envid = field(&block, "Original-Envelope-Id")?;
                } else {
                    report.deliveries.push(delivery(&block)?);
                }
                block.clear();
            } else {
                let row = line.replace('\t', " ");
                safe(&row)?;
                if row.starts_with(' ') {
                    block.last_mut().ok_or(Error::Syntax)?.push_str(&row);
                } else {
                    block.push(row);
                }
            }
        }
        if report.deliveries.is_empty() {
            return Err(Error::Syntax);
        }
        Ok(report)
    }

    /// Write the machine-readable part with CRLF field endings. Label
    /// non-ASCII output as message/global-delivery-status.
    ///
    /// # Errors
    /// Invalid fields or empty recipient list.
    pub fn write(&self) -> Result<String, Error> {
        let mut out = String::new();
        if let Some(id) = &self.envid {
            safe(id)?;
            let _ = write!(out, "Original-Envelope-Id: {id}\r\n");
        }
        safe(&self.reporting_mta)?;
        let _ = write!(out, "Reporting-MTA: {}\r\n", self.reporting_mta);
        for d in &self.deliveries {
            out.push_str("\r\n");
            if let Some(a) = &d.original {
                safe(a)?;
                let _ = write!(out, "Original-Recipient: {a}\r\n");
            }
            safe(&d.recipient)?;
            let _ = write!(
                out,
                "Final-Recipient: {}\r\nAction: {}\r\nStatus: {}\r\n",
                d.recipient,
                d.action.name(),
                d.status
            );
            if let Some(remote) = &d.remote {
                safe(remote)?;
                let _ = write!(out, "Remote-MTA: {remote}\r\n");
            }
            if let Some(diag) = &d.diagnostic {
                safe(diag)?;
                let _ = write!(out, "Diagnostic-Code: {diag}\r\n");
            }
        }
        if &Self::parse(&out)? != self {
            return Err(Error::Syntax);
        }
        Ok(out)
    }
}

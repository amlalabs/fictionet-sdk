use crate::{Body, Error, Field, Reply, Shared};
use crate::{
    connection::{Calendar, Connection},
    head::{Head, reserved},
    writer::Writer,
};
use alloc::{string::ToString, vec};
use fictionet_core::Time;
use fictionet_engine_http1::{Clock, Command, ResponseContext};
use fictionet_proto_http1::http1::{BodyKind, Version};

pub(super) fn send<B: Body>(
    c: &mut Connection,
    now: Time,
    is_head: bool,
    reply: Reply<B>,
) -> Result<Writer<B>, Error> {
    let size = reply.body.remaining();
    if size.is_some_and(|n| n > c.limits.max_body) {
        return Err(Error::Limit);
    }
    let mut head = Head::default();
    add_fields(&mut head, &reply.fields)?;
    let kind = write_head(c, now, is_head, reply.status, head, size)?;
    Ok(Writer::new(reply.body, kind))
}

pub(super) fn reject(
    c: &mut Connection,
    now: Time,
    is_head: bool,
    status: u16,
) -> Result<(), Error> {
    write_head(c, now, is_head, status, Head::default(), Some(0)).map(|_| ())
}

fn add_fields(head: &mut Head, fields: &[Field]) -> Result<(), Error> {
    for (name, value) in fields {
        if reserved(name) || name.eq_ignore_ascii_case("Date") {
            return Err(Error::Invalid);
        }
        head.field(name, value)?;
    }
    Ok(())
}

fn write_head(
    c: &mut Connection,
    now: Time,
    is_head: bool,
    status: u16,
    mut head: Head,
    size: Option<u64>,
) -> Result<BodyKind, Error> {
    if !(200..=599).contains(&status) {
        return Err(Error::Invalid);
    }
    if let Some(date) = Calendar(c.limits.unix_epoch).date(now) {
        head.field("Date", &date)?;
    }
    let kind = if is_head || matches!(status, 204 | 304) {
        BodyKind::None
    } else if let Some(n) = size {
        head.field("Content-Length", n.to_string().as_bytes())?;
        BodyKind::Length(n)
    } else {
        head.field("Transfer-Encoding", b"chunked")?;
        BodyKind::Chunked
    };
    let version = Version::HTTP_11;
    let reason = head.add(b"");
    let needed = c
        .engine
        .response_length(&head, version, status, reason, kind, false)
        .ok_or(Error::Invalid)?;
    let context = ResponseContext {
        get_length: size,
        upgrade_acceptable: reason,
        client_needs_downgrade: false,
    };
    c.send(
        now,
        Command::Response {
            head,
            context,
            version,
            status,
            reason,
            kind,
            drain: false,
            room: Shared::from(vec![0; needed]),
        },
    )?;
    Ok(kind)
}

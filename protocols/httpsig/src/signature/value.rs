use super::{
    BS, Component, Context, Derived, Error, Field, Fields, KEY, Message, REQ, Request, SF, Scratch,
    TR,
};
use super::{append, derived, equal, query, span};
use crate::sf::{self, FieldKind, Span};

pub(super) fn write_component(
    input: &[u8],
    component: Component,
    context: Context<'_>,
    scratch: &mut Scratch<'_>,
    out: &mut [u8],
) -> Result<usize, Error> {
    let name = span(input, component.name);
    let argument = span(input, component.argument);
    let message = context.message;
    match message {
        Message::Request(request) => {
            if component.flags & REQ != 0 {
                return Err(Error::Invalid);
            }
            write_request(
                name,
                argument,
                component.flags,
                request,
                context,
                scratch,
                out,
            )
        }
        Message::Response(response) => {
            if component.flags & REQ != 0 {
                let Some(request) = response.request else {
                    return Err(Error::Missing);
                };
                return write_request(
                    name,
                    argument,
                    component.flags,
                    request,
                    context,
                    scratch,
                    out,
                );
            }
            if name[0] != b'@' {
                return write_field(
                    name,
                    argument,
                    component.flags,
                    response.fields,
                    context,
                    scratch,
                    out,
                );
            }
            if equal(name, b"@status") {
                return write_status(response.status, out);
            }
            Err(Error::Missing)
        }
    }
}

fn write_request(
    name: &[u8],
    argument: &[u8],
    flags: u8,
    request: Request,
    context: Context<'_>,
    scratch: &mut Scratch<'_>,
    out: &mut [u8],
) -> Result<usize, Error> {
    let bytes = context.bytes;
    let value = match derived(name) {
        Derived::Method => request.method,
        Derived::Uri => request.target_uri,
        Derived::Authority => {
            return write_authority(request.authority.of(bytes)?, request.scheme.of(bytes)?, out);
        }
        Derived::Scheme => return write_lowercase(request.scheme.of(bytes)?, out),
        Derived::Target => request.request_target,
        Derived::Path => return write_path(request.path.of(bytes)?, out),
        Derived::Query => {
            let mut pos = 0;
            append(out, &mut pos, b"?")?;
            return Ok(pos + write_derived(request.query.of(bytes)?, &mut out[pos..])?);
        }
        Derived::QueryParam => {
            return query::write_param(request.query.of(bytes)?, argument, scratch.bytes, out);
        }
        Derived::Unknown | Derived::Status => return Err(Error::Missing),
        Derived::Field => {
            return write_field(name, argument, flags, request.fields, context, scratch, out);
        }
    };
    let value = value.of(bytes)?;
    if value.is_empty() {
        return Err(Error::Missing);
    }
    write_derived(value, out)
}

fn write_path(path: &[u8], out: &mut [u8]) -> Result<usize, Error> {
    if path.is_empty() {
        return write_derived(b"/", out);
    }
    write_derived(path, out)
}

const fn validate_derived(value: &[u8]) -> Result<(), Error> {
    if value.is_empty() {
        return Ok(());
    }
    if value[0] == b' ' {
        return Err(Error::Invalid);
    }
    if value[value.len() - 1] == b' ' {
        return Err(Error::Invalid);
    }
    let mut pos = 0;
    while pos < value.len() {
        if !matches!(value[pos], b' '..=b'~') {
            return Err(Error::Invalid);
        }
        pos += 1;
    }
    Ok(())
}

fn write_derived(value: &[u8], out: &mut [u8]) -> Result<usize, Error> {
    validate_derived(value)?;
    let mut pos = 0;
    append(out, &mut pos, value)?;
    Ok(pos)
}

fn write_lowercase(value: &[u8], out: &mut [u8]) -> Result<usize, Error> {
    if value.is_empty() {
        return Err(Error::Missing);
    }
    validate_derived(value)?;
    if out.len() < value.len() {
        return Err(Error::Capacity);
    }
    let mut pos = 0;
    while pos < value.len() {
        out[pos] = lower(value[pos]);
        pos += 1;
    }
    Ok(pos)
}

fn write_authority(authority: &[u8], scheme: &[u8], out: &mut [u8]) -> Result<usize, Error> {
    let mut pos = 0;
    let mut colon = authority.len();
    while pos < authority.len() {
        if authority[pos] == b':' {
            colon = pos;
        }
        if authority[pos] == b']' {
            colon = authority.len();
        }
        pos += 1;
    }
    if colon == authority.len() {
        return write_lowercase(authority, out);
    }
    let port = &authority[colon + 1..];
    let default = if equal_ci(scheme, b"http") {
        b"80" as &[u8]
    } else if equal_ci(scheme, b"https") {
        b"443" as &[u8]
    } else {
        b"" as &[u8]
    };
    let mut significant = 0;
    while significant < port.len() && port[significant] == b'0' {
        significant += 1;
    }
    if port.is_empty() || equal(&port[significant..], default) && !default.is_empty() {
        return write_lowercase(&authority[..colon], out);
    }
    write_lowercase(authority, out)
}

const fn write_status(status: u16, out: &mut [u8]) -> Result<usize, Error> {
    if !matches!(status, 100..=599) {
        return Err(Error::Invalid);
    }
    if out.len() < 3 {
        return Err(Error::Capacity);
    }
    out[0] = b'0' + (status / 100) as u8;
    out[1] = b'0' + ((status / 10) % 10) as u8;
    out[2] = b'0' + (status % 10) as u8;
    Ok(3)
}

fn write_field(
    name: &[u8],
    key: &[u8],
    flags: u8,
    fields: Fields,
    context: Context<'_>,
    scratch: &mut Scratch<'_>,
    out: &mut [u8],
) -> Result<usize, Error> {
    let range = if flags & TR == 0 {
        fields.headers
    } else {
        fields.trailers
    };
    let fields = selected_fields(context.fields, range)?;
    let bytes = context.bytes;
    if flags & BS != 0 {
        return write_binary_field(name, fields, bytes, scratch.bytes, out);
    }
    if flags & (KEY | SF) == 0 {
        return Ok(combine_fields(name, fields, bytes, out)?.len_bytes);
    }
    let combined = combine_fields(name, fields, bytes, scratch.bytes)?;
    let Some(kind) = combined.kind else {
        return Err(Error::Invalid);
    };
    if flags & KEY != 0 && !matches!(kind, FieldKind::Dictionary) {
        return Err(Error::Invalid);
    }
    let input = &scratch.bytes[..combined.len_bytes];
    let count = sf::parse(input, kind, scratch.nodes)?;
    let nodes = &scratch.nodes[..count];
    let index = if flags & KEY != 0 {
        super::lookup(input, nodes, key)?
    } else {
        0
    };
    Ok(sf::write_node(input, nodes, index, out)?)
}

pub(super) fn selected_fields(fields: &[Field], range: Span) -> Result<&[Field], Error> {
    if range.end > fields.len() {
        return Err(Error::Invalid);
    }
    if range.start > range.end {
        return Err(Error::Invalid);
    }
    Ok(&fields[range.start..range.end])
}

struct Combined {
    len_bytes: usize,
    kind: Option<FieldKind>,
}

#[derive(Clone, Copy)]
enum FieldOccurrences {
    Absent,
    Present,
}

impl FieldOccurrences {
    const fn is_absent(self) -> bool {
        matches!(self, Self::Absent)
    }
}

fn combine_fields(
    name: &[u8],
    fields: &[Field],
    bytes: &[u8],
    out: &mut [u8],
) -> Result<Combined, Error> {
    let mut index = 0;
    let mut occurrences = FieldOccurrences::Absent;
    let mut combined = Combined {
        len_bytes: 0,
        kind: None,
    };
    loop {
        if index == fields.len() {
            if occurrences.is_absent() {
                return Err(Error::Missing);
            }
            return Ok(combined);
        }
        let field = &fields[index];
        if equal_ci(field.name.of(bytes)?, name) {
            if occurrences.is_absent() {
                combined.kind = field.structured;
            } else {
                append(out, &mut combined.len_bytes, b", ")?;
            }
            combined.len_bytes += write_normalized(
                field.value.of(bytes)?,
                ByteMode::Ascii,
                &mut out[combined.len_bytes..],
            )?;
            occurrences = FieldOccurrences::Present;
        }
        index += 1;
    }
}

pub(super) fn combine_signature_lines(
    name: &[u8],
    fields: &[Field],
    bytes: &[u8],
    out: &mut [u8],
) -> Result<usize, Error> {
    Ok(combine_fields(name, fields, bytes, out)?.len_bytes)
}

fn write_binary_field(
    name: &[u8],
    fields: &[Field],
    bytes: &[u8],
    scratch: &mut [u8],
    out: &mut [u8],
) -> Result<usize, Error> {
    let mut index = 0;
    let mut pos = 0;
    loop {
        if index == fields.len() {
            if pos == 0 {
                return Err(Error::Missing);
            }
            return Ok(pos);
        }
        let field = &fields[index];
        if equal_ci(field.name.of(bytes)?, name) {
            if pos != 0 {
                append(out, &mut pos, b", ")?;
            }
            let len_bytes = write_normalized(field.value.of(bytes)?, ByteMode::Binary, scratch)?;
            pos += sf::write_bytes(&scratch[..len_bytes], &mut out[pos..])?;
        }
        index += 1;
    }
}

#[derive(Clone, Copy)]
enum ByteMode {
    Ascii,
    Binary,
}

fn write_normalized(value: &[u8], mode: ByteMode, out: &mut [u8]) -> Result<usize, Error> {
    let value = trim(value);
    let mut pos = 0;
    let mut index = 0;
    let mut run = 0;
    loop {
        if index == value.len() {
            append(out, &mut pos, &value[run..])?;
            return Ok(pos);
        }
        let byte = value[index];
        if byte == b'\r' {
            // RFC 9112 §5.2: obs-fold = OWS CRLF RWS. The whitespace before the
            // CRLF is part of the fold that one SP replaces (RFC 9421 §2.1).
            append(out, &mut pos, &value[run..ows_start(value, run, index)])?;
            index = obs_fold_end(value, index)?;
            append(out, &mut pos, b" ")?;
            run = index;
        } else {
            if !field_byte(byte, mode) {
                return Err(Error::Invalid);
            }
            index += 1;
        }
    }
}

const fn field_byte(byte: u8, mode: ByteMode) -> bool {
    match byte {
        b'\t' | b' '..=b'~' => true,
        0x80..=0xff => matches!(mode, ByteMode::Binary),
        _ => false,
    }
}

const fn obs_fold_end(value: &[u8], index: usize) -> Result<usize, Error> {
    if value.len() - index < 3 {
        return Err(Error::Invalid);
    }
    if value[index + 1] != b'\n' {
        return Err(Error::Invalid);
    }
    let mut pos = index + 2;
    if !ows(value[pos]) {
        return Err(Error::Invalid);
    }
    while pos < value.len() && ows(value[pos]) {
        pos += 1;
    }
    Ok(pos)
}

fn trim(value: &[u8]) -> &[u8] {
    let mut left = 0;
    let right = value.len();
    while left < right && ows(value[left]) {
        left += 1;
    }
    &value[left..ows_start(value, left, right)]
}

/// Where the run of SP and HTAB that ends at `right` starts, no earlier than `left`.
const fn ows_start(value: &[u8], left: usize, mut right: usize) -> usize {
    while left < right && ows(value[right - 1]) {
        right -= 1;
    }
    right
}

const fn ows(value: u8) -> bool {
    matches!(value, b' ' | b'\t')
}

const fn equal_ci(left: &[u8], right: &[u8]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut pos = 0;
    while pos < left.len() {
        if lower(left[pos]) != right[pos] {
            return false;
        }
        pos += 1;
    }
    true
}

const fn lower(byte: u8) -> u8 {
    match byte {
        b'A'..=b'Z' => byte + 32,
        _ => byte,
    }
}

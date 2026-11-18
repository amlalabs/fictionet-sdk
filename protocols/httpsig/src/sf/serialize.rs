use super::payload::{Writer, emit_base64, emit_display, emit_string};
use super::{Bare, Error, NONE, Node, Truth, Value, key_char, key_start, token_char, token_start};

/// Serialize a field or a selected member without its dictionary key.
///
/// An empty List or Dictionary returns zero to indicate field omission.
/// Otherwise the result is the number of bytes written to `out`.
///
/// # Errors
///
/// Returns [`Error::Syntax`] for an invalid node index, malformed links or
/// values, or an invalid source span. Returns [`Error::Capacity`] if the
/// serialization does not fit. An error can leave part of the serialization
/// in `out`.
pub fn write_node(
    input: &[u8],
    nodes: &[Node],
    index: usize,
    out: &mut [u8],
) -> Result<usize, Error> {
    let value = node_at(nodes, index)?;
    let mut writer = Writer { at: 0 };
    match value.value {
        Value::List => emit_collection(input, nodes, &mut writer, out, value)?,
        Value::Dictionary => emit_collection(input, nodes, &mut writer, out, value)?,
        _ => emit_member(input, nodes, &mut writer, out, value)?,
    }
    Ok(writer.at)
}

/// Serialize a bare value into `out` and return the number of bytes written.
///
/// For span-bearing variants, `input` contains the original wire bytes and
/// the span selects the payload.
///
/// # Errors
///
/// Returns [`Error::Syntax`] for an out-of-range number or date, an invalid
/// span, or a malformed payload. Returns [`Error::Capacity`] if the serialization
/// does not fit. An error can leave part of the serialization in `out`.
pub fn write_bare(input: &[u8], bare: Bare, out: &mut [u8]) -> Result<usize, Error> {
    let mut writer = Writer { at: 0 };
    emit_bare(input, &mut writer, out, bare)?;
    Ok(writer.at)
}

fn node_at(nodes: &[Node], index: usize) -> Result<Node, Error> {
    if index >= nodes.len() {
        return Err(Error::Syntax);
    }
    Ok(nodes[index])
}

fn emit_collection(
    input: &[u8],
    nodes: &[Node],
    writer: &mut Writer,
    out: &mut [u8],
    field: Node,
) -> Result<(), Error> {
    let mut at = field.children;
    let mut left = nodes.len();
    while at != NONE {
        if left == 0 {
            return Err(Error::Syntax);
        }
        left -= 1;
        let member = node_at(nodes, at)?;
        match field.value {
            Value::List => emit_member(input, nodes, writer, out, member)?,
            Value::Dictionary => emit_dict_member(input, nodes, writer, out, member)?,
            _ => return Err(Error::Syntax),
        }
        at = member.next;
        if at != NONE {
            writer.copy(out, b", ")?;
        }
    }
    Ok(())
}

fn emit_dict_member(
    input: &[u8],
    nodes: &[Node],
    writer: &mut Writer,
    out: &mut [u8],
    member: Node,
) -> Result<(), Error> {
    emit_key(writer, out, member.key.of(input)?)?;
    if let Value::Item(Bare::Boolean(Truth::True)) = member.value {
        return emit_params(input, nodes, writer, out, member.params);
    }
    writer.push(out, b'=')?;
    emit_member(input, nodes, writer, out, member)
}

fn emit_member(
    input: &[u8],
    nodes: &[Node],
    writer: &mut Writer,
    out: &mut [u8],
    member: Node,
) -> Result<(), Error> {
    match member.value {
        Value::Item(bare) => emit_bare(input, writer, out, bare)?,
        Value::InnerList => emit_inner(input, nodes, writer, out, member.children)?,
        _ => return Err(Error::Syntax),
    }
    emit_params(input, nodes, writer, out, member.params)
}

fn emit_inner(
    input: &[u8],
    nodes: &[Node],
    writer: &mut Writer,
    out: &mut [u8],
    first: usize,
) -> Result<(), Error> {
    writer.push(out, b'(')?;
    let mut at = first;
    let mut left = nodes.len();
    while at != NONE {
        if left == 0 {
            return Err(Error::Syntax);
        }
        left -= 1;
        let item = node_at(nodes, at)?;
        let Value::Item(bare) = item.value else {
            return Err(Error::Syntax);
        };
        emit_bare(input, writer, out, bare)?;
        emit_params(input, nodes, writer, out, item.params)?;
        at = item.next;
        if at != NONE {
            writer.push(out, b' ')?;
        }
    }
    writer.push(out, b')')
}

fn emit_params(
    input: &[u8],
    nodes: &[Node],
    writer: &mut Writer,
    out: &mut [u8],
    first: usize,
) -> Result<(), Error> {
    let mut at = first;
    let mut left = nodes.len();
    while at != NONE {
        if left == 0 {
            return Err(Error::Syntax);
        }
        left -= 1;
        let parameter = node_at(nodes, at)?;
        let Value::Item(bare) = parameter.value else {
            return Err(Error::Syntax);
        };
        writer.push(out, b';')?;
        emit_key(writer, out, parameter.key.of(input)?)?;
        emit_param_value(input, writer, out, bare)?;
        at = parameter.next;
    }
    Ok(())
}

fn emit_param_value(
    input: &[u8],
    writer: &mut Writer,
    out: &mut [u8],
    bare: Bare,
) -> Result<(), Error> {
    if let Bare::Boolean(Truth::True) = bare {
        return Ok(());
    }
    writer.push(out, b'=')?;
    emit_bare(input, writer, out, bare)
}

fn emit_key(writer: &mut Writer, out: &mut [u8], key: &[u8]) -> Result<(), Error> {
    if !key_start(super::byte(key, 0)) {
        return Err(Error::Syntax);
    }
    let mut at = 1;
    while at < key.len() {
        if !key_char(key[at]) {
            return Err(Error::Syntax);
        }
        at += 1;
    }
    writer.copy(out, key)
}

fn emit_token(writer: &mut Writer, out: &mut [u8], token: &[u8]) -> Result<(), Error> {
    if !token_start(super::byte(token, 0)) {
        return Err(Error::Syntax);
    }
    let mut at = 1;
    while at < token.len() {
        if !token_char(token[at]) {
            return Err(Error::Syntax);
        }
        at += 1;
    }
    writer.copy(out, token)
}

fn emit_bare(input: &[u8], writer: &mut Writer, out: &mut [u8], bare: Bare) -> Result<(), Error> {
    match bare {
        Bare::Integer(value) => emit_integer(writer, out, value),
        Bare::Decimal(value) => emit_decimal(writer, out, value),
        Bare::String(span) => emit_string(writer, out, span.of(input)?),
        Bare::Token(span) => emit_token(writer, out, span.of(input)?),
        Bare::Bytes(span) => emit_base64(writer, out, span.of(input)?),
        Bare::Display(span) => emit_display(writer, out, span.of(input)?),
        Bare::Boolean(Truth::True) => writer.copy(out, b"?1"),
        Bare::Boolean(Truth::False) => writer.copy(out, b"?0"),
        Bare::Date(value) => {
            writer.push(out, b'@')?;
            emit_integer(writer, out, value)
        }
    }
}

const MAX_INTEGER: i64 = 999_999_999_999_999;

/// Convert `coefficient × 10⁻ˢᶜᵃˡᵉ` to a Structured Fields Decimal.
///
/// Rounds to the nearest thousandth with ties to even.
///
/// # Errors
///
/// Returns [`Error::Syntax`] if the rounded value exceeds the format's
/// 12-digit limit on the integral part.
pub fn round_decimal(coefficient: i64, scale: u32) -> Result<Bare, Error> {
    let absolute = if coefficient < 0 {
        (-(coefficient + 1)) as u64 + 1
    } else {
        coefficient as u64
    };
    let thousandths = decimal_thousandths(absolute, scale)?;
    if coefficient < 0 {
        return Ok(Bare::Decimal(-(thousandths as i64)));
    }
    Ok(Bare::Decimal(thousandths as i64))
}

fn decimal_thousandths(absolute: u64, scale: u32) -> Result<u64, Error> {
    let limit = MAX_INTEGER as u64;
    if scale <= 3 {
        let factor = decimal_place(3 - scale);
        if absolute > limit / factor {
            return Err(Error::Syntax);
        }
        return Ok(absolute * factor);
    }
    if scale > 22 {
        return Ok(0);
    }
    let divisor = decimal_place(scale - 3);
    let whole = absolute / divisor;
    let remainder = absolute % divisor;
    let half = divisor / 2;
    let up = (remainder > half) | ((remainder == half) & (whole % 2 == 1));
    let rounded = whole + up as u64;
    if rounded > limit {
        return Err(Error::Syntax);
    }
    Ok(rounded)
}

fn decimal_place(exponent: u32) -> u64 {
    let mut place = 1;
    let mut digits = 0;
    while digits < exponent {
        place *= 10;
        digits += 1;
    }
    place
}

fn magnitude(writer: &mut Writer, out: &mut [u8], value: i64) -> Result<u64, Error> {
    if (value < -MAX_INTEGER) | (value > MAX_INTEGER) {
        return Err(Error::Syntax);
    }
    if value < 0 {
        writer.push(out, b'-')?;
        return Ok((-value) as u64);
    }
    Ok(value as u64)
}

fn emit_integer(writer: &mut Writer, out: &mut [u8], value: i64) -> Result<(), Error> {
    let value = magnitude(writer, out, value)?;
    emit_digits(writer, out, value)
}

fn emit_digits(writer: &mut Writer, out: &mut [u8], value: u64) -> Result<(), Error> {
    let mut place = 1;
    while value / place >= 10 {
        place *= 10;
    }
    while place != 0 {
        writer.push(out, b'0' + (value / place % 10) as u8)?;
        place /= 10;
    }
    Ok(())
}

fn emit_decimal(writer: &mut Writer, out: &mut [u8], value: i64) -> Result<(), Error> {
    let value = magnitude(writer, out, value)?;
    emit_digits(writer, out, value / 1000)?;
    writer.push(out, b'.')?;
    let fraction = value % 1000;
    writer.push(out, b'0' + (fraction / 100) as u8)?;
    if fraction % 100 != 0 {
        writer.push(out, b'0' + (fraction / 10 % 10) as u8)?;
    }
    if fraction % 10 != 0 {
        writer.push(out, b'0' + (fraction % 10) as u8)?;
    }
    Ok(())
}

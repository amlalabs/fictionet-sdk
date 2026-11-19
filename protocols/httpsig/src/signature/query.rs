use super::{Error, append};

pub(super) fn write_param(
    query: &[u8],
    name: &[u8],
    scratch: &mut [u8],
    out: &mut [u8],
) -> Result<usize, Error> {
    let mut start = 0;
    let mut selected_start = query.len();
    let mut selected_end = query.len();
    let mut matches = 0;
    loop {
        if start == query.len() {
            if matches == 0 {
                return Err(Error::Missing);
            }
            let len = decode_form(&query[selected_start..selected_end], scratch)?;
            return write_encoded(&scratch[..len], out);
        }
        let pair = next_pair(query, start);
        if pair.end != start {
            let len = decode_form(&query[start..pair.equals], scratch)?;
            if matches_encoded(&scratch[..len], name) {
                matches += 1;
                if matches > 1 {
                    return Err(Error::Duplicate);
                }
                selected_start = pair.value;
                selected_end = pair.end;
            }
        }
        start = pair.end;
        if start < query.len() {
            start += 1;
        }
    }
}

struct Pair {
    equals: usize,
    value: usize,
    end: usize,
}

const fn next_pair(query: &[u8], start: usize) -> Pair {
    let mut end = start;
    let mut equals = query.len();
    while end < query.len() {
        if query[end] == b'&' {
            break;
        }
        if query[end] == b'=' && equals == query.len() {
            equals = end;
        }
        end += 1;
    }
    if equals == query.len() {
        return Pair {
            equals: end,
            value: end,
            end,
        };
    }
    Pair {
        equals,
        value: equals + 1,
        end,
    }
}

const fn decode_form(raw: &[u8], out: &mut [u8]) -> Result<usize, Error> {
    let mut pos = 0;
    let mut index = 0;
    while index < raw.len() {
        if pos == out.len() {
            return Err(Error::Capacity);
        }
        let b = raw[index];
        if b == b'+' {
            out[pos] = b' ';
        } else if b == b'%' && raw.len() - index >= 3 {
            let high = parse_hex(raw[index + 1]);
            let low = parse_hex(raw[index + 2]);
            if high < 16 && low < 16 {
                out[pos] = (high << 4) | low;
                index += 2;
            } else {
                out[pos] = b;
            }
        } else {
            out[pos] = b;
        }
        pos += 1;
        index += 1;
    }
    Ok(pos)
}

const fn parse_hex(byte: u8) -> u8 {
    match byte {
        b'0'..=b'9' => byte - b'0',
        b'a'..=b'f' => byte - b'a' + 10,
        b'A'..=b'F' => byte - b'A' + 10,
        _ => 16,
    }
}

const fn to_hex(nibble: u8) -> u8 {
    match nibble {
        0..=9 => b'0' + nibble,
        _ => b'A' + (nibble - 10),
    }
}

const fn unchanged(byte: u8) -> bool {
    matches!(byte, b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'*' | b'-' | b'.' | b'_')
}

fn matches_encoded(decoded: &[u8], encoded: &[u8]) -> bool {
    let mut index = 0;
    let mut pos = 0;
    loop {
        if index == decoded.len() {
            return pos == encoded.len();
        }
        let unit = utf8_unit(&decoded[index..]);
        let end = index + unit.len_bytes;
        let status = unit.status;
        let bytes = if matches!(status, Utf8Status::Valid) {
            &decoded[index..end]
        } else {
            b"\xef\xbf\xbd"
        };
        pos = match encoded_prefix(encoded, pos, bytes) {
            Ok(next) => next,
            Err(_) => return false,
        };
        index = end;
    }
}

const fn encoded_prefix(encoded: &[u8], pos: usize, bytes: &[u8]) -> Result<usize, Error> {
    let mut index = 0;
    let mut pos = pos;
    while index < bytes.len() {
        let byte = bytes[index];
        if unchanged(byte) {
            if pos == encoded.len() || encoded[pos] != byte {
                return Err(Error::Invalid);
            }
            pos += 1;
        } else {
            if encoded.len() - pos < 3 {
                return Err(Error::Invalid);
            }
            if encoded[pos] != b'%'
                || encoded[pos + 1] != to_hex(byte >> 4)
                || encoded[pos + 2] != to_hex(byte & 15)
            {
                return Err(Error::Invalid);
            }
            pos += 3;
        }
        index += 1;
    }
    Ok(pos)
}

fn write_encoded(decoded: &[u8], out: &mut [u8]) -> Result<usize, Error> {
    let mut index = 0;
    let mut pos = 0;
    while index < decoded.len() {
        let unit = utf8_unit(&decoded[index..]);
        let end = index + unit.len_bytes;
        let status = unit.status;
        let bytes = if matches!(status, Utf8Status::Valid) {
            &decoded[index..end]
        } else {
            b"\xef\xbf\xbd"
        };
        write_unit(bytes, out, &mut pos)?;
        index = end;
    }
    Ok(pos)
}

fn write_unit(bytes: &[u8], out: &mut [u8], pos: &mut usize) -> Result<(), Error> {
    let mut index = 0;
    while index < bytes.len() {
        let byte = bytes[index];
        if unchanged(byte) {
            append(out, pos, &[byte])?;
        } else {
            append(out, pos, &[b'%', to_hex(byte >> 4), to_hex(byte & 15)])?;
        }
        index += 1;
    }
    Ok(())
}

struct Utf8Unit {
    len_bytes: usize,
    status: Utf8Status,
}

enum Utf8Status {
    Valid,
    Replace,
}

const fn utf8_unit(bytes: &[u8]) -> Utf8Unit {
    let first = bytes[0];
    let expected = match first {
        0x00..=0x7f => {
            return Utf8Unit {
                len_bytes: 1,
                status: Utf8Status::Valid,
            };
        }
        0xc2..=0xdf => 2,
        0xe0..=0xef => 3,
        0xf0..=0xf4 => 4,
        _ => {
            return Utf8Unit {
                len_bytes: 1,
                status: Utf8Status::Replace,
            };
        }
    };
    utf8_tail(bytes, first, expected)
}

const fn utf8_tail(bytes: &[u8], first: u8, expected: usize) -> Utf8Unit {
    let mut len_bytes = 1;
    loop {
        if len_bytes == expected {
            return Utf8Unit {
                len_bytes,
                status: Utf8Status::Valid,
            };
        }
        if len_bytes == bytes.len() {
            return Utf8Unit {
                len_bytes,
                status: Utf8Status::Replace,
            };
        }
        if !continuation(first, len_bytes, bytes[len_bytes]) {
            return Utf8Unit {
                len_bytes,
                status: Utf8Status::Replace,
            };
        }
        len_bytes += 1;
    }
}

const fn continuation(first: u8, position: usize, byte: u8) -> bool {
    if position != 1 {
        return matches!(byte, 0x80..=0xbf);
    }
    match first {
        0xe0 => matches!(byte, 0xa0..=0xbf),
        0xed => matches!(byte, 0x80..=0x9f),
        0xf0 => matches!(byte, 0x90..=0xbf),
        0xf4 => matches!(byte, 0x80..=0x8f),
        _ => matches!(byte, 0x80..=0xbf),
    }
}

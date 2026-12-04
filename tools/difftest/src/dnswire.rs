//! Reading a DNS response off the wire (RFC 1035 section 4.1), so a DNS
//! client's answer is judged by what the server actually sent.

use std::net::IpAddr;

fn be16(b: &[u8], at: usize) -> Option<u16> {
    Some(u16::from_be_bytes([*b.get(at)?, *b.get(at + 1)?]))
}

/// The offset after the name at `at` (labels or a compression pointer,
/// RFC 1035 4.1.4).
fn skip_name(b: &[u8], mut at: usize) -> Option<usize> {
    loop {
        let len = *b.get(at)?;
        match len {
            0 => return Some(at + 1),
            l if l & 0xc0 == 0xc0 => return Some(at + 2),
            l if l & 0xc0 == 0 => at += 1 + usize::from(l),
            _ => return None,
        }
    }
}

/// A response's RCODE and the A records in its answer section; `None`
/// for a query or a message too short to read.
#[must_use]
pub fn a_records(b: &[u8]) -> Option<(u8, Vec<IpAddr>)> {
    let flags = be16(b, 2)?;
    if flags & 0x8000 == 0 {
        return None;
    }
    let questions = be16(b, 4)?;
    let answers = be16(b, 6)?;
    let mut at = 12;
    for _ in 0..questions {
        at = skip_name(b, at)? + 4;
    }
    let mut records = Vec::new();
    for _ in 0..answers {
        at = skip_name(b, at)?;
        let kind = be16(b, at)?;
        let class = be16(b, at + 2)?;
        let len = usize::from(be16(b, at + 8)?);
        let data = b.get(at + 10..at + 10 + len)?;
        if kind == 1 && class == 1 && len == 4 {
            records.push(IpAddr::from([data[0], data[1], data[2], data[3]]));
        }
        at += 10 + len;
    }
    Some(((flags & 0x000f) as u8, records))
}

#[cfg(test)]
mod tests {
    use super::a_records;

    #[test]
    fn reads_a_records_behind_a_compressed_cname() {
        // id 1, response, rcode 0, 1 question, 2 answers: CNAME then A.
        let mut m = vec![0, 1, 0x81, 0x80, 0, 1, 0, 2, 0, 0, 0, 0];
        m.extend_from_slice(b"\x01a\x03com\x00\x00\x01\x00\x01");
        m.extend_from_slice(&[0xc0, 12, 0, 5, 0, 1, 0, 0, 0, 60, 0, 3]);
        m.extend_from_slice(b"\x01b\x00");
        m.extend_from_slice(&[0xc0, 35, 0, 1, 0, 1, 0, 0, 0, 60, 0, 4, 192, 0, 2, 7]);
        let (rcode, records) = a_records(&m).unwrap_or((9, Vec::new()));
        assert_eq!(rcode, 0);
        assert_eq!(records, vec![std::net::IpAddr::from([192, 0, 2, 7])]);
    }
}

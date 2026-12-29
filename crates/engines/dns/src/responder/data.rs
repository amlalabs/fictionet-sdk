//! The octets of a record's data (RDATA) from its typed form, every name in
//! line.

use super::{Refusal, names};
use crate::{Data, Soa};

/// The longest character string (RFC 1035 section 3.3).
const TEXT_MAX: usize = 255;

/// Writes the RDATA of `data` to the front of `out`: how long it is.
pub(crate) fn write_data(data: Data<'_>, out: &mut [u8]) -> Result<usize, Refusal> {
    match data {
        Data::A(address) => put(out, 0, &address.octets()),
        Data::Aaaa(address) => put(out, 0, &address.octets()),
        Data::Ns(name) => put(out, 0, name.wire()),
        Data::Cname(name) => put(out, 0, name.wire()),
        Data::Ptr(name) => put(out, 0, name.wire()),
        Data::Mx {
            preference,
            exchange,
        } => {
            let at = put(out, 0, &preference.to_be_bytes())?;
            put(out, at, exchange.wire())
        }
        Data::Srv {
            priority,
            weight,
            port,
            target,
        } => {
            let at = put(out, 0, &priority.to_be_bytes())?;
            let at = put(out, at, &weight.to_be_bytes())?;
            let at = put(out, at, &port.to_be_bytes())?;
            put(out, at, target.wire())
        }
        Data::Txt(texts) => write_texts(texts, out),
        Data::Other { octets, .. } => put(out, 0, octets),
    }
}

/// Writes the RDATA of a TXT record: each text after its length.
fn write_texts<T: AsRef<[u8]>>(texts: &[T], out: &mut [u8]) -> Result<usize, Refusal> {
    let mut at = 0;
    let mut i = 0;
    while i < texts.len() {
        let text = texts[i].as_ref();
        if text.len() > TEXT_MAX {
            return Err(Refusal::Data);
        }
        at = put(out, at, &[text.len() as u8])?;
        at = put(out, at, text)?;
        i += 1;
    }
    Ok(at)
}

/// Writes the RDATA of an SOA record to the front of `out`: how long it is.
pub(crate) fn write_soa(soa: Soa<'_>, out: &mut [u8]) -> Result<usize, Refusal> {
    let at = put(out, 0, soa.primary.wire())?;
    let at = put(out, at, soa.mailbox.wire())?;
    let at = put(out, at, &soa.serial.to_be_bytes())?;
    let at = put(out, at, &soa.refresh_s.to_be_bytes())?;
    let at = put(out, at, &soa.retry_s.to_be_bytes())?;
    let at = put(out, at, &soa.expire_s.to_be_bytes())?;
    put(out, at, &soa.minimum_s.to_be_bytes())
}

/// Writes `x` to `out[at..]`: where it ends.
fn put(out: &mut [u8], at: usize, x: &[u8]) -> Result<usize, Refusal> {
    if !names::copy(x, 0, x.len(), out, at) {
        return Err(Refusal::NoRoom);
    }
    Ok(at + x.len())
}

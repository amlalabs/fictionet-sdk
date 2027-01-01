//! Write complete objects. Accept full packs and thin packs with either delta format.

use super::{BTreeMap, BTreeSet, Digest, Error, Git, Kind, MAX_FILE, Object, Oid, Sha1, Vec};
use alloc::boxed::Box;
use alloc::vec;
use miniz_oxide::deflate::compress_to_vec_zlib;
use miniz_oxide::inflate::{
    TINFLStatus,
    core::{DecompressorOxide, decompress, inflate_flags},
};

impl Git {
    /// Sends the closure of the wanted tips minus the client's history.
    ///
    /// # Errors
    /// A tip or one of its objects is missing or malformed.
    pub fn pack(&self, want: &[Oid], have: &[Oid]) -> Result<Vec<u8>, Error> {
        let mut ids = self.reachable(want.iter().copied())?;
        let have = self.reachable(
            have.iter()
                .copied()
                .filter(|id| self.objects.contains_key(id)),
        )?;
        ids.retain(|id| !have.contains(id));
        let mut pack = b"PACK\0\0\0\x02".to_vec();
        pack.extend(
            u32::try_from(ids.len())
                .map_err(|_| Error::Pack)?
                .to_be_bytes(),
        );
        for id in ids {
            let object = &self.objects[&id];
            let mut size = object.data.len();
            let mut byte = ((object.kind as u8) << 4) | (size as u8 & 15);
            size >>= 4;
            while size > 0 {
                pack.push(byte | 128);
                byte = size as u8 & 127;
                size >>= 7;
            }
            pack.push(byte);
            pack.extend(compress_to_vec_zlib(&object.data, 5));
        }
        pack.extend(Sha1::digest(&pack));
        Ok(pack)
    }

    pub(super) fn unpack(&mut self, pack: &[u8]) -> Result<(), Error> {
        let (content, checksum) = pack
            .split_at_checked(pack.len().saturating_sub(20))
            .ok_or(Error::Pack)?;
        if Sha1::digest(content).as_slice() != checksum {
            return Err(Error::Pack);
        }
        let mut rest = content.strip_prefix(b"PACK").ok_or(Error::Pack)?;
        if !matches!(number(&mut rest)?, 2 | 3) {
            return Err(Error::Pack);
        }
        let count = number(&mut rest)?;
        let mut offsets = BTreeMap::new();
        let mut pending = Vec::new();
        let mut added = BTreeSet::new();
        for _ in 0..count {
            let at = content.len() - rest.len();
            let (kind, size) = header(&mut rest)?;
            let base = match kind {
                1..=4 => None,
                6 => Some(Base::Offset(
                    at.checked_sub(distance(&mut rest)?).ok_or(Error::Pack)?,
                )),
                7 => Some(Base::Id(Oid(take(&mut rest, 20)?
                    .try_into()
                    .map_err(|_| Error::Pack)?))),
                _ => return Err(Error::Pack),
            };
            let data = inflate(&mut rest, size)?;
            if let Some(base) = base {
                pending.push((at, base, data));
            } else {
                let kind = match kind {
                    1 => Kind::Commit,
                    2 => Kind::Tree,
                    3 => Kind::Blob,
                    _ => Kind::Tag,
                };
                let id = self.store(kind, data);
                added.insert(id);
                offsets.insert(at, id);
            }
        }
        if !rest.is_empty() {
            return Err(Error::Pack);
        }
        while !pending.is_empty() {
            let before = pending.len();
            let mut later = Vec::new();
            for (at, base, data) in pending {
                let Some(object) = base.find(&offsets, &self.objects) else {
                    later.push((at, base, data));
                    continue;
                };
                let result = delta(&object.data, &data)?;
                let id = self.store(object.kind, result);
                offsets.insert(at, id);
                added.insert(id);
            }
            if later.len() == before {
                return Err(Error::Pack);
            }
            pending = later;
        }
        self.reachable(added)?;
        Ok(())
    }
}

enum Base {
    Offset(usize),
    Id(Oid),
}
impl Base {
    fn find<'a>(
        &self,
        offsets: &BTreeMap<usize, Oid>,
        objects: &'a BTreeMap<Oid, Object>,
    ) -> Option<&'a Object> {
        objects.get(match self {
            Self::Offset(n) => offsets.get(n)?,
            Self::Id(id) => id,
        })
    }
}

fn take<'a>(input: &mut &'a [u8], n: usize) -> Result<&'a [u8], Error> {
    let (part, rest) = input.split_at_checked(n).ok_or(Error::Pack)?;
    *input = rest;
    Ok(part)
}

fn number(input: &mut &[u8]) -> Result<u32, Error> {
    Ok(u32::from_be_bytes(
        take(input, 4)?.try_into().map_err(|_| Error::Pack)?,
    ))
}

fn header(input: &mut &[u8]) -> Result<(u8, usize), Error> {
    let byte = take(input, 1)?[0];
    let low = usize::from(byte & 15);
    let high = if byte & 128 == 0 { 0 } else { size(input)? };
    Ok((
        byte >> 4 & 7,
        high.checked_mul(16).ok_or(Error::Pack)? | low,
    ))
}

fn size(input: &mut &[u8]) -> Result<usize, Error> {
    let mut n = 0;
    let mut scale = 1usize;
    loop {
        let byte = take(input, 1)?[0];
        n |= usize::from(byte & 127)
            .checked_mul(scale)
            .ok_or(Error::Pack)?;
        if byte & 128 == 0 {
            return Ok(n);
        }
        scale = scale.checked_mul(128).ok_or(Error::Pack)?;
    }
}

fn distance(input: &mut &[u8]) -> Result<usize, Error> {
    let mut n = 0usize;
    loop {
        let byte = take(input, 1)?[0];
        n = n.checked_mul(128).ok_or(Error::Pack)? | usize::from(byte & 127);
        if byte & 128 == 0 {
            return Ok(n);
        }
        n = n.checked_add(1).ok_or(Error::Pack)?;
    }
}

fn inflate(input: &mut &[u8], size: usize) -> Result<Vec<u8>, Error> {
    if size > MAX_FILE {
        return Err(Error::Large);
    }
    let mut output = vec![0; size];
    let flags = inflate_flags::TINFL_FLAG_PARSE_ZLIB_HEADER
        | inflate_flags::TINFL_FLAG_USING_NON_WRAPPING_OUTPUT_BUF;
    let (status, read, wrote) = decompress(
        &mut Box::<DecompressorOxide>::default(),
        input,
        &mut output,
        0,
        flags,
    );
    if status != TINFLStatus::Done || wrote != size {
        return Err(Error::Pack);
    }
    *input = &input[read..];
    Ok(output)
}

fn delta(base: &[u8], mut data: &[u8]) -> Result<Vec<u8>, Error> {
    if size(&mut data)? != base.len() {
        return Err(Error::Pack);
    }
    let len = size(&mut data)?;
    if len > MAX_FILE {
        return Err(Error::Large);
    }
    let mut out = Vec::new();
    while !data.is_empty() {
        let instruction = take(&mut data, 1)?[0];
        let part = match instruction {
            0 => return Err(Error::Pack),
            1..=127 => take(&mut data, usize::from(instruction))?,
            _ => {
                let mut bytes = [0; 8];
                for (bit, byte) in bytes.iter_mut().enumerate().take(7) {
                    if instruction & (1 << bit) != 0 {
                        *byte = take(&mut data, 1)?[0];
                    }
                }
                let start = number_le(&bytes[..4])?;
                let mut count = number_le(&bytes[4..])?;
                if count == 0 {
                    count = 65536;
                }
                base.get(start..)
                    .and_then(|s| s.get(..count))
                    .ok_or(Error::Pack)?
            }
        };
        if part.len() > len - out.len() {
            return Err(Error::Pack);
        }
        out.extend_from_slice(part);
    }
    if len != out.len() {
        return Err(Error::Pack);
    }
    Ok(out)
}

fn number_le(bytes: &[u8]) -> Result<usize, Error> {
    Ok(u32::from_le_bytes(bytes.try_into().map_err(|_| Error::Pack)?) as usize)
}

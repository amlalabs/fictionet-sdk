//! Writing a value into room the caller gives, with no allocation.
//!
//! A [`BoundedWire`] value says how many bytes it writes before it writes
//! them, so whoever sends it takes room of that size first: headroom in a
//! packet, or a block taken from its proc. [`write_into`] writes the value
//! into a slice and says how many bytes it wrote, or how many it needed
//! when the slice was short. [`write_piece`] does the same into a block
//! taken through a layer's [`Env`].

use fictionet_layer::{Env, Piece, Refused};

use crate::codec::{Decode, Wire};

/// A value that writes itself into room given to it, and says first how
/// much room that is.
pub trait BoundedWire: Wire {
    /// The most bytes [`write_bounded`](Self::write_bounded) writes,
    /// worked out without allocating.
    fn write_bound(&self) -> Result<usize, Self::WriteError>;

    /// Writes the value into `out`, allocating nothing.
    fn write_bounded(&self, out: &mut BoundedWriter<'_>) -> Result<(), Self::WriteError>;
}

/// A decoder that says the most it allocates for its next item, so its
/// owner can count that against a limit before it decodes.
pub trait BoundedDecode: Decode {
    /// The most bytes decoding the next item allocates.
    fn allocation_bound(&self) -> usize;
}

/// A slice being written from its start. Bytes past its end are counted
/// and not written, so the writer knows how much room the value needed.
pub struct BoundedWriter<'a> {
    bytes: &'a mut [u8],
    wanted: usize,
}

/// The room a value needed, when the room given was less.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Short {
    /// The bytes the value takes.
    pub needed: usize,
}

impl<'a> BoundedWriter<'a> {
    /// A writer into `bytes`, from its start.
    pub fn new(bytes: &'a mut [u8]) -> Self {
        Self { bytes, wanted: 0 }
    }

    /// Appends one byte.
    pub fn push(&mut self, byte: u8) {
        self.extend_from_slice(&[byte]);
    }

    /// Appends `bytes`, or as many as there is room for. Once a byte has
    /// had no room, no later byte is written.
    pub fn extend_from_slice(&mut self, bytes: &[u8]) {
        if let Some(room) = self.bytes.get_mut(self.wanted..) {
            let fits = bytes.len().min(room.len());
            room[..fits].copy_from_slice(&bytes[..fits]);
        }
        self.wanted = self.wanted.saturating_add(bytes.len());
    }

    /// The bytes written, or the room the value needed when it had less.
    pub fn finish(self) -> Result<usize, Short> {
        if self.wanted <= self.bytes.len() {
            Ok(self.wanted)
        } else {
            Err(Short {
                needed: self.wanted,
            })
        }
    }
}

/// Writes `value` at the start of `out`: the bytes written, or the room it
/// needed when `out` is shorter. A short `out` holds a prefix of the value
/// and is otherwise unchanged.
pub fn write_into<T: BoundedWire>(
    value: &T,
    out: &mut [u8],
) -> Result<Result<usize, Short>, T::WriteError> {
    let mut writer = BoundedWriter::new(out);
    value.write_bounded(&mut writer)?;
    Ok(writer.finish())
}

/// Writes `value` into a block taken through `env`, of exactly the bytes
/// written. A refusal has taken nothing, and the layer keeps `value` to
/// write when it is next stepped.
///
/// # Panics
///
/// If the value writes more than its [`write_bound`](BoundedWire::write_bound).
pub fn write_piece<T: BoundedWire>(
    env: &mut Env<'_>,
    value: &T,
) -> Result<Result<Piece, Refused>, T::WriteError> {
    let bound = value.write_bound()?;
    let mut piece = match env.take(bound) {
        Ok(piece) => piece,
        Err(refused) => return Ok(Err(refused)),
    };
    let room = env
        .bytes_mut(&mut piece)
        .expect("a block just taken has one piece");
    let written = match write_into(value, room) {
        Ok(Ok(written)) => written,
        Ok(Err(short)) => panic!(
            "a value wrote {} bytes, past its bound of {bound}",
            short.needed
        ),
        Err(error) => {
            env.give(piece);
            return Err(error);
        }
    };
    if written < bound {
        let rest = env
            .split(&mut piece, written)
            .expect("the bytes written are within the block");
        env.give(rest);
    }
    Ok(Ok(piece))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::codec::Lcg;
    use core::convert::Infallible;

    /// Bytes behind a one-byte length.
    #[derive(Debug, PartialEq)]
    struct Counted(Vec<u8>);

    impl Wire for Counted {
        type ParseError = Infallible;
        type WriteError = Infallible;
        fn parse(bytes: &[u8]) -> Result<Self, Infallible> {
            Ok(Counted(bytes[1..].to_vec()))
        }
        fn write(&self, out: &mut Vec<u8>) -> Result<(), Infallible> {
            out.push(self.0.len() as u8);
            out.extend_from_slice(&self.0);
            Ok(())
        }
    }

    impl BoundedWire for Counted {
        fn write_bound(&self) -> Result<usize, Infallible> {
            Ok(1 + self.0.len())
        }
        fn write_bounded(&self, out: &mut BoundedWriter<'_>) -> Result<(), Infallible> {
            out.push(self.0.len() as u8);
            out.extend_from_slice(&self.0);
            Ok(())
        }
    }

    #[test]
    fn a_value_writes_what_its_vector_form_holds_or_says_what_it_needed() {
        let mut rng = Lcg::new(5);
        for _ in 0..200 {
            let value = Counted((0..rng.below(40)).map(|_| rng.next() as u8).collect());
            let whole = value.to_bytes().unwrap();
            let room = rng.below(48) as usize;
            let mut out = vec![0xee; room];
            match write_into(&value, &mut out).unwrap() {
                Ok(written) => {
                    assert!(whole.len() <= room);
                    assert_eq!(out[..written], whole[..]);
                    assert!(out[written..].iter().all(|byte| *byte == 0xee));
                }
                Err(short) => {
                    assert!(room < whole.len());
                    assert_eq!(short.needed, whole.len());
                    assert_eq!(out[..], whole[..room]);
                }
            }
        }
    }
}

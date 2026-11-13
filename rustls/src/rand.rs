//! The single place where we generate random material for our own use.

use crate::crypto::SecureRandom;

/// Return a uniformly random [`u32`].
pub(crate) fn random_u32(secure_random: &mut dyn SecureRandom) -> Result<u32, GetRandomFailed> {
    let mut buf = [0u8; 4];
    secure_random.fill(&mut buf)?;
    Ok(u32::from_be_bytes(buf))
}

/// Return a uniformly random [`u16`].
pub(crate) fn random_u16(secure_random: &mut dyn SecureRandom) -> Result<u16, GetRandomFailed> {
    let mut buf = [0u8; 2];
    secure_random.fill(&mut buf)?;
    Ok(u16::from_be_bytes(buf))
}

/// Random material generation failed.
#[derive(Debug)]
pub struct GetRandomFailed;

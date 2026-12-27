//! The TLS 1.2 key schedule for AEAD cipher suites (RFC 5246, with the
//! extended master secret of RFC 7627).

use crate::Error;
use fictionet_kdf::IncrementalHash;

/// Concatenates `parts` into `buf` and returns the filled prefix.
fn join<'a>(parts: &[&[u8]], buf: &'a mut [u8]) -> Result<&'a [u8], Error> {
    let mut len = 0usize;
    for part in parts {
        let end = len.checked_add(part.len()).ok_or(Error::Length)?;
        buf.get_mut(len..end)
            .ok_or(Error::Length)?
            .copy_from_slice(part);
        len = end;
    }
    Ok(&buf[..len])
}

/// Fills `out` with the TLS 1.2 PRF (RFC 5246 section 5) over hash `H`:
/// `P_H(secret, label + seed[0] + seed[1])`.
///
/// # Errors
///
/// [`Error::Length`] when `H::OUT` is zero or exceeds `fictionet_kdf::MAX_BLOCK`,
/// or when `H::OUT + label.len() + seed[0].len() + seed[1].len()` exceeds the
/// internal 512-byte scratch buffer.
pub fn prf<H: IncrementalHash>(
    secret: &[u8],
    label: &[u8],
    seed: [&[u8]; 2],
    out: &mut [u8],
) -> Result<(), Error> {
    if H::OUT == 0 || H::OUT > fictionet_kdf::MAX_BLOCK {
        return Err(Error::Length);
    }
    let mut a = [0u8; fictionet_kdf::MAX_BLOCK];
    let mut next_a = [0u8; fictionet_kdf::MAX_BLOCK];
    let mut block = [0u8; fictionet_kdf::MAX_BLOCK];
    let mut input = [0u8; 512];
    for (index, chunk) in out.chunks_mut(H::OUT).enumerate() {
        if index == 0 {
            let text = join(&[label, seed[0], seed[1]], &mut input)?;
            fictionet_kdf::hmac::<H>(secret, text, &mut a[..H::OUT]);
        } else {
            fictionet_kdf::hmac::<H>(secret, &a[..H::OUT], &mut next_a[..H::OUT]);
            a[..H::OUT].copy_from_slice(&next_a[..H::OUT]);
        }
        let text = join(&[&a[..H::OUT], label, seed[0], seed[1]], &mut input)?;
        fictionet_kdf::hmac::<H>(secret, text, &mut block[..H::OUT]);
        for (byte, value) in chunk.iter_mut().zip(&block[..H::OUT]) {
            *byte = *value;
        }
    }
    Ok(())
}

/// Returns the 48-byte master secret (RFC 5246 section 8.1).
///
/// # Errors
///
/// [`Error::Length`] when either random is not 32 bytes.
pub fn master_secret<H: IncrementalHash>(
    premaster: &[u8],
    client_random: &[u8],
    server_random: &[u8],
) -> Result<[u8; 48], Error> {
    if client_random.len() != 32 || server_random.len() != 32 {
        return Err(Error::Length);
    }
    let mut out = [0; 48];
    prf::<H>(
        premaster,
        b"master secret",
        [client_random, server_random],
        &mut out,
    )?;
    Ok(out)
}

/// Returns the 48-byte extended master secret, bound to the handshake's
/// session hash (RFC 7627 section 4).
///
/// # Errors
///
/// [`Error::Length`] when `session_hash` is not one digest long.
pub fn extended_master_secret<H: IncrementalHash>(
    premaster: &[u8],
    session_hash: &[u8],
) -> Result<[u8; 48], Error> {
    if session_hash.len() != H::OUT {
        return Err(Error::Length);
    }
    let mut out = [0; 48];
    prf::<H>(
        premaster,
        b"extended master secret",
        [session_hash, &[]],
        &mut out,
    )?;
    Ok(out)
}

/// The keys and IVs cut from the key block (RFC 5246 section 6.3) for an
/// AEAD suite, which has no MAC keys.
pub struct KeyBlock<const KEY: usize, const IV: usize> {
    /// The key the client encrypts with.
    pub client_write_key: [u8; KEY],
    /// The key the server encrypts with.
    pub server_write_key: [u8; KEY],
    /// The client's fixed IV.
    pub client_write_iv: [u8; IV],
    /// The server's fixed IV.
    pub server_write_iv: [u8; IV],
}

/// Expands the master secret into the key block (RFC 5246 section 6.3).
///
/// The block is cut into keys and IVs. `KEY` is 16 or 32, and `IV` is 4
/// for the AES-GCM suites (RFC 5288) or 12 for ChaCha20-Poly1305
/// (RFC 7905).
///
/// # Errors
///
/// [`Error::Length`] when `master` is not 48 bytes, either random is not
/// 32 bytes, or `KEY` or `IV` is not one of the sizes above.
pub fn key_block<H: IncrementalHash, const KEY: usize, const IV: usize>(
    master: &[u8],
    server_random: &[u8],
    client_random: &[u8],
) -> Result<KeyBlock<KEY, IV>, Error> {
    if master.len() != 48 || server_random.len() != 32 || client_random.len() != 32 {
        return Err(Error::Length);
    }
    // RFC 5288 section 3 and RFC 7905 section 2: at most two 32-byte
    // keys and two 12-byte fixed IVs for these AEAD suites.
    if !matches!(KEY, 16 | 32) || !matches!(IV, 4 | 12) {
        return Err(Error::Length);
    }
    let mut scratch = [0; 88];
    let length = (KEY + IV) * 2;
    let out = scratch.get_mut(..length).ok_or(Error::Length)?;
    prf::<H>(
        master,
        b"key expansion",
        [server_random, client_random],
        out,
    )?;
    let mut bytes = out.iter();
    let mut block = KeyBlock {
        client_write_key: [0; KEY],
        server_write_key: [0; KEY],
        client_write_iv: [0; IV],
        server_write_iv: [0; IV],
    };
    for byte in block
        .client_write_key
        .iter_mut()
        .chain(&mut block.server_write_key)
        .chain(&mut block.client_write_iv)
        .chain(&mut block.server_write_iv)
    {
        *byte = *bytes.next().ok_or(Error::Length)?;
    }
    Ok(block)
}

/// Returns the 12-byte `verify_data` of a Finished message
/// (RFC 5246 section 7.4.9).
///
/// # Errors
///
/// [`Error::Length`] when `master` is not 48 bytes, `handshake_hash` is not
/// one digest long, or `label` is neither `client finished` nor
/// `server finished`.
pub fn verify_data<H: IncrementalHash>(
    master: &[u8],
    label: &[u8],
    handshake_hash: &[u8],
) -> Result<[u8; 12], Error> {
    if master.len() != 48
        || handshake_hash.len() != H::OUT
        || !matches!(label, b"client finished" | b"server finished")
    {
        return Err(Error::Length);
    }
    let mut out = [0; 12];
    prf::<H>(master, label, [handshake_hash, &[]], &mut out)?;
    Ok(out)
}

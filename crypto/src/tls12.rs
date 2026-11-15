use crate::{Error, Hash};

pub fn prf<H: Hash>(
    secret: &[u8],
    label: &[u8],
    seed: [&[u8]; 2],
    out: &mut [u8],
) -> Result<(), Error> {
    let mut a = H::ZERO;
    if H::LEN == 0 || a.as_ref().len() != H::LEN {
        return Err(Error::Length);
    }
    for (index, chunk) in out.chunks_mut(H::LEN).enumerate() {
        a = if index == 0 {
            H::hmac(secret, &[label, seed[0], seed[1]])
        } else {
            H::hmac(secret, &[a.as_ref()])
        };
        let block = H::hmac(secret, &[a.as_ref(), label, seed[0], seed[1]]);
        for (byte, value) in chunk.iter_mut().zip(block.as_ref()) {
            *byte = *value;
        }
    }
    Ok(())
}

pub fn master_secret<H: Hash>(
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

pub fn extended_master_secret<H: Hash>(
    premaster: &[u8],
    session_hash: &[u8],
) -> Result<[u8; 48], Error> {
    if session_hash.len() != H::LEN {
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

pub struct KeyBlock<const KEY: usize, const IV: usize> {
    pub client_write_key: [u8; KEY],
    pub server_write_key: [u8; KEY],
    pub client_write_iv: [u8; IV],
    pub server_write_iv: [u8; IV],
}

pub fn key_block<H: Hash, const KEY: usize, const IV: usize>(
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
    let mut bytes = out.iter().copied();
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
        *byte = bytes.next().ok_or(Error::Length)?;
    }
    Ok(block)
}

pub fn verify_data<H: Hash>(
    master: &[u8],
    label: &[u8],
    handshake_hash: &[u8],
) -> Result<[u8; 12], Error> {
    if master.len() != 48
        || handshake_hash.len() != H::LEN
        || !matches!(label, b"client finished" | b"server finished")
    {
        return Err(Error::Length);
    }
    let mut out = [0; 12];
    prf::<H>(master, label, [handshake_hash, &[]], &mut out)?;
    Ok(out)
}

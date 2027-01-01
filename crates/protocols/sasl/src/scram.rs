use crate::{Error, Limits};
use alloc::{string::String, vec::Vec};
use base64ct::{Base64, Encoding};
use hmac::{Hmac, KeyInit, Mac};
use sha2::{Digest, Sha256};
use subtle::ConstantTimeEq;
use zeroize::{Zeroize, Zeroizing};

/// Salt and derived keys for one account. Keep this record secret.
#[derive(Clone)]
pub struct Verifier {
    /// Unique salt supplied by the account service.
    pub salt: Vec<u8>,
    /// PBKDF2 work factor.
    pub iterations: u32,
    /// SHA-256 of the client key.
    pub stored_key: [u8; 32],
    /// Key to authenticate the server.
    pub server_key: [u8; 32],
}
impl Drop for Verifier {
    fn drop(&mut self) {
        self.server_key.zeroize();
        self.stored_key.zeroize();
    }
}

impl Verifier {
    /// Provision a record from an ASCII password and caller-generated salt.
    ///
    /// # Errors
    /// Rejects non-printable or empty passwords, empty salt and work factors below 4096.
    pub fn derive(password: &str, salt: &[u8], iterations: u32) -> Result<Self, Error> {
        Ok(keys(password, salt, iterations)?.0)
    }
}

pub fn ascii(s: &str) -> Result<(), Error> {
    for c in s.bytes() {
        if !(32..=126).contains(&c) {
            return Err(Error::Syntax);
        }
    }
    Ok(())
}

pub fn nonce(s: &str) -> Result<(), Error> {
    if s.is_empty() || s.contains([',', ' ']) {
        return Err(Error::Syntax);
    }
    ascii(s)
}

pub fn escape(s: &str) -> Result<String, Error> {
    ascii(s)?;
    Ok(s.replace('=', "=3D").replace(',', "=2C"))
}

pub fn unescape(s: &str) -> Result<String, Error> {
    ascii(s)?;
    if s.is_empty() {
        return Err(Error::Syntax);
    }
    for item in s.split('=').skip(1) {
        if !item.starts_with("2C") && !item.starts_with("3D") {
            return Err(Error::Syntax);
        }
    }
    Ok(s.replace("=2C", ",").replace("=3D", "="))
}

pub fn mac(key: &[u8; 32], msg: &[u8]) -> [u8; 32] {
    let mut block = [0u8; 64];
    block[..32].copy_from_slice(key);
    let mut h = Hmac::<Sha256>::new((&block).into());
    block.zeroize();
    h.update(msg);
    h.finalize().into_bytes().into()
}

pub fn keys(
    password: &str,
    salt: &[u8],
    iterations: u32,
) -> Result<(Verifier, Zeroizing<[u8; 32]>), Error> {
    ascii(password)?;
    if password.is_empty() || salt.is_empty() {
        return Err(Error::Syntax);
    }
    if iterations < 4096 {
        return Err(Error::Limit);
    }
    let mut salted = Zeroizing::new([0u8; 32]);
    pbkdf2::pbkdf2_hmac::<Sha256>(password.as_bytes(), salt, iterations, &mut *salted);
    let client = Zeroizing::new(mac(&salted, b"Client Key"));
    let stored_key = Sha256::digest(*client).into();
    let server_key = mac(&salted, b"Server Key");
    Ok((
        Verifier {
            salt: salt.to_vec(),
            iterations,
            stored_key,
            server_key,
        },
        client,
    ))
}

pub fn xor(mut key: [u8; 32], signature: [u8; 32]) -> [u8; 32] {
    for i in 0..32 {
        key[i] ^= signature[i];
    }
    key
}

pub fn check(actual: &[u8], expected: &[u8]) -> Result<(), Error> {
    if bool::from(actual.ct_eq(expected)) {
        Ok(())
    } else {
        Err(Error::InvalidProof)
    }
}

pub fn attributes<'a, const N: usize>(s: &'a str, names: &[u8; N]) -> Result<[&'a str; N], Error> {
    let mut fields = [""; N];
    let mut seen = [false; 128];
    let mut count = 0;
    for pair in s.split(',') {
        let (name, v) = pair.split_once('=').ok_or(Error::Syntax)?;
        if name.len() != 1 || v.is_empty() || v.contains('\0') {
            return Err(Error::Syntax);
        }
        let key = name.as_bytes()[0];
        if !key.is_ascii_alphabetic() || key == b'm' || seen[key as usize] {
            return Err(Error::Syntax);
        }
        seen[key as usize] = true;
        if count < N {
            if key != names[count] {
                return Err(Error::Syntax);
            }
            fields[count] = v;
        } else if b"nrsicpvae".contains(&key) {
            return Err(Error::Syntax);
        }
        count += 1;
    }
    if count < N {
        return Err(Error::Syntax);
    }
    Ok(fields)
}

pub fn decode(s: &str) -> Result<Vec<u8>, Error> {
    Base64::decode_vec(s).map_err(|_| Error::Syntax)
}

pub fn rounds(s: &str, limits: Limits) -> Result<u32, Error> {
    if s.starts_with(['0', '+']) {
        return Err(Error::Syntax);
    }
    let n = s.parse::<u32>().map_err(|_| Error::Syntax)?;
    if n > limits.iterations {
        return Err(Error::Limit);
    }
    Ok(n)
}

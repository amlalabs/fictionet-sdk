//! The TLS 1.3 key schedule (RFC 8446 section 7).
//!
//! The schedule runs through three stages, each holding one secret:
//! [`Early`], then [`Handshake`], then [`Master`]. Each stage derives its
//! traffic secrets from a transcript hash and gives way to the next. The
//! free functions turn a traffic secret into keys, IVs, Finished values,
//! ticket PSKs and exported keys.
//!
//! The functions return a `Result` because HKDF checks its lengths. Where
//! every input is a digest and the label is fixed, the check cannot fail.

use crate::{Error, Hash};

/// Fills `out` with HKDF-Expand-Label (RFC 8446 section 7.1) of `secret`.
///
/// # Errors
///
/// [`Error::Length`] when `label` is empty or longer than 249 bytes,
/// `context` is longer than 255 bytes, `out` is longer than 255 digests or
/// 65535 bytes, or `secret` is shorter than a digest.
pub fn expand_label<H: Hash>(
    secret: &[u8],
    label: &[u8],
    context: &[u8],
    out: &mut [u8],
) -> Result<(), Error> {
    // RFC 8446 section 7.1: the prefixed label has 7..255 bytes.
    if label.is_empty() || label.len() > 249 || context.len() > 255 {
        return Err(Error::Length);
    }
    let length = u16::try_from(out.len()).map_err(|_| Error::Length)?;
    // RFC 5869 section 2.3 bounds expansion to 255 hash outputs.
    if out.len() > H::LEN.checked_mul(255).ok_or(Error::Length)? {
        return Err(Error::Length);
    }
    let label_length = u8::try_from(label.len() + 6).map_err(|_| Error::Length)?;
    let context_length = u8::try_from(context.len()).map_err(|_| Error::Length)?;
    H::hkdf_expand(
        secret,
        &[
            &length.to_be_bytes(),
            &[label_length],
            b"tls13 ",
            label,
            &[context_length],
            context,
        ],
        out,
    )
}

/// Returns Derive-Secret (RFC 8446 section 7.1): one digest expanded from
/// `secret` with `label` and the transcript hash.
///
/// # Errors
///
/// [`Error::Length`] when `label` is empty or longer than 249 bytes.
pub fn derive_secret<H: Hash>(
    secret: &H::Out,
    label: &[u8],
    transcript: &H::Out,
) -> Result<H::Out, Error> {
    let mut out = H::ZERO;
    expand_label::<H>(secret.as_ref(), label, transcript.as_ref(), out.as_mut())?;
    Ok(out)
}

/// The Early Secret, the first stage of the schedule.
#[derive(Clone)]
pub struct Early<H: Hash>(H::Out);

impl<H: Hash> Early<H> {
    /// Extracts the Early Secret from `psk`, or from a digest of zeros when
    /// there is no pre-shared key.
    #[must_use]
    pub fn new(psk: Option<&[u8]>) -> Self {
        let zero = H::ZERO;
        Self(H::hkdf_extract(
            zero.as_ref(),
            psk.unwrap_or_else(|| zero.as_ref()),
        ))
    }

    /// Returns the binder key: for an external PSK when `external` is true,
    /// otherwise for a resumption PSK.
    ///
    /// # Errors
    ///
    /// None in practice: see the module docs.
    pub fn binder_key(&self, external: bool) -> Result<H::Out, Error> {
        let label: &[u8] = if external {
            b"ext binder"
        } else {
            b"res binder"
        };
        derive_secret::<H>(&self.0, label, &H::new().finish())
    }

    /// Returns the client early traffic secret for 0-RTT data.
    ///
    /// # Errors
    ///
    /// None in practice: see the module docs.
    pub fn client_early_traffic(&self, transcript: &H::Out) -> Result<H::Out, Error> {
        derive_secret::<H>(&self.0, b"c e traffic", transcript)
    }

    /// Returns the early exporter master secret.
    ///
    /// # Errors
    ///
    /// None in practice: see the module docs.
    pub fn early_exporter(&self, transcript: &H::Out) -> Result<H::Out, Error> {
        derive_secret::<H>(&self.0, b"e exp master", transcript)
    }

    /// Moves to the Handshake Secret, mixing in the key exchange's `shared`
    /// secret.
    ///
    /// # Errors
    ///
    /// None in practice: see the module docs.
    pub fn handshake(self, shared: &[u8]) -> Result<Handshake<H>, Error> {
        let salt = derive_secret::<H>(&self.0, b"derived", &H::new().finish())?;
        Ok(Handshake(H::hkdf_extract(salt.as_ref(), shared)))
    }
}

/// The Handshake Secret, the second stage of the schedule.
#[derive(Clone)]
pub struct Handshake<H: Hash>(H::Out);

impl<H: Hash> Handshake<H> {
    /// Returns the client handshake traffic secret.
    ///
    /// # Errors
    ///
    /// None in practice: see the module docs.
    pub fn client_traffic(&self, transcript: &H::Out) -> Result<H::Out, Error> {
        derive_secret::<H>(&self.0, b"c hs traffic", transcript)
    }

    /// Returns the server handshake traffic secret.
    ///
    /// # Errors
    ///
    /// None in practice: see the module docs.
    pub fn server_traffic(&self, transcript: &H::Out) -> Result<H::Out, Error> {
        derive_secret::<H>(&self.0, b"s hs traffic", transcript)
    }

    /// Moves to the Master Secret.
    ///
    /// # Errors
    ///
    /// None in practice: see the module docs.
    pub fn master(self) -> Result<Master<H>, Error> {
        let salt = derive_secret::<H>(&self.0, b"derived", &H::new().finish())?;
        Ok(Master(H::hkdf_extract(salt.as_ref(), H::ZERO.as_ref())))
    }
}

/// The Master Secret, the last stage of the schedule.
#[derive(Clone)]
pub struct Master<H: Hash>(H::Out);

impl<H: Hash> Master<H> {
    /// Returns the client application traffic secret.
    ///
    /// # Errors
    ///
    /// None in practice: see the module docs.
    pub fn client_traffic(&self, transcript: &H::Out) -> Result<H::Out, Error> {
        derive_secret::<H>(&self.0, b"c ap traffic", transcript)
    }

    /// Returns the server application traffic secret.
    ///
    /// # Errors
    ///
    /// None in practice: see the module docs.
    pub fn server_traffic(&self, transcript: &H::Out) -> Result<H::Out, Error> {
        derive_secret::<H>(&self.0, b"s ap traffic", transcript)
    }

    /// Returns the exporter master secret.
    ///
    /// # Errors
    ///
    /// None in practice: see the module docs.
    pub fn exporter(&self, transcript: &H::Out) -> Result<H::Out, Error> {
        derive_secret::<H>(&self.0, b"exp master", transcript)
    }

    /// Returns the resumption master secret.
    ///
    /// # Errors
    ///
    /// None in practice: see the module docs.
    pub fn resumption(&self, transcript: &H::Out) -> Result<H::Out, Error> {
        derive_secret::<H>(&self.0, b"res master", transcript)
    }
}

/// Returns the record key and IV for a traffic secret
/// (RFC 8446 section 7.3).
///
/// # Errors
///
/// [`Error::Length`] when `KEY` is longer than 255 digests.
pub fn traffic_keys<H: Hash, const KEY: usize>(
    secret: &H::Out,
) -> Result<([u8; KEY], [u8; 12]), Error> {
    let mut key = [0; KEY];
    let mut iv = [0; 12];
    expand_label::<H>(secret.as_ref(), b"key", &[], &mut key)?;
    expand_label::<H>(secret.as_ref(), b"iv", &[], &mut iv)?;
    Ok((key, iv))
}

/// Returns the next application traffic secret after a key update
/// (RFC 8446 section 7.2).
///
/// # Errors
///
/// None in practice: see the module docs.
pub fn next_traffic_secret<H: Hash>(secret: &H::Out) -> Result<H::Out, Error> {
    let mut out = H::ZERO;
    expand_label::<H>(secret.as_ref(), b"traffic upd", &[], out.as_mut())?;
    Ok(out)
}

/// Returns the key a Finished message is computed under
/// (RFC 8446 section 4.4.4).
///
/// # Errors
///
/// None in practice: see the module docs.
pub fn finished_key<H: Hash>(secret: &H::Out) -> Result<H::Out, Error> {
    let mut out = H::ZERO;
    expand_label::<H>(secret.as_ref(), b"finished", &[], out.as_mut())?;
    Ok(out)
}

/// Returns the `verify_data` of a Finished message: the HMAC of the
/// transcript hash under the finished key of a handshake traffic `secret`
/// (RFC 8446 section 4.4.4).
///
/// # Errors
///
/// None in practice: see the module docs.
pub fn verify_data<H: Hash>(secret: &H::Out, transcript: &H::Out) -> Result<H::Out, Error> {
    let key = finished_key::<H>(secret)?;
    Ok(H::hmac(key.as_ref(), &[transcript.as_ref()]))
}

/// Returns the PSK for a session ticket, from the resumption master secret
/// and the ticket's nonce (RFC 8446 section 4.6.1).
///
/// # Errors
///
/// [`Error::Length`] when `ticket_nonce` is longer than 255 bytes.
pub fn ticket_psk<H: Hash>(resumption: &H::Out, ticket_nonce: &[u8]) -> Result<H::Out, Error> {
    let mut out = H::ZERO;
    expand_label::<H>(
        resumption.as_ref(),
        b"resumption",
        ticket_nonce,
        out.as_mut(),
    )?;
    Ok(out)
}

/// Fills `out` with an exported key (RFC 8446 section 7.5) from an exporter
/// master `secret`, with `label` and `context`.
///
/// # Errors
///
/// [`Error::Length`] when `label` is empty or longer than 249 bytes, or
/// `out` is longer than 255 digests or 65535 bytes.
pub fn export<H: Hash>(
    secret: &H::Out,
    label: &[u8],
    context: &[u8],
    out: &mut [u8],
) -> Result<(), Error> {
    let secret = derive_secret::<H>(secret, label, &H::new().finish())?;
    let mut hash = H::new();
    hash.update(context);
    expand_label::<H>(secret.as_ref(), b"exporter", hash.finish().as_ref(), out)
}

/// Returns the AEAD nonce for a record: the IV XOR the 64-bit record
/// sequence number, left-padded to 12 bytes (RFC 8446 section 5.3).
#[must_use]
pub fn nonce(iv: &[u8; 12], sequence: u64) -> [u8; 12] {
    // RFC 8446 section 5.3: left-pad the 64-bit sequence to the 12-byte IV.
    let mut out = *iv;
    for (byte, counter) in out.iter_mut().skip(4).zip(sequence.to_be_bytes()) {
        *byte ^= counter;
    }
    out
}

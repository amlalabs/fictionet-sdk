use crate::{Error, Hash};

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

pub fn derive_secret<H: Hash>(
    secret: &H::Out,
    label: &[u8],
    transcript: &H::Out,
) -> Result<H::Out, Error> {
    let mut out = H::ZERO;
    expand_label::<H>(secret.as_ref(), label, transcript.as_ref(), out.as_mut())?;
    Ok(out)
}

#[derive(Clone)]
pub struct Early<H: Hash>(H::Out);

impl<H: Hash> Early<H> {
    pub fn new(psk: Option<&[u8]>) -> Self {
        let zero = H::ZERO;
        Self(H::hkdf_extract(
            zero.as_ref(),
            match psk {
                Some(secret) => secret,
                None => zero.as_ref(),
            },
        ))
    }

    pub fn binder_key(&self, external: bool) -> Result<H::Out, Error> {
        let label: &[u8] = if external {
            b"ext binder"
        } else {
            b"res binder"
        };
        derive_secret::<H>(&self.0, label, &H::new().finish())
    }

    pub fn client_early_traffic(&self, transcript: &H::Out) -> Result<H::Out, Error> {
        derive_secret::<H>(&self.0, b"c e traffic", transcript)
    }

    pub fn early_exporter(&self, transcript: &H::Out) -> Result<H::Out, Error> {
        derive_secret::<H>(&self.0, b"e exp master", transcript)
    }

    pub fn handshake(self, shared: &[u8]) -> Result<Handshake<H>, Error> {
        let salt = derive_secret::<H>(&self.0, b"derived", &H::new().finish())?;
        Ok(Handshake(H::hkdf_extract(salt.as_ref(), shared)))
    }
}

#[derive(Clone)]
pub struct Handshake<H: Hash>(H::Out);

impl<H: Hash> Handshake<H> {
    pub fn client_traffic(&self, transcript: &H::Out) -> Result<H::Out, Error> {
        derive_secret::<H>(&self.0, b"c hs traffic", transcript)
    }

    pub fn server_traffic(&self, transcript: &H::Out) -> Result<H::Out, Error> {
        derive_secret::<H>(&self.0, b"s hs traffic", transcript)
    }

    pub fn master(self) -> Result<Master<H>, Error> {
        let salt = derive_secret::<H>(&self.0, b"derived", &H::new().finish())?;
        Ok(Master(H::hkdf_extract(salt.as_ref(), H::ZERO.as_ref())))
    }
}

#[derive(Clone)]
pub struct Master<H: Hash>(H::Out);

impl<H: Hash> Master<H> {
    pub fn client_traffic(&self, transcript: &H::Out) -> Result<H::Out, Error> {
        derive_secret::<H>(&self.0, b"c ap traffic", transcript)
    }

    pub fn server_traffic(&self, transcript: &H::Out) -> Result<H::Out, Error> {
        derive_secret::<H>(&self.0, b"s ap traffic", transcript)
    }

    pub fn exporter(&self, transcript: &H::Out) -> Result<H::Out, Error> {
        derive_secret::<H>(&self.0, b"exp master", transcript)
    }

    pub fn resumption(&self, transcript: &H::Out) -> Result<H::Out, Error> {
        derive_secret::<H>(&self.0, b"res master", transcript)
    }
}

pub fn traffic_keys<H: Hash, const KEY: usize>(
    secret: &H::Out,
) -> Result<([u8; KEY], [u8; 12]), Error> {
    let mut key = [0; KEY];
    let mut iv = [0; 12];
    expand_label::<H>(secret.as_ref(), b"key", &[], &mut key)?;
    expand_label::<H>(secret.as_ref(), b"iv", &[], &mut iv)?;
    Ok((key, iv))
}

pub fn next_traffic_secret<H: Hash>(secret: &H::Out) -> Result<H::Out, Error> {
    let mut out = H::ZERO;
    expand_label::<H>(secret.as_ref(), b"traffic upd", &[], out.as_mut())?;
    Ok(out)
}

pub fn finished_key<H: Hash>(secret: &H::Out) -> Result<H::Out, Error> {
    let mut out = H::ZERO;
    expand_label::<H>(secret.as_ref(), b"finished", &[], out.as_mut())?;
    Ok(out)
}

pub fn verify_data<H: Hash>(secret: &H::Out, transcript: &H::Out) -> Result<H::Out, Error> {
    let key = finished_key::<H>(secret)?;
    Ok(H::hmac(key.as_ref(), &[transcript.as_ref()]))
}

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

pub fn nonce(iv: &[u8; 12], sequence: u64) -> [u8; 12] {
    // RFC 8446 section 5.3: left-pad the 64-bit sequence to the 12-byte IV.
    let mut out = *iv;
    for (byte, counter) in out.iter_mut().skip(4).zip(sequence.to_be_bytes()) {
        *byte ^= counter;
    }
    out
}

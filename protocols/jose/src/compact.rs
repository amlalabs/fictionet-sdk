use crate::Error;

/// Size of a raw Ed25519 signature in octets.
pub const SIGNATURE_BYTES: usize = 64;

/// Canonical unpadded base64url over caller-owned buffers.
pub trait Base64Url {
    /// Decodes a complete segment and returns the initialized output length.
    ///
    /// # Errors
    ///
    /// Returns an error for invalid encoding or insufficient output capacity.
    fn decode(input: &[u8], output: &mut [u8]) -> Result<usize, Error>;

    /// Encodes all input octets and returns the initialized output length.
    ///
    /// # Errors
    ///
    /// Returns an error for insufficient output capacity.
    fn encode(input: &[u8], output: &mut [u8]) -> Result<usize, Error>;
}

/// The two separator positions in a compact serialization.
#[derive(Clone, Copy, Debug)]
pub struct Compact {
    first: usize,
    second: usize,
}

const fn find_dot(wire: &[u8], start: usize) -> usize {
    let mut at = start;
    while at < wire.len() {
        if wire[at] == b'.' {
            return at;
        }
        at += 1;
    }
    wire.len()
}

impl Compact {
    /// Finds exactly two separators. Empty segments are allowed by framing.
    ///
    /// # Errors
    ///
    /// Returns an error when the serialization lacks exactly two periods.
    pub const fn split(wire: &[u8]) -> Result<Self, Error> {
        let first = find_dot(wire, 0);
        if first == wire.len() {
            return Err(Error::Compact);
        }
        let second = find_dot(wire, first + 1);
        if second == wire.len() {
            return Err(Error::Compact);
        }
        if find_dot(wire, second + 1) != wire.len() {
            return Err(Error::Compact);
        }
        Ok(Self { first, second })
    }

    /// The end of the protected header segment, excluding its delimiter.
    #[must_use]
    pub const fn header_end(self) -> usize {
        self.first
    }

    /// The end of the signing input, excluding the signature delimiter.
    #[must_use]
    pub const fn signing_end(self) -> usize {
        self.second
    }
}

/// Decoded lengths and signature from a compact JWS.
///
/// The protected header and payload occupy prefixes of the caller's output
/// buffers. The signing input occupies a prefix of the original wire bytes.
#[derive(Clone, Copy, Debug)]
pub struct DecodedJws {
    /// Length of the decoded protected JSON header.
    pub header_bytes: usize,
    /// Length of the decoded payload.
    pub payload_bytes: usize,
    /// End of the signing input in the original wire bytes.
    pub signing_end: usize,
    /// The raw Ed25519 signature.
    pub signature: [u8; SIGNATURE_BYTES],
}

/// Decodes the compact wire envelope. The output slice lengths set the
/// decoded header and payload capacities. Validate the protected header
/// before using the returned signature and signing input.
///
/// # Errors
///
/// Returns an error for an invalid envelope, segment encoding, signature
/// size, or insufficient buffer capacity. Output may be modified on error.
pub fn decode_jws<B: Base64Url>(
    wire: &[u8],
    header: &mut [u8],
    payload: &mut [u8],
) -> Result<DecodedJws, Error> {
    let layout = Compact::split(wire)?;
    let mut signature = [0; SIGNATURE_BYTES];
    let sig_bytes = B::decode(&wire[layout.second + 1..], &mut signature)?;
    if sig_bytes != SIGNATURE_BYTES {
        return Err(Error::Signature);
    }
    let header_bytes = B::decode(&wire[..layout.first], header)?;
    let payload_bytes = B::decode(&wire[layout.first + 1..layout.second], payload)?;
    Ok(DecodedJws {
        header_bytes,
        payload_bytes,
        signing_end: layout.second,
        signature,
    })
}

const fn add_delimiter(output: &mut [u8], at: usize) -> Result<usize, Error> {
    if at >= output.len() {
        return Err(Error::Capacity);
    }
    output[at] = b'.';
    Ok(at + 1)
}

fn append_segment<B: Base64Url>(
    bytes: &[u8],
    output: &mut [u8],
    delimiter: usize,
) -> Result<usize, Error> {
    let start = add_delimiter(output, delimiter)?;
    let written = B::encode(bytes, &mut output[start..])?;
    Ok(start + written)
}

/// Emits the exact signing input from protected header JSON and payload
/// octets. Pass the returned prefix to the signing implementation.
///
/// # Errors
///
/// Returns an error if the output buffer is too small.
pub fn encode_signing_input<B: Base64Url>(
    header: &[u8],
    payload: &[u8],
    output: &mut [u8],
) -> Result<usize, Error> {
    let header_end = B::encode(header, output)?;
    append_segment::<B>(payload, output, header_end)
}

/// Emits a compact JWS from pre-serialized protected header JSON, payload,
/// and its signature. The signature covers the output of
/// [`encode_signing_input`].
///
/// # Errors
///
/// Returns an error if the output buffer is too small. Output may be
/// modified on error.
pub fn encode_jws<B: Base64Url>(
    header: &[u8],
    payload: &[u8],
    signature: &[u8; SIGNATURE_BYTES],
    output: &mut [u8],
) -> Result<usize, Error> {
    let signing_end = encode_signing_input::<B>(header, payload, output)?;
    append_segment::<B>(signature, output, signing_end)
}

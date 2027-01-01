#![no_std]
//! The key derivations TLS, QUIC and SSH share, written once over any hash.
//!
//! The spec is `rfc/crypto` (`CryptoSpec`): HMAC (RFC 2104
//! section 2), HKDF (RFC 5869 section 2), HKDF-Expand-Label (RFC 8446 7.1),
//! the record and packet nonce (RFC 8446 5.3, RFC 9001 5.3) and the SSH key
//! derivation (RFC 4253 7.2); the TLS 1.3 key schedule built on them is in
//! [`tls13`]. Every function is generic over [`IncrementalHash`], so its proof
//! holds for every hash that computes its specification. The hash itself is a
//! parameter: nothing here calls a hash library.

mod sha1;
mod sha256;
mod sha512;
pub mod tls13;

pub use sha1::{Sha1, Sha1State};
pub use sha256::{Sha256, Sha256State};
pub use sha512::{Sha384, Sha384State, Sha512, Sha512State};

/// A hash function H fed in pieces (RFC 2104 section 2).
///
/// `update` absorbs octets, and `finish` writes the digest of everything
/// absorbed. The constructions here need `OUT <= BLOCK <= MAX_BLOCK`; every hash the
/// protocols name meets it (SHA-1 and SHA-256: 20 or 32 of 64; SHA-384 and
/// SHA-512: 48 or 64 of 128).
pub trait IncrementalHash {
    /// L, the digest length in octets.
    const OUT: usize;
    /// B, the block length in octets.
    const BLOCK: usize;
    /// A hash in progress: what it has absorbed so far.
    type State;
    /// A state that has absorbed nothing.
    fn start() -> Self::State;
    /// Absorbs `data` after what `state` has absorbed.
    fn update(state: &mut Self::State, data: &[u8]);
    /// Writes the digest into `out`, which has `OUT` octets.
    fn finish(state: Self::State, out: &mut [u8]);
}

/// The largest block of a hash these constructions take: SHA-384's and
/// SHA-512's 128 octets.
pub const MAX_BLOCK: usize = 128;

/// An input outside the domain its RFC defines the function on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Refused;

/// Writes `src` into `dst` from position `at`.
const fn put(dst: &mut [u8], at: usize, src: &[u8]) {
    let mut i = 0;
    while i < src.len() {
        dst[at + i] = src[i];
        i += 1;
    }
}

/// XORs the first `n` octets of `pad` with `byte`.
const fn xor_pad(pad: &mut [u8; MAX_BLOCK], n: usize, byte: u8) {
    let mut i = 0;
    while i < n {
        pad[i] ^= byte;
        i += 1;
    }
}

/// RFC 2104 section 2 step (1): K0, the key padded with zeros to B octets; a
/// key longer than B octets is hashed first (sections 2 and 3).
fn hmac_key<H: IncrementalHash>(key: &[u8]) -> [u8; MAX_BLOCK] {
    let mut k0 = [0u8; MAX_BLOCK];
    if key.len() > H::BLOCK {
        let mut state = H::start();
        H::update(&mut state, key);
        H::finish(state, &mut k0[..H::OUT]);
    } else {
        put(&mut k0, 0, key);
    }
    k0
}

/// RFC 2104 section 2 steps (2) and (3): a hash state that has absorbed
/// K0 XOR ipad, ready for the text.
fn hmac_start<H: IncrementalHash>(k0: &[u8; MAX_BLOCK]) -> H::State {
    let mut pad = *k0;
    xor_pad(&mut pad, H::BLOCK, 0x36);
    let mut state = H::start();
    H::update(&mut state, &pad[..H::BLOCK]);
    state
}

/// RFC 2104 section 2 steps (4) to (7): the inner digest, then
/// H(K0 XOR opad, inner digest) into `out` (`OUT` octets).
fn hmac_finish<H: IncrementalHash>(k0: &[u8; MAX_BLOCK], inner: H::State, out: &mut [u8]) {
    let mut digest = [0u8; MAX_BLOCK];
    H::finish(inner, &mut digest[..H::OUT]);
    let mut pad = *k0;
    xor_pad(&mut pad, H::BLOCK, 0x5c);
    let mut state = H::start();
    H::update(&mut state, &pad[..H::BLOCK]);
    H::update(&mut state, &digest[..H::OUT]);
    H::finish(state, out);
}

/// RFC 2104 section 2: HMAC(key, text) into `out`, which has `OUT` octets.
pub fn hmac<H: IncrementalHash>(key: &[u8], text: &[u8], out: &mut [u8]) {
    let k0 = hmac_key::<H>(key);
    let mut state = hmac_start::<H>(&k0);
    H::update(&mut state, text);
    hmac_finish::<H>(&k0, state, out);
}

/// RFC 5869 2.2: PRK = HMAC(salt, IKM) into `out` (`OUT` octets). An absent
/// salt is `OUT` zero octets.
pub fn hkdf_extract<H: IncrementalHash>(salt: Option<&[u8]>, ikm: &[u8], out: &mut [u8]) {
    if let Some(salt) = salt {
        hmac::<H>(salt, ikm, out);
    } else {
        let zeros = [0u8; MAX_BLOCK];
        hmac::<H>(&zeros[..H::OUT], ikm, out);
    }
}

/// RFC 5869 2.3: the first `out.len()` octets of T(1) | T(2) | ..., with
/// T(i) = HMAC(PRK, T(i-1) | info | i). Refused when more than 255 blocks
/// would be needed.
///
/// # Errors
///
/// `Refused` when `out` is longer than 255 * `H::OUT` octets. `out` is then
/// unchanged.
pub fn hkdf_expand<H: IncrementalHash>(
    prk: &[u8],
    info: &[u8],
    out: &mut [u8],
) -> Result<(), Refused> {
    if out.len() > 255 * H::OUT {
        return Err(Refused);
    }
    let k0 = hmac_key::<H>(prk);
    // T(i - 1): its first `previous` octets (none before T(1)).
    let mut t = [0u8; MAX_BLOCK];
    let mut previous = 0;
    let mut done = 0;
    let mut block: usize = 1;
    while done < out.len() {
        let left = out.len() - done;
        let take = if left < H::OUT { left } else { H::OUT };
        let mut state = hmac_start::<H>(&k0);
        H::update(&mut state, &t[..previous]);
        H::update(&mut state, info);
        let counter = [block as u8];
        H::update(&mut state, &counter);
        hmac_finish::<H>(&k0, state, &mut t[..H::OUT]);
        previous = H::OUT;
        put(out, done, &t[..take]);
        done += take;
        block += 1;
    }
    Ok(())
}

/// RFC 8446 7.1: "tls13 ", the prefix of every `HkdfLabel` label.
const TLS13_PREFIX: [u8; 6] = *b"tls13 ";

/// The longest `HkdfLabel`: a two-octet length, a label of 6 + 249 octets and a
/// context of 255, each after its one-octet length (RFC 8446 7.1).
const MAX_HKDF_LABEL: usize = 2 + 1 + 6 + 249 + 1 + 255;

/// RFC 8446 7.1: HKDF-Expand-Label into `out`.
///
/// HKDF-Expand-Label(Secret, Label, Context, Length) =
/// HKDF-Expand(Secret, `HkdfLabel`, Length), with Length = `out.len()`.
/// Refused outside `HkdfLabel`'s bounds (Label of 1 to 249 octets, Context of
/// at most 255, Length a uint16) and HKDF-Expand's.
///
/// # Errors
///
/// `Refused` when `label` is empty or longer than 249 octets, when `context`
/// is longer than 255 octets, when `out` is longer than 65535 octets, or when
/// `hkdf_expand` refuses `out` (longer than 255 * `H::OUT` octets).
pub fn expand_label<H: IncrementalHash>(
    secret: &[u8],
    label: &[u8],
    context: &[u8],
    out: &mut [u8],
) -> Result<(), Refused> {
    if label.is_empty() {
        return Err(Refused);
    }
    if label.len() > 249 {
        return Err(Refused);
    }
    if context.len() > 255 {
        return Err(Refused);
    }
    if out.len() > 0xffff {
        return Err(Refused);
    }
    let mut info = [0u8; MAX_HKDF_LABEL];
    info[0] = (out.len() >> 8) as u8;
    info[1] = out.len() as u8;
    info[2] = (TLS13_PREFIX.len() + label.len()) as u8;
    put(&mut info, 3, &TLS13_PREFIX);
    put(&mut info, 9, label);
    let at = 9 + label.len();
    info[at] = context.len() as u8;
    put(&mut info, at + 1, context);
    hkdf_expand::<H>(secret, &info[..at + 1 + context.len()], out)
}

/// RFC 8446 5.3, RFC 9001 5.3: the nonce of record or packet number `n`, which
/// is `n` big-endian, left-padded with zeros to the length of `iv`, XOR `iv`.
/// `out` has the length of `iv`.
pub const fn xor_nonce(iv: &[u8], n: u64, out: &mut [u8]) {
    let mut i = 0;
    while i < iv.len() {
        out[i] = iv[i] ^ octet(n, iv.len() - 1 - i);
        i += 1;
    }
}

/// The octet of `n` written big-endian that is `from_right` octets from the
/// right: zero past the eighth.
const fn octet(n: u64, from_right: usize) -> u8 {
    if from_right < 8 {
        (n >> (8 * from_right)) as u8
    } else {
        0
    }
}

/// RFC 4253 7.2: the six values an SSH key exchange derives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SshKeyUse {
    /// Initial IV client to server, "A".
    IvClientToServer,
    /// Initial IV server to client, "B".
    IvServerToClient,
    /// Encryption key client to server, "C".
    EncClientToServer,
    /// Encryption key server to client, "D".
    EncServerToClient,
    /// Integrity key client to server, "E".
    MacClientToServer,
    /// Integrity key server to client, "F".
    MacServerToClient,
}

impl SshKeyUse {
    /// RFC 4253 7.2: "the single character A, ASCII 65", and so on to "F".
    const fn letter(self) -> u8 {
        match self {
            Self::IvClientToServer => 65,
            Self::IvServerToClient => 66,
            Self::EncClientToServer => 67,
            Self::EncServerToClient => 68,
            Self::MacClientToServer => 69,
            Self::MacServerToClient => 70,
        }
    }
}

/// RFC 4253 7.2: the SSH key for `key_use` into `out`.
///
/// The key is taken from the start of K1 | K2 | ..., with
/// K1 = HASH(K | H | X | `session_id`) and
/// Kj = HASH(K | H | K1 | ... | K(j-1)). `k` is the shared secret K already
/// encoded as an mpint, `h` the exchange hash H.
pub fn ssh_key<H: IncrementalHash>(
    k: &[u8],
    h: &[u8],
    key_use: SshKeyUse,
    session_id: &[u8],
    out: &mut [u8],
) {
    let mut t = [0u8; MAX_BLOCK];
    let mut done = 0;
    while done < out.len() {
        let left = out.len() - done;
        let take = if left < H::OUT { left } else { H::OUT };
        let mut state = H::start();
        H::update(&mut state, k);
        H::update(&mut state, h);
        if done == 0 {
            let letter = [key_use.letter()];
            H::update(&mut state, &letter);
            H::update(&mut state, session_id);
        } else {
            H::update(&mut state, &out[..done]);
        }
        H::finish(state, &mut t[..H::OUT]);
        put(out, done, &t[..take]);
        done += take;
    }
}

//! The key exchange's arithmetic: the two groups, the hashes, the keys drawn
//! from them (RFC 4253 sections 7.2 and 8) and Ed25519 keys (RFC 8709).

use ed25519_dalek::{Signature, Signer, SigningKey, Verifier, VerifyingKey};
use fictionet_engine_ssh::{Group, HashAlg};
use num_bigint::BigUint;
use sha1::Sha1;
use sha2::{Digest, Sha256};

use super::fields::{Reader, Writer};

/// The only host and user key algorithm here.
pub const ED25519: &[u8] = b"ssh-ed25519";

/// The key exchange methods, in the order that every server here likes them.
pub const KEXES: [&str; 3] = [
    "diffie-hellman-group14-sha256",
    "diffie-hellman-group14-sha1",
    "diffie-hellman-group1-sha1",
];

/// RFC 2409 section 6.2: the prime of Oakley group 2.
const PRIME_1: &[u8] = b"\
FFFFFFFFFFFFFFFFC90FDAA22168C234C4C6628B80DC1CD129024E088A67CC74\
020BBEA63B139B22514A08798E3404DDEF9519B3CD3A431B302B0A6DF25F1437\
4FE1356D6D51C245E485B576625E7EC6F44C42E9A637ED6B0BFF5CB6F406B7ED\
EE386BFB5A899FA5AE9F24117C4B1FE649286651ECE65381FFFFFFFFFFFFFFFF";

/// RFC 3526 section 3: the prime of Oakley group 14.
const PRIME_14: &[u8] = b"\
FFFFFFFFFFFFFFFFC90FDAA22168C234C4C6628B80DC1CD129024E088A67CC74\
020BBEA63B139B22514A08798E3404DDEF9519B3CD3A431B302B0A6DF25F1437\
4FE1356D6D51C245E485B576625E7EC6F44C42E9A637ED6B0BFF5CB6F406B7ED\
EE386BFB5A899FA5AE9F24117C4B1FE649286651ECE45B3DC2007CB8A163BF05\
98DA48361C55D39A69163FA8FD24CF5F83655D23DCA3AD961C62F356208552BB\
9ED529077096966D670C354E4ABC9804F1746C08CA18217C32905E462E36CE3B\
E39E772C180E86039B2783A2EC07A28FB5C55DF06F4C52C9DE2BCBF695581718\
3995497CEA956AE515D2261898FA051015728E5A8AACAA68FFFFFFFFFFFFFFFF";

/// The group's prime.
pub fn prime(group: Group) -> BigUint {
    let digits = match group {
        Group::One => PRIME_1,
        Group::Fourteen => PRIME_14,
    };
    BigUint::parse_bytes(digits, 16).expect("hexadecimal digits")
}

/// `base` to the power of the secret `exponent` in `group`.
pub fn power(group: Group, base: &BigUint, exponent: &[u8; 32]) -> BigUint {
    base.modpow(&BigUint::from_bytes_be(exponent), &prime(group))
}

/// What the side with the secret `exponent` sends: the generator is 2.
pub fn public(group: Group, exponent: &[u8; 32]) -> BigUint {
    power(group, &BigUint::from(2u8), exponent)
}

pub fn hash(alg: HashAlg, octets: &[u8]) -> Vec<u8> {
    match alg {
        HashAlg::Sha1 => Sha1::digest(octets).to_vec(),
        HashAlg::Sha256 => Sha256::digest(octets).to_vec(),
    }
}

/// What one exchange agreed on.
#[derive(Clone)]
pub struct Agreed {
    pub alg: HashAlg,
    pub shared: BigUint,
    pub hash: Vec<u8>,
    pub session: Vec<u8>,
}

impl Agreed {
    /// RFC 4253 section 7.2: `len` octets of the key named by `letter`.
    pub fn key(&self, letter: u8, len: usize) -> Vec<u8> {
        let head = Writer::default().mpint(&self.shared).raw(&self.hash);
        let first = head.clone().byte(letter).raw(&self.session);
        let mut key = hash(self.alg, &first.0);
        while key.len() < len {
            let more = hash(self.alg, &head.clone().raw(&key).0);
            key.extend(more);
        }
        key.truncate(len);
        key
    }
}

/// The public key as SSH writes it.
pub fn blob(key: &VerifyingKey) -> Vec<u8> {
    Writer::default().string(ED25519).string(key.as_bytes()).0
}

/// The signature over `octets` as SSH writes it.
pub fn sign(key: &SigningKey, octets: &[u8]) -> Vec<u8> {
    let signature = key.sign(octets).to_bytes();
    Writer::default().string(ED25519).string(&signature).0
}

/// Whether `signature` is that of the key `blob` over `octets`.
pub fn verify(blob: &[u8], octets: &[u8], signature: &[u8]) -> bool {
    let read = |octets| {
        let mut fields = Reader(octets);
        fields.string().filter(|&name| name == ED25519)?;
        fields.last()
    };
    let key = read(blob).and_then(|key| VerifyingKey::try_from(key).ok());
    let signature = read(signature).and_then(|octets| Signature::from_slice(octets).ok());
    match (key, signature) {
        (Some(key), Some(signature)) => key.verify(octets, &signature).is_ok(),
        _ => false,
    }
}

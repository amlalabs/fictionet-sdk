use fictionet_crypto::{Hash as CryptoHash, Sha256, Sha384, tls13};
use fictionet_engine_tls::exporter::{Digest, Hash, Hkdf};

/// Computes exporter hashes and expansions with the shared crypto primitives.
pub struct Crypto;

fn hash<H: CryptoHash>(bytes: &[u8]) -> H::Out {
    let mut digest = H::new();
    digest.update(bytes);
    digest.finish()
}

fn expand_digest<H: CryptoHash>(secret: &[u8], label: &[u8], context: &[u8]) -> H::Out {
    let mut out = H::ZERO;
    tls13::expand_label::<H>(secret, label, context, out.as_mut()).unwrap();
    out
}

impl Hkdf for Crypto {
    fn hash(&self, algo: Hash, bytes: &[u8]) -> Digest {
        match algo {
            Hash::Sha256 => Digest::Sha256(hash::<Sha256>(bytes)),
            Hash::Sha384 => Digest::Sha384(hash::<Sha384>(bytes)),
        }
    }

    fn expand_digest(&self, algo: Hash, secret: &[u8], label: &[u8], context: &[u8]) -> Digest {
        match algo {
            Hash::Sha256 => Digest::Sha256(expand_digest::<Sha256>(secret, label, context)),
            Hash::Sha384 => Digest::Sha384(expand_digest::<Sha384>(secret, label, context)),
        }
    }

    fn expand(
        &self,
        algo: Hash,
        secret: &[u8],
        label: &[u8],
        context: &[u8],
        length: usize,
    ) -> Vec<u8> {
        let mut out = vec![0; length];
        match algo {
            Hash::Sha256 => {
                tls13::expand_label::<Sha256>(secret, label, context, &mut out).unwrap();
            }
            Hash::Sha384 => {
                tls13::expand_label::<Sha384>(secret, label, context, &mut out).unwrap();
            }
        }
        out
    }
}

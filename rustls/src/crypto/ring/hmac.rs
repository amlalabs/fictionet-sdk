#![allow(clippy::duplicate_mod)]

use super::ring_like;
use crate::crypto;

pub(crate) static HMAC_SHA256: Hmac = Hmac(&ring_like::hmac::HMAC_SHA256);
pub(crate) static HMAC_SHA384: Hmac = Hmac(&ring_like::hmac::HMAC_SHA384);
#[allow(dead_code)] // Only used for the TLS 1.2 PRF test.
pub(crate) static HMAC_SHA512: Hmac = Hmac(&ring_like::hmac::HMAC_SHA512);

pub(crate) struct Hmac(&'static ring_like::hmac::Algorithm);

impl crypto::hmac::Hmac for Hmac {
    fn sign_concat(
        &self,
        key: &[u8],
        first: &[u8],
        middle: &[&[u8]],
        last: &[u8],
    ) -> crypto::hmac::Tag {
        let key = ring_like::hmac::Key::new(*self.0, key);
        let mut ctx = ring_like::hmac::Context::with_key(&key);
        ctx.update(first);
        for part in middle {
            ctx.update(part);
        }
        ctx.update(last);
        crypto::hmac::Tag::new(ctx.sign().as_ref())
    }

    fn hash_output_len(&self) -> usize {
        self.0.digest_algorithm().output_len()
    }

    fn fips(&self) -> bool {
        super::fips()
    }
}

#[cfg(all(test, feature = "std", feature = "tls12"))]
mod costs {
    use super::*;
    use crate::budget::costs::cost::{Charged, Costs, Linear};
    use crate::crypto::hmac::Hmac as _;

    #[test]
    fn hmac_and_prf_use_no_heap_context() {
        let input = [19; 65536];
        for algorithm in [&HMAC_SHA256, &HMAC_SHA384, &HMAC_SHA512] {
            for key_len in [0, 32, 64, 128, 129, input.len()] {
                let mut costs = Costs::new("stack HMAC and PRF contexts");
                costs.step(
                    input.len(),
                    0,
                    Linear {
                        num: 0,
                        den: 1,
                        fixed: 0,
                    },
                    || {
                        let key = &input[..key_len];
                        let tag = algorithm.sign(key, &[&input]);
                        assert_eq!(tag.as_ref().len(), algorithm.hash_output_len());
                        let split = algorithm.sign_concat(
                            key,
                            &input[..1],
                            &[&input[1..65535]],
                            &input[65535..],
                        );
                        assert_eq!(tag.as_ref(), split.as_ref());
                        let mut output = [0; 196];
                        crypto::tls12::prf(&mut output, algorithm, key, &[b"label", &input]);
                        Charged::new((), 0)
                    },
                );
                assert_eq!(costs.live(), 0);
                costs.print();
            }
        }
    }
}

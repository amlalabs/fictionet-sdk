#![allow(clippy::duplicate_mod)]

use alloc::boxed::Box;

use super::ring_like::digest;
use crate::budget::crypto::{CryptoBox, CryptoRoom, InvalidCryptoBudget};
use crate::crypto;
use crate::msgs::enums::HashAlgorithm;

pub(crate) static SHA256: Hash = Hash(&digest::SHA256, HashAlgorithm::SHA256);
pub(crate) static SHA384: Hash = Hash(&digest::SHA384, HashAlgorithm::SHA384);

pub(crate) struct Hash(&'static digest::Algorithm, HashAlgorithm);

impl crypto::hash::Hash for Hash {
    fn start(
        &self,
        room: &mut CryptoRoom,
    ) -> Result<CryptoBox<crypto::hash::HashContext>, InvalidCryptoBudget> {
        let payment = room.boxed::<crypto::hash::HashContext>()?;
        Ok(payment.build(Context(digest::Context::new(self.0)).into()))
    }

    fn start_size(&self) -> usize {
        size_of::<crypto::hash::HashContext>()
    }

    fn hash_concat(&self, bytes: &[&[u8]]) -> crypto::hash::Output {
        let mut ctx = digest::Context::new(self.0);
        for part in bytes {
            ctx.update(part);
        }
        convert(ctx.finish())
    }

    fn output_len(&self) -> usize {
        self.0.output_len()
    }

    fn algorithm(&self) -> HashAlgorithm {
        self.1
    }

    fn fips(&self) -> bool {
        super::fips()
    }
}

pub(crate) struct Context(digest::Context);

/// A fork carries on from a copy of the same state: ring's contexts are values.
impl fictionet_buf::Fork for Context {
    fn fork(&self) -> Self {
        Self(self.0.clone())
    }
}

impl Context {
    pub(crate) fn finish_value(self) -> crypto::hash::Output {
        convert(self.0.finish())
    }
}

impl crypto::hash::Context for Context {
    fn fork_finish(&self) -> crypto::hash::Output {
        convert(self.0.clone().finish())
    }

    fn fork(
        &self,
        room: &mut CryptoRoom,
    ) -> Result<CryptoBox<crypto::hash::HashContext>, InvalidCryptoBudget> {
        let payment = room.boxed::<crypto::hash::HashContext>()?;
        Ok(payment.build(Self(self.0.clone()).into()))
    }

    fn fork_finish_given(&self, extra: &[u8]) -> crypto::hash::Output {
        let mut ctx = self.0.clone();
        ctx.update(extra);
        convert(ctx.finish())
    }

    fn reset(&mut self) {
        self.0 = digest::Context::new(self.0.algorithm());
    }

    fn finish(self: Box<Self>) -> crypto::hash::Output {
        (*self).finish_value()
    }

    fn update(&mut self, data: &[u8]) {
        self.0.update(data);
    }
}

fn convert(val: digest::Digest) -> crypto::hash::Output {
    crypto::hash::Output::new(val.as_ref())
}

#[cfg(kani)]
#[path = "../../../../verification/tls/kani/hash.rs"]
mod proofs;

#[cfg(all(test, feature = "std"))]
mod costs {
    use super::*;
    use crate::budget::costs::cost::{Charged, Costs, Linear};
    use crate::budget::testing::Limit;
    use crate::budget::BudgetHandle;
    use crate::crypto::hash::Context as _;
    use crate::crypto::hash::Hash as _;

    const NO_REQUESTS: Linear = Linear {
        num: 0,
        den: 1,
        fixed: 0,
    };

    #[test]
    fn hash_contexts_pay_exact_layout_and_reuse_temporary_state() {
        let input = [7; 65536];
        for algorithm in [&SHA256, &SHA384] {
            let bytes = algorithm.start_size();
            for limit in [0, bytes - 1, bytes, 2 * bytes - 1, 2 * bytes] {
                let budget = Limit::new(limit);
                let mut room = CryptoRoom::new(Some(BudgetHandle::from_shared(budget.clone())));
                let mut costs = Costs::new("hash context ownership");
                let context = costs.step(0, 0, NO_REQUESTS, || {
                    let admitted = room.reserve(bytes);
                    assert_eq!(admitted, limit >= bytes);
                    let context = algorithm.start(&mut room);
                    assert_eq!(context.is_ok(), admitted);
                    Charged::new(context.ok(), budget.used())
                });
                if let Some(mut context) = context {
                    let fork = costs.step(0, budget.used(), NO_REQUESTS, || {
                        let admitted = room.reserve(bytes);
                        assert_eq!(admitted, limit == 2 * bytes);
                        let fork = context.fork(&mut room);
                        assert_eq!(fork.is_ok(), admitted);
                        Charged::new(fork.ok(), if admitted { bytes } else { 0 })
                    });
                    costs.step(
                        input.len(),
                        budget.used(),
                        Linear {
                            num: 0,
                            den: 1,
                            fixed: bytes,
                        },
                        || {
                            context.update(&input);
                            assert_eq!(
                                context.fork_finish_given(b"suffix").as_ref(),
                                algorithm.hash_concat(&[&input, b"suffix"]).as_ref()
                            );
                            assert_eq!(
                                context.fork_finish().as_ref(),
                                algorithm.hash(&input).as_ref()
                            );
                            context.reset();
                            assert_eq!(
                                context.fork_finish().as_ref(),
                                algorithm.hash(&[]).as_ref()
                            );
                            drop(fork);
                            context.recycle(&mut room);
                            assert_eq!(budget.used(), bytes);
                            let context = algorithm.start(&mut room).unwrap();
                            drop(context);
                            assert_eq!(budget.used(), 0);
                            Charged::new((), 0)
                        },
                    );
                }
                assert_eq!(costs.live(), 0);
                assert_eq!(budget.used(), 0);
                costs.print();
            }
        }
    }
}

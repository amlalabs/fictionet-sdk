//! A Kani proof of the constant HTTP/1 head assembly's bounds use, with
//! every allocation counted (verification/resources/kani/counting.rs).
//! Compiled only under `cargo kani -Z stubbing -Z c-ffi -Z mem-predicates`,
//! as a child module of src/stdlib/protocols/http1.rs. Run with
//! `-Z restrict-vtable`.
//!
//! The head assembly's own bounds (`RequestStream::push` within its
//! charge, copying linearly) are held by the costed replay of
//! `cargo xtask http-verify diff` and the `Assembly_head_*` TLC configs,
//! not by Kani: a harness of ten pushes did not finish in an hour, and one
//! of twenty ran CBMC out of 14 GiB (`verification/http/README.md`).

use crate::counting::{counted_proof, measure};

counted_proof! {
    /// A one-byte chunk allocates its byte and its backing, and the
    /// backing is within [`Chunk::HEADER`](fictionet::Chunk::HEADER).
    #[kani::unwind(4)]
    fn a_backing_is_within_its_constant() {
        let (chunk, cost) = measure(|| fictionet::Chunk::unpaid(vec![0u8]));
        std::mem::forget(chunk);
        assert!(cost.requested <= 1 + fictionet::Chunk::HEADER);
    }
}

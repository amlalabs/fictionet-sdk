//! `Packet` as the world's proofs see it: an opaque value. They move
//! packets between queues and never read their bytes, so they need the
//! type and nothing of its contents. The declaration trusts only that the
//! type exists; it states no behavior of any packet method.

use vstd::prelude::*;

use super::Packet;

verus! {
    #[verifier::external_type_specification]
    #[verifier::external_body]
    pub struct ExPacket(Packet);
}

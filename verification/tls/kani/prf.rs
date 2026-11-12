//! The generic PRF's borrowed concatenation and loop allocate no storage.
//! Native HMAC implementations are exercised by the runtime cost replay.

use super::*;
use crate::counting::{counted_proof, measure};

struct InlineTag;

impl hmac::Hmac for InlineTag {
    fn sign_concat(&self, key: &[u8], first: &[u8], middle: &[&[u8]], last: &[u8]) -> hmac::Tag {
        fn mix(state: &mut [u8; 4], bytes: &[u8]) {
            for (at, byte) in bytes.iter().enumerate() {
                state[at % 4] = state[at % 4].rotate_left(1) ^ byte;
            }
        }
        let mut state = [0; 4];
        mix(&mut state, key);
        mix(&mut state, first);
        for part in middle {
            mix(&mut state, part);
        }
        mix(&mut state, last);
        hmac::Tag::new(&state)
    }

    fn hash_output_len(&self) -> usize {
        4
    }
}

counted_proof! {
    // Dropping each tag clears its full 64-byte backing, including unused bytes.
    #[kani::unwind(66)]
    fn generic_prf_borrows_fragments_without_heap_storage() {
        let key: [u8; 8] = kani::any();
        let label: [u8; 2] = kani::any();
        let seed: [u8; 6] = kani::any();
        let mut out = [0; 12];
        let ((), cost) = measure(|| prf(&mut out, &InlineTag, &key, &[&label, &seed]));
        assert_eq!(cost.requested, 0);
        assert_eq!(cost.peak, 0);
        assert_eq!(cost.live, 0);
    }
}

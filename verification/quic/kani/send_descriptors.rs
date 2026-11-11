use super::*;
use crate::counting::{counted_proof, measure};

counted_proof! {
    #[kani::unwind(5)]
    fn send_empty_descriptors_fit_their_reservation() {
        let budget = Budget::new(4 * size_of::<Segment>());
        let (buffer, cost) = measure(|| {
            let mut buffer = SendBuffer::new(&budget);
            assert!(buffer.place().is_some());
            assert!(buffer.place().is_some());
            buffer
        });
        assert!(buffer.unacked_segments.capacity() >= 4);
        assert!(buffer.unacked_segments.is_empty());
        assert!(cost.peak <= budget.used());
        let per = 0;
        let fixed = 4 * size_of::<Segment>();
        assert!(cost.requested <= per * 0 + fixed);
        std::mem::forget((buffer, budget));
    }
}

counted_proof! {
    #[kani::unwind(5)]
    fn send_descriptors_refuse_before_allocating() {
        let budget = Budget::new(0);
        let mut buffer = SendBuffer::new(&budget);
        let (admitted, cost) = measure(|| buffer.place().is_some());
        assert!(!admitted);
        assert_eq!(buffer.unacked_segments.capacity(), 0);
        assert_eq!(buffer.offset(), 0);
        assert_eq!(budget.used(), 0);
        assert!(cost.peak <= 0);
        assert!(cost.requested <= 0);
        std::mem::forget((buffer, budget));
    }
}

// The write's bytes are not read back here: looking them up through the
// deque ran CBMC out of 10 GiB. The engine's send buffer tests read them.
counted_proof! {
    #[kani::unwind(5)]
    fn send_descriptors_fit_their_reservation() {
        let budget = Budget::new(4 * size_of::<Segment>());
        let (buffer, cost) = measure(|| {
            let mut buffer = SendBuffer::new(&budget);
            buffer.place().unwrap().write(b"x".as_slice().into());
            assert!(buffer.place().is_some());
            buffer
        });
        assert_eq!(buffer.offset(), 1);
        assert_eq!(buffer.unacked_segments.len(), 1);
        assert!(cost.peak <= budget.used());
        let per = 0;
        let fixed = 4 * size_of::<Segment>();
        assert!(cost.requested <= per * 1 + fixed);
        std::mem::forget((buffer, budget));
    }
}

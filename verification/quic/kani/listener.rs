use super::*;
use crate::counting::{counted_proof, measure};

counted_proof! {
    #[kani::unwind(2)]
    fn listener_completion_preserves_its_owner_without_allocating() {
        let pending: bool = kani::any();
        let other_pending: bool = kani::any();
        let count: u64 = kani::any();
        let mut owner = Flight(pending);
        let other = Flight(other_pending);
        let (result, cost) = measure(|| owner.complete(count));
        if count == 0 {
            assert!(result.is_ok());
            assert_eq!(owner.0, pending);
        } else if count > 1 || !pending {
            assert!(matches!(result, Err(Error::Completion)));
            assert_eq!(owner.0, pending);
        } else {
            assert!(result.is_ok());
            assert!(!owner.0);
        }
        assert_eq!(other.0, other_pending);
        assert!(cost.peak <= 0);
        assert!(cost.requested <= 0);
    }
}

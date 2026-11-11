//! Kani proofs of how `Respond` collects a request body (`body_storage`,
//! `ChargedSegments::append`), with every allocation counted
//! (verification/resources/kani/counting.rs). Compiled only under
//! `cargo kani -Z stubbing -Z c-ffi -Z mem-predicates`, as a child module
//! of src/stdlib/web/httpd/http2/respond.rs. Run with
//! `-Z restrict-vtable`.
//!
//! The step. The first DATA frame of a body, one byte, kept in the
//! storage `Respond` gives the body, as `Respond::collect` keeps it: the
//! body's first segment and its places are made, charged before they are
//! allocated. The piece is a static byte: the harness allocates nothing.
//! One step is what fits: harnesses of two pieces ran CBMC out of 14 GiB.
//!
//! The bounds. The body is kept in `ChargedSegments`:
//!
//! - **Within the charge**: on a budget of exactly what the step asks
//!   for, the piece is taken, and the most bytes live at once is at most
//!   what was live before the body (the budget's own state) plus the
//!   budget.
//! - **The first segment**: a body of unknown length asks for the least
//!   segment and the first places (`UNKNOWN`); one whose `content-length`
//!   is known, within the window, asks for that length and the first
//!   places (`KNOWN`), and one whose length passes the window asks for the
//!   window and the first places (`WINDOWED`), however long it is.

use super::*;
use fictionet::stdlib::layer::FIRST_PLACES;

/// The first places of the list a body's segments are in.
const PLACES: usize = FIRST_PLACES * ChargedSegments::PLACE;

/// What a body of unknown length asks for with its first byte: the least
/// segment and the first places.
const UNKNOWN: usize = ChargedSegments::LEAST_SEGMENT + PLACES;

/// The length of a short body.
const LENGTH: usize = 2;

/// What a short body of known length asks for: its length and the first
/// places.
const KNOWN: usize = LENGTH + PLACES;

/// What a body whose length passes the window asks for with its first
/// byte, however long it is: the window and the first places.
const WINDOWED: usize = WINDOW as usize + PLACES;

/// The data of one DATA frame.
static PIECE: [u8; 1] = *b"a";

use crate::counting::{counted_proof, measure, so_far};

/// The first byte of a body of `length`, or of unknown length, kept under
/// a budget of `limit`: what was live before it, the bytes it asked for,
/// and whether it was taken.
fn collect(limit: usize, length: Option<usize>) -> ((usize, usize, bool), crate::counting::Cost) {
    measure(|| {
        let budget = Budget::new(limit);
        let mut body = body_storage(&budget, length, usize::MAX);
        let base = so_far().live;
        let before = so_far().requested;
        let taken = body.append(&PIECE);
        let asked = so_far().requested - before;
        // Dropping the body and the budget is not the step.
        std::mem::forget((body, budget));
        (base, asked, taken)
    })
}

counted_proof! {
    #[kani::unwind(3)]
    fn a_body_of_unknown_length_stays_within_its_charge() {
        let ((base, asked, taken), cost) = collect(UNKNOWN, None);
        assert!(taken, "a body that fits its charge is refused");
        assert!(cost.peak <= base + UNKNOWN, "the body held more than it was charged");
        assert!(asked <= UNKNOWN, "the body asked for more than its first segment");
    }
}

counted_proof! {
    #[kani::unwind(3)]
    fn a_body_of_known_length_is_reserved_once() {
        let ((base, asked, taken), cost) = collect(KNOWN, Some(LENGTH));
        assert!(taken, "a body that fits its charge is refused");
        assert!(cost.peak <= base + KNOWN, "the body held more than it was charged");
        assert!(asked <= KNOWN, "the body asked for more than its length");
    }
}

counted_proof! {
    #[kani::unwind(3)]
    fn a_promised_length_reserves_at_most_the_window() {
        let ((base, asked, taken), cost) = collect(WINDOWED, Some(1 << 30));
        assert!(taken, "a body that fits its window is refused");
        assert!(cost.peak <= base + WINDOWED, "one byte held more than the window");
        assert!(asked <= WINDOWED, "one byte asked for more than the window");
    }
}

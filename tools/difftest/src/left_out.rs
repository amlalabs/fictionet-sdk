//! What an RFC asks without a MUST, and a stack does not do.
//!
//! It is a note, and the run passes. Fictionet's own rules ask for it, so there it
//! is a problem and the run fails.

use crate::link::Direction;
use crate::monitor::Violation;
use crate::suite::Pairing;

/// The problems and the notes of a cell whose stack left out `what`.
#[must_use]
pub fn left_out(pairing: Pairing, what: Option<String>) -> (Vec<String>, Vec<Violation>) {
    let what = what.into_iter();
    if pairing.subject_is_ours() {
        return (what.collect(), Vec::new());
    }
    (Vec::new(), what.map(note).collect())
}

/// A note on any stack.
#[must_use]
pub const fn note(what: String) -> Violation {
    Violation::new("left-out", Direction::Out, 0, what)
}

#[cfg(test)]
mod tests {
    use super::left_out;
    use crate::suite::Pairing;

    #[test]
    fn it_fails_only_fictionet() {
        let what = || Some("no FIN".to_owned());
        let (problems, notes) = left_out(Pairing::OursSmol, what());
        assert_eq!((problems.len(), notes.len()), (1, 0));
        let (problems, notes) = left_out(Pairing::SmolOurs, what());
        assert_eq!((problems.len(), notes.len()), (0, 1));
        assert!(!notes[0].must());
    }
}

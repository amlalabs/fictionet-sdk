//! `Then`: one machine, then another on the same lower side.

use fictionet_core::{Driver, Mem, Over, Then};

use crate::machines::{Carry, Greeter, Mirror};
use crate::{T0, run};

/// The first machine reads one line and is finished. The second is lent
/// exactly the byte after the line: nothing before it, and nothing
/// missing, wherever the frames happen to be cut.
#[test]
fn the_second_machine_starts_at_the_byte_after_the_first_stopped() {
    let greeting: &[u8] = b"HELLO there\n";
    let rest: &[u8] = b"these bytes belong to the second machine";
    let all = [greeting, rest].concat();
    for cut in [
        1,
        greeting.len() - 1,
        greeting.len(),
        greeting.len() + 1,
        all.len() - 1,
    ] {
        let root = Over::new(
            Then::new(Greeter::default(), Mirror::default()),
            Carry::default(),
        );
        let mut driver = Driver::new(root, Mem::heap(1 << 16));
        let back = run(&mut driver, T0, &[all[..cut].to_vec(), all[cut..].to_vec()]);
        assert!(driver.root.upper.handed());
        assert_eq!(driver.root.upper.first.line, greeting);
        assert_eq!(back.concat(), rest);
    }
}

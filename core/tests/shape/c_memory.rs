//! (c) Blocked on memory.
//!
//! Where an input that cannot be taken waits: in the line of its key in
//! the `Mux`, the machine that made it. Which account pays for it: the
//! `Mux`'s, which here is the root's.

use fictionet_core::{Cx, Driver, Each, Keys, Mem, Over, Size};

use crate::machines::{Mux, Worker};
use crate::{T0, of_key, step};

/// The world: one `Worker` per key over a `Mux`. A child's account holds
/// two small buffers, and the `Mux` keeps one frame going down.
pub type Blocked<M> = Over<Each<u8, Keys<M>, Worker>, Mux>;

/// The make function, as a type that can be named.
pub type MakeWorker = fn(&u8, &mut Cx<'_, '_>) -> Option<Worker>;

pub fn worker(_key: &u8, _cx: &mut Cx<'_, '_>) -> Option<Worker> {
    Some(Worker::default())
}

pub fn blocked() -> Blocked<MakeWorker> {
    let make: MakeWorker = worker;
    Over::new(
        Each::new(Keys(make)).child_limit(2 * Size::Small.bytes()),
        Mux::new(0, 1),
    )
}

pub const A: u8 = 1;
pub const B: u8 = 2;

pub fn frames_for(key: u8, count: u8) -> Vec<Vec<u8>> {
    (0..count).map(|n| vec![key, n, n ^ 0x5A, key]).collect()
}

#[test]
fn a_child_out_of_memory_waits_and_its_sibling_carries_on() {
    let mut driver = Driver::new(blocked(), Mem::heap(1 << 16));
    let for_a = frames_for(A, 6);
    let for_b = frames_for(B, 1);
    let burst = [&for_a[..4], &for_b[..]].concat();

    // One turn. A's account fills: it holds a frame and a copy not yet
    // sent, and the next copy has no room.
    let (mut back, next) = step(&mut driver, T0, &burst);
    assert_eq!(of_key(&back, B), for_b, "the sibling carried on");
    let sent_a = of_key(&back, A);
    assert!(sent_a.len() < 4, "A did not finish in this turn");
    assert_eq!(
        sent_a,
        for_a[..sent_a.len()],
        "what A sent so far is in order"
    );
    let unseen = driver.root.lower.waiting(A);
    assert!(
        unseen >= 1,
        "A's next inputs stay in the machine that made them"
    );
    assert!(
        driver.mem.held(driver.mem.root()) >= unseen * Size::Small.bytes(),
        "and the root's account pays for them"
    );
    assert_eq!(
        driver.mem.ready(),
        1,
        "the allocator holds a buffer for A's waiter"
    );
    assert_eq!(next, Some(T0), "so the driver asks to be stepped again now");

    // More inputs keep arriving for A while it waits. They join its line.
    let (more, _) = step(&mut driver, T0, &for_a[4..]);
    back.extend(more);

    // The driver sends "try again" each turn until A has finished.
    let mut turns = 0;
    while driver.mem.ready() > 0 || driver.mem.waiting() > 0 {
        back.extend(step(&mut driver, T0, &[]).0);
        turns += 1;
        assert!(turns < 100, "A never finished");
    }
    back.extend(step(&mut driver, T0, &[]).0);
    assert_eq!(of_key(&back, A), for_a, "nothing was lost or reordered");
    assert_eq!(of_key(&back, B), for_b);
    assert_eq!(driver.root.lower.waiting(A), 0);
    let child = driver.root.upper.get(&A).expect("A has a child");
    assert!(!child.waits());
    assert_eq!(child.made as usize, for_a.len());
    let account = driver.root.upper.account_of(&A).expect("A has an account");
    assert_eq!(
        driver.mem.used(account),
        0,
        "A holds nothing once it has sent everything"
    );
}

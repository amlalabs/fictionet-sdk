//! (g) A child ended mid-way while it holds buffers, and a fork.

use fictionet_core::{By, Cx, Driver, Each, Mem, Size};

use crate::c_memory::{A, B, blocked, frames_for};
use crate::machines::{Holder, Once};
use crate::{T0, byte, of_key, run, step};

fn holder(_key: &u8, _cx: &mut Cx<'_, '_>) -> Option<Holder> {
    Some(Holder::default())
}

/// Ending a child gives back everything it holds, with one call to the
/// allocator and no step of the child: its account is at zero, the bytes
/// are free for others, and its sibling is untouched.
#[test]
fn an_ended_child_leaves_nothing_and_runs_no_code() {
    let mut driver = Driver::new(
        Each::new(By {
            route: byte(0),
            make: holder,
        }),
        Mem::heap(1 << 16),
    );
    let for_five = frames_for(5, 3);
    let for_six = frames_for(6, 2);
    let back = run(&mut driver, T0, &[&for_five[..], &for_six[..]].concat());
    assert!(
        back.is_empty(),
        "a holder keeps what it is given and the copies it made"
    );

    let five = driver.root.account_of(&5).expect("key 5 has an account");
    let six = driver.root.account_of(&6).expect("key 6 has an account");
    let table = driver.root.account().expect("the table has an account");
    assert_eq!(
        driver.mem.held(five),
        6 * Size::Small.bytes(),
        "three frames and three copies"
    );
    assert_eq!(driver.mem.used(five), driver.mem.held(five));
    let (before, of_six) = (driver.mem.used(table), driver.mem.used(six));
    let steps = driver.root.get(&5).expect("key 5 has a child").steps;

    let ended = driver
        .root
        .end(&5, &mut driver.mem)
        .expect("key 5 had a child");
    assert_eq!(ended.steps, steps, "the child was not stepped to end it");
    assert_eq!(driver.mem.used(five), 0);
    assert_eq!(driver.mem.held(five), 0);
    assert_eq!(driver.mem.used(table), before - 6 * Size::Small.bytes());
    assert_eq!(driver.mem.used(six), of_six);
    assert!(driver.root.get(&5).is_none());
    assert_eq!(driver.root.len(), 1);

    // The sibling still has everything, and gives it when told to.
    let back = run(&mut driver, T0, &[vec![6, b'F']]);
    assert_eq!(back, for_six);
    assert_eq!(driver.mem.used(six), driver.mem.held(six));

    // The key can be used again, by a new child with a new account.
    run(&mut driver, T0, &frames_for(5, 1));
    let again = driver.root.account_of(&5).expect("key 5 has a child again");
    assert_ne!(again, five);
    assert_eq!(driver.mem.held(again), 2 * Size::Small.bytes());
}

/// A fork is a copy of the root and of the memory. Run on with the same
/// inputs, the original and its forks agree at every turn: the same
/// frames out, the same time asked for, the same bytes in use. The world
/// is forked in the middle of scenario (c), with a child waiting for
/// memory, so the allocator's line is part of what is copied.
#[test]
fn a_fork_and_its_original_agree() {
    let mut original = Driver::new(blocked(), Mem::heap(1 << 16));
    let for_a = frames_for(A, 6);
    let (first, _) = step(
        &mut original,
        T0,
        &[&for_a[..4], &frames_for(B, 1)[..]].concat(),
    );
    assert_eq!(
        original.mem.ready(),
        1,
        "the fork is taken with a waiter in the line"
    );

    let mut on_heap = original.fork();
    let mut bytes = vec![0u8; 1 << 16];
    let mut on_fixed = original
        .fork_onto(&mut bytes)
        .expect("the memory is large enough");

    let mut all = first;
    let mut inputs = vec![for_a[4..].to_vec(), frames_for(B, 3)];
    inputs.extend(std::iter::repeat_n(Vec::new(), 12));
    for input in &inputs {
        let ours = step(&mut original, T0, input);
        assert_eq!(step(&mut on_heap, T0, input), ours);
        assert_eq!(step(&mut on_fixed, T0, input), ours);
        let root = original.mem.root();
        assert_eq!(on_heap.mem.used(root), original.mem.used(root));
        assert_eq!(on_fixed.mem.used(root), original.mem.used(root));
        all.extend(ours.0);
    }
    assert_eq!(
        of_key(&all, A),
        for_a,
        "and what they agree on is the right answer"
    );
    assert_eq!(
        of_key(&all, B),
        [frames_for(B, 1), frames_for(B, 3)].concat()
    );

    // The two go their own ways: input to one is not seen by the other.
    let (only, _) = step(&mut on_heap, T0, &frames_for(B, 1));
    assert_eq!(only, frames_for(B, 1));
    assert_eq!(step(&mut original, T0, &[]).0, Vec::<Vec<u8>>::new());
}

/// A child that says it is finished is removed and its account closed.
/// The frame it still held goes back to the memory with the account, and
/// the same key later gets a new child.
#[test]
fn a_finished_child_is_removed_and_its_account_closed() {
    let make = |_key: &u8, _cx: &mut Cx<'_, '_>| Some(Once::default());
    let mut driver = Driver::new(
        Each::new(By {
            route: byte(0),
            make,
        }),
        Mem::heap(1 << 16),
    );

    // In one turn the child answers and, once its answer is pulled, says
    // it is finished. Between the two it holds two buffers.
    let frame = vec![3, 1, 4, 1, 5];
    macro_rules! table {
        () => {
            driver
                .mem
                .used(driver.root.account().expect("the table has an account"))
        };
    }
    let frames = [frame];
    assert_eq!(run(&mut driver, T0, &frames), frames);
    assert!(driver.root.is_empty(), "the finished child is gone");
    let empty = table!();
    assert_eq!(driver.mem.held(driver.mem.root()), 0);

    // While a child lives, its buffers are charged under the table's
    // account. When it is gone, so are they.
    let other = vec![4, 9];
    let back = run(&mut driver, T0, std::slice::from_ref(&other));
    assert_eq!(back, [other]);
    assert_eq!(
        table!(),
        empty,
        "nothing of the finished child is still charged"
    );
    assert_eq!(run(&mut driver, T0, &frames), frames);
    assert_eq!(table!(), empty);
}

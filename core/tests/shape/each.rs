//! One `Each`: a child per key, made by a function, on keyed sides.

use fictionet_core::{Cx, Driver, Each, Mem, Over};

use crate::machines::{Echo, LAST, Tag};
use crate::{of_key, send};

type Make<C> = fn(&u8, &Cx) -> Option<C>;
type Echoes = Over<Each<u8, Echo, Make<Echo>>, Tag>;

/// An echo for every key but 0.
fn echo(key: &u8, _cx: &Cx) -> Option<Echo> {
    (*key != 0).then(Echo::default)
}

fn echoes() -> Driver<Echoes> {
    Driver::new(
        Over::new(Each::new(echo as Make<Echo>).lossy(), Tag::at(0)),
        Mem::heap(1 << 16),
    )
}

#[test]
fn each_key_gets_its_own_frames_back_in_order() {
    let mut world = echoes();
    let frames: Vec<Vec<u8>> = (0..12u8).map(|n| vec![1 + n % 3, n]).collect();
    let back = send(&mut world, &frames);
    for key in 1..=3 {
        assert_eq!(of_key(&back, key), of_key(&frames, key));
    }
    assert_eq!(back.len(), frames.len(), "nothing else came out");
    assert_eq!(world.root.upper.len(), 3, "one child for each key");
    assert_eq!(world.root.upper.dropped + world.root.upper.refused, 0);
    assert_eq!((world.root.lower.dropped, world.dropped), (0, 0));
    for key in 1..=3 {
        let child = world.root.upper.account_of(&key).expect("a child");
        assert_eq!(world.mem.used(child), 0, "no child kept a buffer");
    }
    assert_eq!(world.mem.audit(), Ok(()));
}

#[test]
fn a_key_the_make_function_declines_gets_no_child() {
    let mut world = echoes();
    let back = send(&mut world, &[vec![0, 1], vec![2, 1], vec![0, 2]]);
    assert_eq!(back, [vec![2, 1]], "the other key carries on");
    assert_eq!(world.root.upper.len(), 1);
    assert!(world.root.upper.get(&0).is_none());
    let each = &world.root.upper;
    assert_eq!(
        (each.refused, each.dropped),
        (2, 2),
        "each frame is counted"
    );
    assert_eq!(world.mem.audit(), Ok(()));
}

#[test]
fn a_finished_child_is_removed_and_its_account_closed() {
    let mut world = echoes();
    send(&mut world, &[vec![1, 1], vec![2, 1]]);
    let account = world.root.upper.account_of(&1).expect("the child of key 1");
    let back = send(&mut world, &[vec![1, LAST]]);
    assert_eq!(back, [vec![1, LAST]], "its last frame still came out");
    assert!(world.root.upper.get(&1).is_none());
    assert_eq!(world.root.upper.len(), 1, "the sibling stays");
    assert_eq!(world.mem.used(account), 0, "a closed account holds nothing");
    assert_eq!(world.mem.audit(), Ok(()));
    let again = send(&mut world, &[vec![1, 7]]);
    assert_eq!(again, [vec![1, 7]], "the key gets a new child");
    assert_eq!(world.root.upper.get(&1).map(|child| child.seen), Some(1));
}

#[test]
fn an_ended_child_is_given_back_as_it_was_and_its_account_gives_back_what_it_kept() {
    let each = Each::new(echo as Make<Echo>).lossy();
    let mut hand = crate::Hand::new(1 << 16);
    let mut each: fictionet_core::Each<u8, Echo, Make<Echo>> = each;
    for n in 0..3u8 {
        let frame = hand.buffer(&[1, n]);
        let told = fictionet_core::Told::Item(1, fictionet_core::Rise::Item(frame));
        hand.step(&mut each, fictionet_core::Input::Below(told));
    }
    let account = each.account_of(&1).expect("the child of key 1");
    assert!(
        hand.mem.held(account) > 0,
        "the frames it keeps are its own"
    );
    let steps = each.get(&1).map(|child| child.steps);
    let ended = each.end(&1, &mut hand.mem).expect("the child");
    assert_eq!(Some(ended.steps), steps, "ending a child does not step it");
    assert_eq!(ended.seen, 3);
    assert!(each.is_empty());
    assert_eq!(hand.mem.used(account), 0, "a closed account holds nothing");
    assert_eq!(hand.mem.held(hand.mem.root()), 0);
    assert_eq!(hand.mem.audit(), Ok(()));
}

type Inner = Over<Each<u8, Echo, Make<Echo>>, Tag>;
type Nested = Over<Each<u8, Inner, Make<Inner>>, Tag>;

/// A table of echoes by a frame's second byte.
fn inner(_key: &u8, _cx: &Cx) -> Option<Inner> {
    Some(Over::new(Each::new(echo as Make<Echo>).lossy(), Tag::at(1)))
}

#[test]
fn an_each_inside_an_each_keeps_a_child_for_each_pair_of_keys() {
    let mut world: Driver<Nested> = Driver::new(
        Over::new(Each::new(inner as Make<Inner>).lossy(), Tag::at(0)),
        Mem::heap(1 << 16),
    );
    let frames: Vec<Vec<u8>> = (0..16u8).map(|n| vec![1 + n % 2, 1 + n % 3, n]).collect();
    let back = send(&mut world, &frames);
    for outer in 1..=2u8 {
        for inner in 1..=3u8 {
            let pair = |all: &[Vec<u8>]| -> Vec<Vec<u8>> {
                all.iter()
                    .filter(|frame| frame[..2] == [outer, inner])
                    .cloned()
                    .collect()
            };
            assert_eq!(pair(&back), pair(&frames));
        }
    }
    assert_eq!(back.len(), frames.len());
    assert_eq!(world.root.upper.len(), 2);
    for outer in 1..=2 {
        let table = world.root.upper.get(&outer).expect("a table");
        assert_eq!(table.upper.len(), 3);
    }
    assert_eq!(world.mem.audit(), Ok(()));
}

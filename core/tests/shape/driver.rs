//! The driver: one frame in, then what is ready out; the clock; memory
//! that a machine waits for; and a world copied.

use fictionet_core::{Cx, Driver, Each, Mem, Over, Time, lab};

use crate::machines::{Burst, Echo, Hoard, KEEP, LAST, Tag};
use crate::{T0, of_key, send, step};

type Make<C> = fn(&u8, &Cx) -> Option<C>;

fn echo(_key: &u8, _cx: &Cx) -> Option<Echo> {
    Some(Echo::default())
}

fn burst(_key: &u8, _cx: &Cx) -> Option<Burst> {
    Some(Burst::default())
}

fn hoard(_key: &u8, _cx: &Cx) -> Option<Hoard> {
    Some(Hoard::default())
}

/// `Tag` keeps one frame each way and gives back to the memory a frame
/// that finds the place taken. A driver that handed over every frame
/// before it took one out would lose most of these.
#[test]
fn each_frame_goes_in_alone_and_its_answer_comes_out_before_the_next() {
    let root = Over::new(Each::new(echo as Make<Echo>).lossy(), Tag::at(0));
    let mut world = Driver::new(root, Mem::heap(1 << 16));
    let frames: Vec<Vec<u8>> = (0..200u8).map(|n| vec![1 + n % 2, n]).collect();
    let back = send(&mut world, &frames);
    assert_eq!(back, frames, "every answer, in the order of the frames");
    assert_eq!((world.root.lower.dropped, world.dropped), (0, 0));
}

#[test]
fn each_child_is_stepped_at_the_time_it_asked_for() {
    let root = Over::new(Each::new(burst as Make<Burst>).lossy(), Tag::at(0));
    let mut world = Driver::new(root, Mem::heap(1 << 16));
    let delays = [(1u8, 50u8), (2, 3), (3, 20)];
    let frames: Vec<Vec<u8>> = delays
        .iter()
        .map(|&(key, delay)| vec![key, 0, 1, delay])
        .collect();
    let (early, next) = step(&mut world, T0, &frames);
    assert!(early.is_empty());
    assert_eq!(next, Some(Time(T0.0 + 3)), "the soonest of the three");
    let mut out = Vec::new();
    let end = lab(&mut world, T0, Time(T0.0 + 1_000), |at, frame| {
        out.push((at, frame[0]))
    });
    for (key, delay) in delays {
        let at = Time(T0.0 + u64::from(delay));
        assert!(out.contains(&(at, key)), "child {key} sent at its time");
    }
    assert_eq!(out.len(), delays.len());
    assert_eq!(
        end,
        Time(T0.0 + 50),
        "the clock stopped at the last time asked"
    );
}

type Hoards = Over<Each<u8, Hoard, Make<Hoard>>, Tag>;

/// Each child's account has room for one large buffer and a few frames.
fn hoards() -> Driver<Hoards> {
    let each = Each::new(hoard as Make<Hoard>)
        .lossy()
        .child_limit(2048 + 1024);
    Driver::new(Over::new(each, Tag::at(0)), Mem::heap(1 << 16))
}

#[test]
fn a_child_that_waits_for_memory_is_told_to_try_again_and_its_sibling_carries_on() {
    let mut world = hoards();
    let back = send(&mut world, &[vec![1, KEEP], vec![1, KEEP, 2]]);
    assert_eq!(back.len(), 2, "it answers while it waits");
    let waiter = world.root.upper.get(&1).expect("the child");
    assert_eq!(
        (waiter.keeps(), waiter.wants),
        (1, 1),
        "the second must wait"
    );
    assert_eq!(world.mem.waiting(), 1);

    let back = send(&mut world, &[vec![2, 5], vec![2, KEEP]]);
    assert_eq!(back.len(), 2);
    let sibling = world.root.upper.get(&2).expect("the sibling");
    assert_eq!(
        (sibling.keeps(), sibling.wants),
        (1, 0),
        "its own account has room"
    );
    let waiter = world.root.upper.get(&1).expect("the child");
    assert_eq!(
        (waiter.keeps(), waiter.retries),
        (1, 0),
        "nothing came back yet"
    );

    send(&mut world, &[vec![1, 0, LAST]]);
    let waiter = world.root.upper.get(&1).expect("the child");
    assert_eq!(
        (waiter.keeps(), waiter.wants),
        (1, 0),
        "it has the buffer now"
    );
    assert_eq!(waiter.retries, 1, "told once, by the way to it");
    assert_eq!(world.root.upper.get(&2).map(|child| child.retries), Some(0));
    assert_eq!(world.mem.waiting(), 0);
    assert_eq!(world.mem.audit(), Ok(()));
}

#[test]
fn a_copied_world_goes_on_as_its_original_does_and_shares_nothing_with_it() {
    let mut world = hoards();
    send(&mut world, &[vec![1, KEEP], vec![1, KEEP, 2], vec![2, 9]]);
    assert_eq!(world.mem.waiting(), 1, "copied with a machine in the line");
    let mut copy = world.clone();
    assert_eq!(copy.mem.audit(), Ok(()));

    let rest = [
        vec![2, KEEP],
        vec![1, 0, LAST],
        vec![3, 1],
        vec![1, KEEP, 4],
    ];
    let (here, there) = (send(&mut world, &rest), send(&mut copy, &rest));
    assert_eq!(here, there, "the same frames in, the same frames out");
    for key in 1..=3 {
        let (one, other) = (world.root.upper.get(&key), copy.root.upper.get(&key));
        let state = |child: Option<&Hoard>| child.map(|c| (c.keeps(), c.wants, c.retries));
        assert_eq!(state(one), state(other));
    }
    assert_eq!(
        world.mem.used(world.mem.root()),
        copy.mem.used(copy.mem.root())
    );

    let used = copy.mem.used(copy.mem.root());
    let more = send(&mut world, &[vec![4, KEEP], vec![2, 0, LAST]]);
    assert_eq!(of_key(&more, 4).len(), 1);
    assert_eq!(world.root.upper.len(), 4);
    assert_eq!(copy.root.upper.len(), 3, "the copy has no fourth child");
    assert_eq!(copy.root.upper.get(&2).map(Hoard::keeps), Some(1));
    assert_eq!(copy.mem.used(copy.mem.root()), used);
    assert_eq!((world.mem.audit(), copy.mem.audit()), (Ok(()), Ok(())));
}

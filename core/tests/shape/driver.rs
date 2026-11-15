//! The driver: one frame in, then what is ready out; the clock; memory
//! that a machine waits for; and a world copied.

use fictionet_core::{Cx, Driver, Each, Machine, Mem, Over, Time, lab};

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

type NestedHoards = Over<Each<u8, Hoards, Make<Hoards>>, Tag>;

fn nested_hoard(_key: &u8, _cx: &Cx) -> Option<Hoards> {
    Some(Over::new(
        Each::new(hoard as Make<Hoard>)
            .lossy()
            .child_limit(2048 + 1024),
        Tag::at(2),
    ))
}

fn nested_hoards() -> Driver<NestedHoards> {
    Driver::new(
        Over::new(Each::new(nested_hoard as Make<Hoards>).lossy(), Tag::at(0)),
        Mem::heap(1 << 18),
    )
}

#[test]
fn a_nested_retry_reaches_only_the_waiting_pair_and_keeps_the_parent_context()
-> Result<(), &'static str> {
    let mut world = nested_hoards();
    for outer in 1..=2 {
        for inner in 1..=2 {
            send(&mut world, &[vec![outer, KEEP, inner]]);
        }
    }
    send(&mut world, &[vec![1, KEEP, 2]]);
    assert!(world.mem.waiting() > 0);
    send(&mut world, &[vec![1, 0, 2, LAST]]);
    for outer in 1..=2 {
        let table = world.root.upper.get(&outer).ok_or("missing outer child")?;
        for inner in 1..=2 {
            let child = table.upper.get(&inner).ok_or("missing inner child")?;
            assert!(child.keeps() > 0);
            assert!(child.wants == 0);
            assert_eq!(child.retries > 0, outer == 1 && inner == 2);
        }
    }
    assert!(world.mem.waiting() == 0);
    assert!(world.mem.audit().is_ok());

    let mut cx = Cx {
        now: T0,
        account: world.mem.root(),
    };
    let account = cx.account;
    let target = world
        .root
        .upper
        .get(&1)
        .and_then(|table| table.upper.account_of(&2))
        .ok_or("missing destination")?;
    world.root.step(
        &mut world.mem,
        &mut cx,
        fictionet_core::Input::Retry(target),
    );
    assert_eq!(cx.account, account);
    assert_eq!(cx.now, T0);
    Ok(())
}

#[test]
fn nested_waits_are_independent_in_cloned_worlds() -> Result<(), &'static str> {
    let mut world = nested_hoards();
    send(
        &mut world,
        &[vec![1, KEEP, 2], vec![1, KEEP, 2], vec![2, KEEP, 1]],
    );
    let mut copy = world.clone();
    send(&mut world, &[vec![1, 0, 2, LAST]]);
    let state = |world: &Driver<NestedHoards>| {
        world
            .root
            .upper
            .get(&1)
            .and_then(|table| table.upper.get(&2))
            .map(|child| (child.wants, child.retries, child.keeps()))
    };
    let finished = state(&world).ok_or("missing original child")?;
    let waiting = state(&copy).ok_or("missing copied child")?;
    assert!(finished.0 < waiting.0);
    assert!(finished.1 > waiting.1);
    assert!(copy.mem.waiting() > world.mem.waiting());
    send(&mut copy, &[vec![1, 0, 2, LAST]]);
    assert_eq!(state(&copy), state(&world));
    assert!(world.mem.audit().is_ok());
    assert!(copy.mem.audit().is_ok());
    Ok(())
}

#[test]
fn closing_an_outer_child_cancels_descendant_waits_and_rejects_their_old_retries()
-> Result<(), &'static str> {
    use fictionet_core::Input;

    let mut world = nested_hoards();
    send(&mut world, &[vec![1, KEEP, 2], vec![1, KEEP, 2]]);
    let old = world
        .root
        .upper
        .get(&1)
        .and_then(|table| table.upper.account_of(&2))
        .ok_or("missing old destination")?;
    assert!(world.mem.waiting() > 0);
    world
        .root
        .upper
        .end(&1, &mut world.mem)
        .ok_or("missing outer child")?;
    assert!(world.mem.waiting() == 0);
    assert!(world.mem.next_ready().is_none());
    send(&mut world, &[vec![1, KEEP, 2]]);
    let fresh = world
        .root
        .upper
        .get(&1)
        .and_then(|table| table.upper.account_of(&2))
        .ok_or("missing new destination")?;
    assert_ne!(old, fresh);
    let mut cx = Cx {
        now: T0,
        account: world.mem.root(),
    };
    world.root.step(&mut world.mem, &mut cx, Input::Retry(old));
    let child = world
        .root
        .upper
        .get(&1)
        .and_then(|table| table.upper.get(&2))
        .ok_or("missing nested child")?;
    assert!(child.retries == 0);
    assert!(world.mem.audit().is_ok());
    Ok(())
}

#[test]
fn teardown_cancels_waits_and_old_retries_cannot_reach_reused_children() -> Result<(), &'static str>
{
    use fictionet_core::{Input, Refused, Size};

    for ready in [false, true] {
        let mut world = hoards();
        send(&mut world, &[vec![1, 0]]);
        let old = world.root.upper.account_of(&1).ok_or("missing child")?;
        let room = world.mem.room(old);
        assert!(world.mem.charge(old, room));
        assert!(matches!(
            world.mem.alloc(old, Size::Small),
            Err(Refused::Wait)
        ));
        if ready {
            assert!(world.mem.release(old, Size::Small.bytes()));
            assert_eq!(world.mem.next_ready(), Some(old));
        }
        world
            .root
            .upper
            .end(&1, &mut world.mem)
            .ok_or("missing ended child")?;
        assert!(world.mem.waiting() == 0);
        assert!(world.mem.next_ready().is_none());
        send(&mut world, &[vec![1, 0]]);
        let fresh = world
            .root
            .upper
            .account_of(&1)
            .ok_or("missing replacement")?;
        assert_ne!(old, fresh);
        let before = world
            .root
            .upper
            .get(&1)
            .ok_or("missing replacement")?
            .retries;
        let mut cx = Cx {
            now: T0,
            account: world.mem.root(),
        };
        world.root.step(&mut world.mem, &mut cx, Input::Retry(old));
        assert_eq!(
            world.root.upper.get(&1).map(|child| child.retries),
            Some(before)
        );
        world
            .root
            .step(&mut world.mem, &mut cx, Input::Retry(fresh));
        assert!(
            world
                .root
                .upper
                .get(&1)
                .is_some_and(|child| child.retries > before)
        );
        assert!(world.mem.audit().is_ok());
    }
    Ok(())
}

//! The driver: one frame in, then what is ready out; the clock; memory
//! that a machine waits for; and a world copied.

use fictionet_core::{Cx, Driver, Each, Machine, Mem, Over, Time};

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
    let end = world.run_until(T0, Time(T0.0 + 1_000), |at, frame| out.push((at, frame[0])));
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
        .child_limit(0, 2048 + 1024);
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
            .child_limit(0, 2048 + 1024),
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
fn a_nested_wait_resumes_only_waiting_children_and_keeps_the_parent_context()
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
    world
        .root
        .step(&mut world.mem, &mut cx, fictionet_core::Input::Retry);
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
fn closing_an_outer_child_cancels_its_wait_and_leaves_its_replacement_unstepped()
-> Result<(), &'static str> {
    use fictionet_core::Input;

    for ready in [false, true] {
        let mut world = nested_hoards();
        send(&mut world, &[vec![1, KEEP, 2], vec![1, KEEP, 2]]);
        assert!(world.next().wait);
        if ready {
            let mut cx = Cx {
                now: T0,
                account: world.mem.root(),
            };
            let mut frame = world
                .mem
                .grant(cx.account, fictionet_core::Size::Small)
                .ok_or("missing release frame")?;
            world.mem.append(&mut frame, &[1, 0, 2, LAST]);
            world.root.step(
                &mut world.mem,
                &mut cx,
                Input::Below(fictionet_core::Rise::Item(frame)),
            );
            assert!(world.mem.ready() > 0);
        }
        let closed = world
            .root
            .upper
            .end(&1, &mut world.mem)
            .ok_or("missing outer child")?;
        let before = closed.upper.get(&2).map(|child| child.retries);
        assert!(world.mem.waiting() == 0);
        assert!(!world.mem.next_ready());
        send(&mut world, &[vec![1, KEEP, 2]]);
        let mut cx = Cx {
            now: T0,
            account: world.mem.root(),
        };
        world.root.step(&mut world.mem, &mut cx, Input::Retry);
        assert_eq!(closed.upper.get(&2).map(|child| child.retries), before);
        let replacement = world
            .root
            .upper
            .get(&1)
            .and_then(|table| table.upper.get(&2))
            .ok_or("missing replacement")?;
        assert!(replacement.retries == 0);
        assert!(world.mem.audit().is_ok());
    }
    Ok(())
}

#[test]
fn every_subset_of_nested_waiters_resumes_and_leaves_idle_children_alone()
-> Result<(), &'static str> {
    for mask in 0u8..16 {
        for reverse in [false, true] {
            let mut world = nested_hoards();
            let keys = [(1, 1), (1, 2), (2, 1), (2, 2)];
            for (bit, &(outer, inner)) in keys.iter().enumerate() {
                send(&mut world, &[vec![outer, KEEP, inner]]);
                if mask & (1 << bit) != 0 {
                    send(&mut world, &[vec![outer, KEEP, inner]]);
                }
            }
            assert_eq!(world.next().wait, mask != 0);
            for offset in 0..keys.len() {
                let index = if reverse {
                    keys.len().saturating_sub(offset + 1)
                } else {
                    offset
                };
                let &(outer, inner) = keys.get(index).ok_or("missing key")?;
                if mask & (1 << index) != 0 {
                    send(&mut world, &[vec![outer, 0, inner, LAST]]);
                }
                assert!(world.mem.audit().is_ok());
            }
            assert!(!world.next().wait);
            for (bit, &(outer, inner)) in keys.iter().enumerate() {
                let child = world
                    .root
                    .upper
                    .get(&outer)
                    .and_then(|table| table.upper.get(&inner))
                    .ok_or("missing nested child")?;
                assert!(child.wants == 0);
                assert!(child.keeps() > 0);
                assert_eq!(child.retries > 0, mask & (1 << bit) != 0);
            }
        }
    }
    Ok(())
}

#[derive(Default, fictionet_core::Fork)]
struct Allocation {
    #[fork]
    buffer: Option<fictionet_core::Buffer>,
    steps: u32,
}

impl Machine for Allocation {
    type FromBelow = core::convert::Infallible;
    type ToBelow = core::convert::Infallible;
    type FromAbove = core::convert::Infallible;
    type ToAbove = core::convert::Infallible;
    type LowerKey = core::convert::Infallible;
    type UpperKey = core::convert::Infallible;
    type Fact = core::convert::Infallible;

    fn step(
        &mut self,
        mem: &mut Mem,
        cx: &mut Cx,
        _: fictionet_core::In<Self>,
    ) -> fictionet_core::Out<Self> {
        self.steps = self.steps.saturating_add(1);
        if self.buffer.is_some() {
            return fictionet_core::Output::of(fictionet_core::Next {
                done: true,
                ..fictionet_core::Next::IDLE
            });
        }
        let wait = match cx.alloc(mem, fictionet_core::Size::Small) {
            Ok(buffer) => {
                self.buffer = Some(buffer);
                false
            }
            Err(fictionet_core::Refused::Wait) => true,
            Err(fictionet_core::Refused::Never) => false,
        };
        fictionet_core::Output::of(fictionet_core::Next {
            wait,
            done: !wait,
            ..fictionet_core::Next::IDLE
        })
    }
}

#[test]
fn an_over_retries_a_waiting_part_without_stepping_its_finished_part() -> Result<(), &'static str> {
    use fictionet_core::{Input, Size};

    let mut mem = Mem::heap(Size::Small.bytes());
    let mut cx = Cx {
        now: T0,
        account: mem.root(),
    };
    let mut over = Over::new(Allocation::default(), Allocation::default());
    let first = over.step(&mut mem, &mut cx, Input::Time);
    assert!(first.next.wait && !first.next.done);
    assert!(over.lower.buffer.is_some());
    assert!(over.upper.buffer.is_none());
    let before = over.lower.steps;
    let buffer = over.lower.buffer.take().ok_or("missing holding")?;
    mem.free(buffer);
    assert!(mem.next_ready());
    let resumed = over.step(&mut mem, &mut cx, Input::Retry);
    assert!(resumed.next.done && !resumed.next.wait);
    assert!(over.upper.buffer.is_some());
    assert_eq!(over.lower.steps, before);
    let before = (over.lower.steps, over.upper.steps);
    over.step(&mut mem, &mut cx, Input::Retry);
    over.step(&mut mem, &mut cx, Input::Time);
    assert_eq!((over.lower.steps, over.upper.steps), before);
    assert!(mem.audit().is_ok());
    Ok(())
}

#[test]
fn either_and_then_preserve_a_wait_until_the_allocation_completes() -> Result<(), &'static str> {
    use fictionet_core::{Either, Input, Size, Then};

    for first_arm in [false, true] {
        let mut mem = Mem::heap(Size::Small.bytes());
        let mut cx = Cx {
            now: T0,
            account: mem.root(),
        };
        let blocker = mem
            .grant(cx.account, Size::Small)
            .ok_or("missing blocker")?;
        let first = if first_arm {
            Either::A(Allocation::default())
        } else {
            Either::B(Allocation::default())
        };
        let mut machine = Then::new(first, |first, _: &Cx| first);
        let pending = machine.step(&mut mem, &mut cx, Input::Time);
        assert!(pending.next.wait && !pending.next.done);
        assert!(machine.second().is_none());
        mem.free(blocker);
        assert!(mem.next_ready());
        let finished = machine.step(&mut mem, &mut cx, Input::Retry);
        assert!(finished.next.done && !finished.next.wait);
        let second = machine.second().ok_or("missing second machine")?;
        let allocation = match second {
            Either::A(a) | Either::B(a) => a,
        };
        let buffer = allocation.buffer.as_ref().ok_or("missing allocation")?;
        assert_eq!(mem.holder(buffer), Some(cx.account));
        assert!(mem.audit().is_ok());
    }
    Ok(())
}

#[test]
fn a_ready_wait_is_copied_with_its_account_and_owned_independently() -> Result<(), &'static str> {
    let mut world = Driver::new(
        Allocation::default(),
        Mem::heap(fictionet_core::Size::Small.bytes()),
    );
    let root = world.mem.root();
    let account = world
        .mem
        .open(root, 0, fictionet_core::Size::Small.bytes())
        .ok_or("missing account")?;
    let blocker = world
        .mem
        .grant(root, fictionet_core::Size::Small)
        .ok_or("missing buffer")?;
    assert!(matches!(
        world.mem.alloc(account, fictionet_core::Size::Small),
        Err(fictionet_core::Refused::Wait)
    ));
    world.mem.free(blocker);
    let mut copy = world.clone();
    assert!(world.mem.next_ready());
    assert!(!world.mem.next_ready());
    let original = world
        .mem
        .alloc(account, fictionet_core::Size::Small)
        .map_err(|_| "unserved wait")?;
    world.mem.close(account);
    assert!(world.mem.holder(&original).is_none());
    assert!(copy.mem.next_ready());
    let copied = copy
        .mem
        .alloc(account, fictionet_core::Size::Small)
        .map_err(|_| "unserved copied wait")?;
    assert_eq!(copy.mem.holder(&copied), Some(account));
    assert!(!copy.mem.next_ready());
    copy.mem.free(copied);
    assert!(world.mem.audit().is_ok());
    assert!(copy.mem.audit().is_ok());
    Ok(())
}

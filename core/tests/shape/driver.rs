//! The driver: one frame in, then what is ready out; the clock; memory
//! that a machine waits for; and a world copied.

use fictionet_core::{Cx, Driver, Machine, Mem, Over};

use crate::T0;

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

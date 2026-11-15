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

struct Frames<'a> {
    remaining: &'a [&'a [u8]],
    held: Option<fictionet_core::Buffer>,
    pulls: usize,
    times: usize,
    at: Option<fictionet_core::Time>,
    error: Option<&'static str>,
}

impl Machine for Frames<'_> {
    type FromBelow = fictionet_core::Rise<fictionet_core::Buffer, core::convert::Infallible>;
    type ToBelow = fictionet_core::Buffer;
    type FromAbove = core::convert::Infallible;
    type ToAbove = core::convert::Infallible;
    type LowerKey = core::convert::Infallible;
    type UpperKey = core::convert::Infallible;
    type Fact = core::convert::Infallible;

    fn step(
        &mut self,
        mem: &mut Mem,
        cx: &mut Cx,
        input: fictionet_core::In<Self>,
    ) -> fictionet_core::Out<Self> {
        use fictionet_core::{Gave, Gives, Input, Next, Output, Rise, Side, Size, Takes};

        let mut gave = Gave::Nothing;
        match input {
            Input::Time => {
                self.times = self.times.saturating_add(1);
                self.at = self.at.filter(|at| *at > cx.now);
                if self.held.is_none()
                    && let Some((payload, rest)) = self.remaining.split_first()
                {
                    match Size::fitting(payload.len()).and_then(|size| cx.alloc(mem, size).ok()) {
                        Some(mut frame) => {
                            if mem.append(&mut frame, payload) == payload.len() {
                                self.held = Some(frame);
                                self.remaining = rest;
                            } else {
                                mem.free(frame);
                                self.error = Some("frame could not be written");
                            }
                        }
                        None => self.error = Some("frame could not be allocated"),
                    }
                }
            }
            Input::PullDown(Takes::Next) => {
                self.pulls = self.pulls.saturating_add(1);
                if let Some(frame) = self.held.take() {
                    gave = Gave::Down(frame);
                } else {
                    self.error = Some("pulled an empty source");
                }
            }
            Input::Above(never) | Input::Below(Rise::Fact(never)) => match never {},
            Input::Below(Rise::Item(frame)) => {
                mem.free(frame);
                self.error = Some("unexpected incoming frame");
            }
            _ => {}
        }
        Output {
            gave,
            next: Next {
                at: self.at,
                more: self.error.is_none() && self.held.is_none() && !self.remaining.is_empty(),
                below: Side {
                    takes: Takes::Nothing,
                    gives: if self.held.is_some() {
                        Gives::Item
                    } else {
                        Gives::Nothing
                    },
                },
                ..Next::IDLE
            },
        }
    }
}

#[test]
fn a_full_host_keeps_frames_in_the_machine_and_receives_them_all_in_order()
-> Result<(), &'static str> {
    use fictionet_core::{Driver, Size, Time};

    let payload = [7; 32];
    let traffic = [
        &payload[..1],
        &payload[..3],
        &payload[..7],
        &payload[..15],
        &payload[..31],
    ];
    for capacity in 1..=traffic.len() {
        let mut driver = Driver::new(
            Frames {
                remaining: &traffic,
                held: None,
                pulls: 0,
                times: 0,
                at: None,
                error: None,
            },
            Mem::heap(Size::Small.bytes()),
        );
        let mut received = 0usize;
        let mut bytes = 0usize;
        let mut previous_len = None;
        while received < traffic.len() {
            for _ in 0..3 {
                let pulls = driver.root.pulls;
                let received_before = received;
                driver.step(
                    Time(0),
                    core::iter::empty(),
                    || false,
                    |_| received = received.saturating_add(1),
                );
                assert!(driver.root.pulls == pulls);
                assert!(received == received_before);
                assert!(driver.root.held.is_some());
                assert!(driver.root.error.is_none());
                let held = driver.root.held.as_ref().ok_or("missing pending frame")?;
                let used = driver.mem.used(driver.mem.root());
                assert!(used >= held.len() && used > 0);
                assert!(driver.mem.audit().is_ok());
            }
            let before = received;
            let mut room = capacity;
            driver.step(
                Time(0),
                core::iter::empty(),
                || {
                    if let Some(left) = room.checked_sub(1) {
                        room = left;
                        true
                    } else {
                        false
                    }
                },
                |frame| {
                    assert!(previous_len.is_none_or(|len| frame.len() > len));
                    previous_len = Some(frame.len());
                    bytes = bytes.saturating_add(frame.len());
                    received = received.saturating_add(1);
                },
            );
            assert!(received > before);
            assert!(received.saturating_sub(before) <= capacity);
            assert!(driver.root.pulls == received);
            assert!(driver.root.error.is_none());
            assert!(driver.mem.audit().is_ok());
        }
        assert!(received == traffic.len());
        assert!(bytes == traffic.iter().map(|frame| frame.len()).sum());
        assert!(driver.root.remaining.is_empty() && driver.root.held.is_none());
        assert!(driver.mem.used(driver.mem.root()) == 0);
        assert!(driver.mem.audit().is_ok());
    }
    Ok(())
}

#[test]
fn a_full_host_still_allows_time_to_run_and_run_until_resumes_the_pending_frame()
-> Result<(), &'static str> {
    use fictionet_core::{Driver, Size, Time};

    let payload = [0; 8];
    let traffic = [&payload[..]];
    let mut driver = Driver::new(
        Frames {
            remaining: &traffic,
            held: None,
            pulls: 0,
            times: 0,
            at: Some(Time(5)),
            error: None,
        },
        Mem::heap(Size::Small.bytes()),
    );
    let mut received = false;
    driver.step(Time(0), core::iter::empty(), || false, |_| received = true);
    let times = driver.root.times;
    let pulls = driver.root.pulls;
    let used = driver.mem.used(driver.mem.root());
    driver.run_until(Time(0), Time(5), || false, |_, _| received = true);
    assert!(!received);
    assert!(driver.root.times > times);
    assert!(driver.root.pulls == pulls);
    assert!(driver.root.held.is_some());
    assert!(driver.mem.used(driver.mem.root()) == used);
    assert!(driver.next().at.is_none());
    driver.run_until(
        Time(5),
        Time(5),
        || true,
        |_, frame| {
            assert!(!received);
            assert!(!frame.is_empty());
            received = true;
        },
    );
    assert!(received);
    assert!(driver.root.held.is_none() && driver.root.remaining.is_empty());
    assert!(driver.root.error.is_none());
    assert!(driver.mem.used(driver.mem.root()) == 0 && driver.mem.audit().is_ok());
    Ok(())
}

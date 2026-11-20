//! Machines stacked with adapters: items cross every layer in one step,
//! and a machine is stepped only when it has work or a timer is due.

use fictionet_core::{Down, FromIter, Holds, Room, SM, Source, Stack, Time, Up, Wake};

/// Passes one item each way. Counts what it passed and how often it was
/// stepped.
#[derive(Default)]
struct Relay {
    up: Option<u32>,
    down: Option<u32>,
    passed: u32,
    steps: u32,
}

impl SM<Up<u32>> for Relay {
    fn step<I: Source<Up<u32>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        self.steps += 1;
        if self.up.is_some() {
            return None;
        }
        let Up(item) = inputs.next()?;
        self.up = Some(item);
        self.passed += 1;
        Some(now)
    }
}

impl SM<Down<u32>> for Relay {
    fn step<I: Source<Down<u32>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        self.steps += 1;
        if self.down.is_some() {
            return None;
        }
        let Down(item) = inputs.next()?;
        self.down = Some(item);
        self.passed += 1;
        Some(now)
    }
}

impl Source<Up<u32>> for Relay {
    fn next(&mut self) -> Option<Up<u32>> {
        self.up.take().map(Up)
    }
}

impl Source<Down<u32>> for Relay {
    fn next(&mut self) -> Option<Down<u32>> {
        self.down.take().map(Down)
    }
}

impl Room<Up<u32>> for Relay {
    fn room(&self) -> bool {
        self.up.is_none()
    }
}

impl Room<Down<u32>> for Relay {
    fn room(&self) -> bool {
        self.down.is_none()
    }
}

impl Holds<Up<u32>> for Relay {
    fn holds(&self) -> bool {
        self.up.is_some()
    }
}

impl Holds<Down<u32>> for Relay {
    fn holds(&self) -> bool {
        self.down.is_some()
    }
}

impl Wake for Relay {
    fn wake(&self) -> Option<Time> {
        None
    }
}

/// Sends back down everything it takes from below.
#[derive(Default)]
struct Echo {
    held: Option<u32>,
}

impl SM<Up<u32>> for Echo {
    fn step<I: Source<Up<u32>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        if self.held.is_some() {
            return None;
        }
        let Up(item) = inputs.next()?;
        self.held = Some(item);
        Some(now)
    }
}

impl Source<Down<u32>> for Echo {
    fn next(&mut self) -> Option<Down<u32>> {
        self.held.take().map(Down)
    }
}

impl Room<Up<u32>> for Echo {
    fn room(&self) -> bool {
        self.held.is_none()
    }
}

impl Holds<Down<u32>> for Echo {
    fn holds(&self) -> bool {
        self.held.is_some()
    }
}

impl Wake for Echo {
    fn wake(&self) -> Option<Time> {
        None
    }
}

/// Takes one item from below and gives it up once its moment has come.
#[derive(Default)]
struct Delay {
    waiting: Option<(u32, Time)>,
    up: Option<u32>,
    steps: u32,
}

impl Delay {
    const WAIT: u64 = 10;

    /// Releases the waiting item if its moment has come and the upward
    /// place is free.
    fn release(&mut self, now: Time) -> bool {
        let Some((item, at)) = self.waiting else {
            return false;
        };
        if at > now || self.up.is_some() {
            return false;
        }
        self.waiting = None;
        self.up = Some(item);
        true
    }
}

impl SM<Up<u32>> for Delay {
    fn step<I: Source<Up<u32>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        self.steps += 1;
        let released = self.release(now);
        let took = if self.waiting.is_none()
            && let Some(Up(item)) = inputs.next()
        {
            self.waiting = Some((item, Time(now.0 + Self::WAIT)));
            true
        } else {
            false
        };
        if released | took {
            Some(now)
        } else {
            self.wake()
        }
    }
}

impl SM<Down<u32>> for Delay {
    fn step<I: Source<Down<u32>>>(&mut self, now: Time, _: &mut I) -> Option<Time> {
        self.steps += 1;
        if self.release(now) {
            Some(now)
        } else {
            self.wake()
        }
    }
}

impl Source<Up<u32>> for Delay {
    fn next(&mut self) -> Option<Up<u32>> {
        self.up.take().map(Up)
    }
}

impl Source<Down<u32>> for Delay {
    fn next(&mut self) -> Option<Down<u32>> {
        None
    }
}

impl Room<Up<u32>> for Delay {
    fn room(&self) -> bool {
        self.waiting.is_none()
    }
}

impl Room<Down<u32>> for Delay {
    fn room(&self) -> bool {
        false
    }
}

impl Holds<Up<u32>> for Delay {
    fn holds(&self) -> bool {
        self.up.is_some()
    }
}

impl Holds<Down<u32>> for Delay {
    fn holds(&self) -> bool {
        false
    }
}

impl Wake for Delay {
    fn wake(&self) -> Option<Time> {
        let (_, at) = self.waiting?;
        if self.up.is_some() {
            return None;
        }
        Some(at)
    }
}

/// Adds one to everything it takes from below, and passes what it takes
/// from above on as it is. Holds one item each way.
#[derive(Default)]
struct AddOne {
    up: Option<u32>,
    down: Option<u32>,
}

impl SM<Up<u32>> for AddOne {
    fn step<I: Source<Up<u32>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        if self.up.is_some() {
            return None;
        }
        let Up(item) = inputs.next()?;
        self.up = Some(item + 1);
        Some(now)
    }
}

impl SM<Down<u32>> for AddOne {
    fn step<I: Source<Down<u32>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        if self.down.is_some() {
            return None;
        }
        let Down(item) = inputs.next()?;
        self.down = Some(item);
        Some(now)
    }
}

impl Source<Up<u32>> for AddOne {
    fn next(&mut self) -> Option<Up<u32>> {
        self.up.take().map(Up)
    }
}

impl Source<Down<u32>> for AddOne {
    fn next(&mut self) -> Option<Down<u32>> {
        self.down.take().map(Down)
    }
}

impl Room<Up<u32>> for AddOne {
    fn room(&self) -> bool {
        self.up.is_none()
    }
}

impl Room<Down<u32>> for AddOne {
    fn room(&self) -> bool {
        self.down.is_none()
    }
}

impl Holds<Up<u32>> for AddOne {
    fn holds(&self) -> bool {
        self.up.is_some()
    }
}

impl Holds<Down<u32>> for AddOne {
    fn holds(&self) -> bool {
        self.down.is_some()
    }
}

impl Wake for AddOne {
    fn wake(&self) -> Option<Time> {
        None
    }
}

const fn nothing() -> FromIter<core::iter::Empty<Up<u32>>> {
    FromIter(core::iter::empty())
}

#[test]
fn items_cross_three_layers_both_ways_in_one_step() {
    // No annotation: `new` finds the item types from the machines.
    let relays = Stack::new(Relay::default(), Relay::default());
    let mut stack = Stack::new(relays, Stack::new(AddOne::default(), Echo::default()));
    let mut wire = FromIter([Up(7u32)].into_iter());

    let now = Time(3);
    let answer = SM::<Up<u32>>::step(&mut stack, now, &mut wire);

    assert_eq!(answer, Some(now), "the step did something");
    let Some(Down(back)) = Source::<Down<u32>>::next(&mut stack) else {
        panic!("the echo's answer reached the bottom of the stack");
    };
    assert_eq!(
        back, 8,
        "the item went up through AddOne and came back down"
    );
    assert_eq!(
        stack.lower().lower().passed,
        2,
        "the bottom relay passed it up and down"
    );
    assert_eq!(
        stack.lower().upper().passed,
        2,
        "the middle relay passed it up and down"
    );
    assert!(Source::<Down<u32>>::next(&mut stack).is_none());
}

#[test]
fn a_step_with_nothing_to_do_steps_only_the_machine_it_was_given() {
    let relays = Stack::new(Relay::default(), Relay::default());
    let mut stack = Stack::new(relays, Relay::default());

    let answer = SM::<Up<u32>>::step(&mut stack, Time(1), &mut nothing());

    assert_eq!(answer, None, "nothing happened and no machine has a timer");
    assert_eq!(stack.lower().lower().steps, 1, "the bottom took the step");
    assert_eq!(stack.lower().upper().steps, 0);
    assert_eq!(stack.upper().steps, 0);
}

#[test]
fn each_machine_steps_once_for_an_item_that_passes_it() {
    let relays = Stack::new(Relay::default(), Relay::default());
    let mut stack = Stack::new(relays, Relay::default());
    let mut wire = FromIter([Up(7u32)].into_iter());

    let answer = SM::<Up<u32>>::step(&mut stack, Time(1), &mut wire);

    assert_eq!(answer, Some(Time(1)));
    assert_eq!(stack.lower().lower().steps, 1);
    assert_eq!(stack.lower().upper().steps, 1);
    assert_eq!(stack.upper().steps, 1);
    let Some(Up(item)) = Source::<Up<u32>>::next(&mut stack) else {
        panic!("the item reached the top");
    };
    assert_eq!(item, 7);
}

#[test]
fn a_pull_that_makes_room_inside_the_stack_asks_for_a_step() {
    let mut stack = Stack::new(Relay::default(), Relay::default());
    let mut wire = FromIter([Up(1u32), Up(2)].into_iter());

    // Both relays fill: the second item waits in the lower one.
    assert_eq!(
        SM::<Up<u32>>::step(&mut stack, Time(1), &mut wire),
        Some(Time(1))
    );
    assert_eq!(
        SM::<Up<u32>>::step(&mut stack, Time(1), &mut wire),
        Some(Time(1))
    );
    assert_eq!(SM::<Up<u32>>::step(&mut stack, Time(1), &mut wire), None);
    assert_eq!(stack.wake(), None, "the stack is at rest");

    let Some(Up(first)) = Source::<Up<u32>>::next(&mut stack) else {
        panic!("the first item is at the top");
    };
    assert_eq!(first, 1);
    assert_eq!(
        stack.wake(),
        Some(Time(0)),
        "the waiting item can cross now, at any moment"
    );

    assert_eq!(
        SM::<Up<u32>>::step(&mut stack, Time(1), &mut wire),
        Some(Time(1))
    );
    let Some(Up(second)) = Source::<Up<u32>>::next(&mut stack) else {
        panic!("the second item crossed");
    };
    assert_eq!(second, 2);
}

#[test]
fn a_timer_in_the_upper_machine_is_stepped_when_it_is_due_and_not_before() {
    let mut stack = Stack::new(Relay::default(), Delay::default());
    let mut wire = FromIter([Up(5u32)].into_iter());

    assert_eq!(
        SM::<Up<u32>>::step(&mut stack, Time(1), &mut wire),
        Some(Time(1))
    );
    assert_eq!(
        SM::<Up<u32>>::step(&mut stack, Time(1), &mut wire),
        Some(Time(11)),
        "the stack answers the upper machine's wake"
    );
    let steps = stack.upper().steps;

    assert_eq!(
        SM::<Up<u32>>::step(&mut stack, Time(10), &mut wire),
        Some(Time(11))
    );
    assert_eq!(stack.upper().steps, steps, "not due: not stepped");

    assert_eq!(
        SM::<Up<u32>>::step(&mut stack, Time(11), &mut wire),
        Some(Time(11))
    );
    assert_eq!(stack.upper().steps, steps + 1, "due: stepped once");
    let Some(Up(item)) = Source::<Up<u32>>::next(&mut stack) else {
        panic!("the delayed item came up");
    };
    assert_eq!(item, 5);
}

use fictionet_core::{Adapter, Down, FromIter, SM, Source, Stack, Time, Up};

/// Passes one item each way and counts what it passed.
#[derive(Default)]
struct Relay {
    up: Option<u32>,
    down: Option<u32>,
    passed: u32,
}

impl SM<Up<u32>> for Relay {
    fn step<I: Source<Up<u32>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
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

/// Adds one to everything going up.
struct AddOne;

impl Adapter for AddOne {
    type LowerGives = u32;
    type UpperTakes = u32;
    type UpperGives = u32;
    type LowerTakes = u32;

    fn up(item: u32) -> u32 {
        item + 1
    }

    fn down(item: u32) -> u32 {
        item
    }
}

#[test]
fn items_cross_three_layers_both_ways_in_one_step() {
    // No annotation: `new` finds the item types from the machines.
    let relays = Stack::new(Relay::default(), Relay::default());
    let mut stack = Stack::with_adapter(relays, Echo::default(), AddOne);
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

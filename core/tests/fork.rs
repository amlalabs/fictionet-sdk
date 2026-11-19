//! One lower machine with two faces and an upper machine on each: every
//! item reaches the upper machine of its face, both upper machines send
//! down through the one lower machine, and a machine is stepped only when
//! it has a reason to step.

use fictionet_core::{Down, Fork, FromIter, Holds, Room, SM, Source, Time, Up, Wake};

/// An item of the lower machine's first face.
#[derive(Debug, PartialEq, Eq)]
struct Even(u32);

/// An item of the lower machine's second face.
#[derive(Debug, PartialEq, Eq)]
struct Odd(u32);

/// Takes numbers from below and gives the even ones up on one face and the
/// odd ones on the other. Takes from above on either face and gives the
/// number down. Holds one item for each face and one going down.
#[derive(Default)]
struct Split {
    even: Option<u32>,
    odd: Option<u32>,
    down: Option<u32>,
    steps: u32,
}

impl SM<Up<u32>> for Split {
    fn step<I: Source<Up<u32>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        self.steps += 1;
        if self.even.is_some() || self.odd.is_some() {
            return None;
        }
        let Up(item) = inputs.next()?;
        if item % 2 == 0 {
            self.even = Some(item);
        } else {
            self.odd = Some(item);
        }
        Some(now)
    }
}

impl SM<Down<Even>> for Split {
    fn step<I: Source<Down<Even>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        self.steps += 1;
        if self.down.is_some() {
            return None;
        }
        let Down(Even(item)) = inputs.next()?;
        self.down = Some(item);
        Some(now)
    }
}

impl SM<Down<Odd>> for Split {
    fn step<I: Source<Down<Odd>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        self.steps += 1;
        if self.down.is_some() {
            return None;
        }
        let Down(Odd(item)) = inputs.next()?;
        self.down = Some(item);
        Some(now)
    }
}

impl Source<Up<Even>> for Split {
    fn next(&mut self) -> Option<Up<Even>> {
        self.even.take().map(|item| Up(Even(item)))
    }
}

impl Source<Up<Odd>> for Split {
    fn next(&mut self) -> Option<Up<Odd>> {
        self.odd.take().map(|item| Up(Odd(item)))
    }
}

impl Source<Down<u32>> for Split {
    fn next(&mut self) -> Option<Down<u32>> {
        self.down.take().map(Down)
    }
}

impl Room<Up<u32>> for Split {
    fn room(&self) -> bool {
        self.even.is_none() && self.odd.is_none()
    }
}

impl Room<Down<Even>> for Split {
    fn room(&self) -> bool {
        self.down.is_none()
    }
}

impl Room<Down<Odd>> for Split {
    fn room(&self) -> bool {
        self.down.is_none()
    }
}

impl Holds<Up<Even>> for Split {
    fn holds(&self) -> bool {
        self.even.is_some()
    }
}

impl Holds<Up<Odd>> for Split {
    fn holds(&self) -> bool {
        self.odd.is_some()
    }
}

impl Holds<Down<u32>> for Split {
    fn holds(&self) -> bool {
        self.down.is_some()
    }
}

impl Wake for Split {
    fn wake(&self) -> Option<Time> {
        None
    }
}

/// Passes one `T` each way and counts how often it was stepped.
struct Relay<T> {
    up: Option<T>,
    down: Option<T>,
    steps: u32,
}

impl<T> Default for Relay<T> {
    fn default() -> Self {
        Self {
            up: None,
            down: None,
            steps: 0,
        }
    }
}

impl<T> SM<Up<T>> for Relay<T> {
    fn step<I: Source<Up<T>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        self.steps += 1;
        if self.up.is_some() {
            return None;
        }
        let Up(item) = inputs.next()?;
        self.up = Some(item);
        Some(now)
    }
}

impl<T> SM<Down<T>> for Relay<T> {
    fn step<I: Source<Down<T>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        self.steps += 1;
        if self.down.is_some() {
            return None;
        }
        let Down(item) = inputs.next()?;
        self.down = Some(item);
        Some(now)
    }
}

impl<T> Source<Up<T>> for Relay<T> {
    fn next(&mut self) -> Option<Up<T>> {
        self.up.take().map(Up)
    }
}

impl<T> Source<Down<T>> for Relay<T> {
    fn next(&mut self) -> Option<Down<T>> {
        self.down.take().map(Down)
    }
}

impl<T> Room<Up<T>> for Relay<T> {
    fn room(&self) -> bool {
        self.up.is_none()
    }
}

impl<T> Room<Down<T>> for Relay<T> {
    fn room(&self) -> bool {
        self.down.is_none()
    }
}

impl<T> Holds<Up<T>> for Relay<T> {
    fn holds(&self) -> bool {
        self.up.is_some()
    }
}

impl<T> Holds<Down<T>> for Relay<T> {
    fn holds(&self) -> bool {
        self.down.is_some()
    }
}

impl<T> Wake for Relay<T> {
    fn wake(&self) -> Option<Time> {
        None
    }
}

fn fork() -> impl ForkUnderTest {
    Fork::new(
        Split::default(),
        Relay::<Even>::default(),
        Relay::<Odd>::default(),
    )
}

/// What the tests do with the fork, so that its adapter types are written
/// nowhere: `new` finds them from the machines.
trait ForkUnderTest: SM<Up<u32>> + Source<Down<u32>> + Wake {
    fn give_first(&mut self, now: Time, item: u32) -> Option<Time>;
    fn give_second(&mut self, now: Time, item: u32) -> Option<Time>;
    fn idle_first(&mut self, now: Time) -> Option<Time>;
    fn take_first(&mut self) -> Option<Even>;
    fn take_second(&mut self) -> Option<Odd>;
    fn steps(&self) -> (u32, u32, u32);
}

impl<A, C> ForkUnderTest for Fork<Split, Relay<Even>, Relay<Odd>, A, C>
where
    A: fictionet_core::Adapter<
            LowerGives = Even,
            UpperTakes = Even,
            UpperGives = Even,
            LowerTakes = Even,
        >,
    C: fictionet_core::Adapter<
            LowerGives = Odd,
            UpperTakes = Odd,
            UpperGives = Odd,
            LowerTakes = Odd,
        >,
{
    fn give_first(&mut self, now: Time, item: u32) -> Option<Time> {
        self.step_first(now, &mut FromIter([Down(Even(item))].into_iter()))
    }

    fn give_second(&mut self, now: Time, item: u32) -> Option<Time> {
        self.step_second(now, &mut FromIter([Down(Odd(item))].into_iter()))
    }

    fn idle_first(&mut self, now: Time) -> Option<Time> {
        self.step_first(now, &mut FromIter(core::iter::empty::<Down<Even>>()))
    }

    fn take_first(&mut self) -> Option<Even> {
        self.next_first().map(|Up(item)| item)
    }

    fn take_second(&mut self) -> Option<Odd> {
        self.next_second().map(|Up(item)| item)
    }

    fn steps(&self) -> (u32, u32, u32) {
        (self.base().steps, self.first().steps, self.second().steps)
    }
}

const fn nothing() -> FromIter<core::iter::Empty<Up<u32>>> {
    FromIter(core::iter::empty())
}

#[test]
fn each_item_reaches_the_upper_machine_of_its_face() {
    let mut fork = fork();
    let mut wire = FromIter([Up(2u32), Up(3)].into_iter());
    let now = Time(1);

    assert_eq!(SM::<Up<u32>>::step(&mut fork, now, &mut wire), Some(now));
    assert_eq!(SM::<Up<u32>>::step(&mut fork, now, &mut wire), Some(now));
    assert_eq!(SM::<Up<u32>>::step(&mut fork, now, &mut wire), None);

    assert_eq!(
        fork.take_first(),
        Some(Even(2)),
        "the even item is on the first face"
    );
    assert_eq!(
        fork.take_second(),
        Some(Odd(3)),
        "the odd item is on the second"
    );
    assert_eq!(fork.take_first(), None);
    assert_eq!(fork.take_second(), None);
}

#[test]
fn both_upper_machines_send_down_through_the_one_lower_machine() {
    let mut fork = fork();
    let now = Time(1);

    assert_eq!(fork.give_first(now, 4), Some(now));
    let Some(Down(first)) = Source::<Down<u32>>::next(&mut fork) else {
        panic!("what the first upper machine sent reached the bottom");
    };
    assert_eq!(first, 4);

    assert_eq!(fork.give_second(now, 5), Some(now));
    let Some(Down(second)) = Source::<Down<u32>>::next(&mut fork) else {
        panic!("what the second upper machine sent reached the bottom");
    };
    assert_eq!(second, 5);
    assert!(Source::<Down<u32>>::next(&mut fork).is_none());
}

#[test]
fn a_step_with_nothing_to_do_steps_only_the_machine_it_was_given() {
    let mut fork = fork();

    assert_eq!(
        SM::<Up<u32>>::step(&mut fork, Time(1), &mut nothing()),
        None
    );
    assert_eq!(
        fork.steps(),
        (1, 0, 0),
        "from below: the lower machine alone"
    );

    assert_eq!(fork.idle_first(Time(1)), None);
    assert_eq!(
        fork.steps(),
        (1, 1, 0),
        "from the first face: the first upper alone"
    );
}

#[test]
fn an_item_steps_only_the_machines_on_its_way() {
    let mut fork = fork();
    let mut wire = FromIter([Up(3u32)].into_iter());

    assert_eq!(
        SM::<Up<u32>>::step(&mut fork, Time(1), &mut wire),
        Some(Time(1))
    );

    assert_eq!(
        fork.steps(),
        (1, 0, 1),
        "an odd item passes the lower machine and the second upper, not the first"
    );
}

#[test]
fn a_pull_on_one_face_that_makes_room_asks_for_a_step() {
    let mut fork = fork();
    let mut wire = FromIter([Up(3u32), Up(5), Up(2)].into_iter());
    let now = Time(1);

    // The second upper machine fills, and the next odd item waits in the
    // lower machine.
    assert_eq!(SM::<Up<u32>>::step(&mut fork, now, &mut wire), Some(now));
    assert_eq!(SM::<Up<u32>>::step(&mut fork, now, &mut wire), Some(now));
    assert_eq!(SM::<Up<u32>>::step(&mut fork, now, &mut wire), None);
    assert_eq!(fork.wake(), None, "the fork is at rest");

    assert_eq!(fork.take_second(), Some(Odd(3)));
    assert_eq!(
        fork.wake(),
        Some(Time(0)),
        "the waiting item can cross now, at any moment"
    );

    assert_eq!(SM::<Up<u32>>::step(&mut fork, now, &mut wire), Some(now));
    assert_eq!(fork.take_second(), Some(Odd(5)));
    assert_eq!(SM::<Up<u32>>::step(&mut fork, now, &mut wire), Some(now));
    assert_eq!(fork.take_first(), Some(Even(2)));
}

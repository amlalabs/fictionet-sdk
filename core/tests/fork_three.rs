//! One lower machine with three faces and an upper machine on each, joined
//! by nesting `Fork`: `Stack::new(Fork::new(lower, first, second), third)`.
//! Every item reaches the upper machine of its face, all three upper
//! machines send down through the one lower machine, and a machine is
//! stepped only when it has a reason to step.

use fictionet_core::{Down, Fork, FromIter, Holds, Room, SM, Source, Stack, Time, Up, Wake};

/// An item of the lower machine's first face: a number that is 0 mod 3.
#[derive(Debug, PartialEq, Eq)]
struct Zero(u32);

/// An item of the second face: 1 mod 3.
#[derive(Debug, PartialEq, Eq)]
struct One(u32);

/// An item of the third face: 2 mod 3.
#[derive(Debug, PartialEq, Eq)]
struct Two(u32);

/// Takes numbers from below and gives each up on the face its remainder
/// mod 3 names. Takes from above on any face and gives the number down.
/// Holds one item for each face and one going down.
#[derive(Default)]
struct Split {
    up: [Option<u32>; 3],
    down: Option<u32>,
    steps: u32,
}

impl Split {
    fn take_down(&mut self, now: Time, item: Option<u32>) -> Option<Time> {
        self.down = Some(item?);
        Some(now)
    }
}

impl SM<Up<u32>> for Split {
    fn step<I: Source<Up<u32>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        self.steps += 1;
        if self.up.iter().any(Option::is_some) {
            return None;
        }
        let Up(item) = inputs.next()?;
        self.up[(item % 3) as usize] = Some(item);
        Some(now)
    }
}

macro_rules! face {
    ($item:ident, $at:literal) => {
        impl SM<Down<$item>> for Split {
            fn step<I: Source<Down<$item>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
                self.steps += 1;
                if self.down.is_some() {
                    return None;
                }
                let item = inputs.next().map(|Down($item(item))| item);
                self.take_down(now, item)
            }
        }

        impl Source<Up<$item>> for Split {
            fn next(&mut self) -> Option<Up<$item>> {
                self.up[$at].take().map(|item| Up($item(item)))
            }
        }

        impl Room<Down<$item>> for Split {
            fn room(&self) -> bool {
                self.down.is_none()
            }
        }

        impl Holds<Up<$item>> for Split {
            fn holds(&self) -> bool {
                self.up[$at].is_some()
            }
        }
    };
}

face!(Zero, 0);
face!(One, 1);
face!(Two, 2);

impl Source<Down<u32>> for Split {
    fn next(&mut self) -> Option<Down<u32>> {
        self.down.take().map(Down)
    }
}

impl Room<Up<u32>> for Split {
    fn room(&self) -> bool {
        self.up.iter().all(Option::is_none)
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

fn three() -> impl ThreeUnderTest {
    Stack::new(
        Fork::new(
            Split::default(),
            Relay::<Zero>::default(),
            Relay::<One>::default(),
        ),
        Relay::<Two>::default(),
    )
}

/// What the tests do with the three, so that its adapter types are written
/// nowhere: `new` finds them from the machines.
trait ThreeUnderTest: SM<Up<u32>> + Source<Down<u32>> + Wake {
    fn give(&mut self, now: Time, face: usize, item: u32) -> Option<Time>;
    fn idle_first(&mut self, now: Time) -> Option<Time>;
    fn take(&mut self, face: usize) -> Option<u32>;
    fn steps(&self) -> [u32; 4];
}

impl<A, C, D> ThreeUnderTest for Stack<Fork<Split, Relay<Zero>, Relay<One>, A, C>, Relay<Two>, D>
where
    A: fictionet_core::Adapter<
            LowerGives = Zero,
            UpperTakes = Zero,
            UpperGives = Zero,
            LowerTakes = Zero,
        >,
    C: fictionet_core::Adapter<
            LowerGives = One,
            UpperTakes = One,
            UpperGives = One,
            LowerTakes = One,
        >,
    D: fictionet_core::Adapter<
            LowerGives = Two,
            UpperTakes = Two,
            UpperGives = Two,
            LowerTakes = Two,
        >,
{
    fn give(&mut self, now: Time, face: usize, item: u32) -> Option<Time> {
        match face {
            0 => self.step_first(now, &mut FromIter([Down(Zero(item))].into_iter())),
            1 => self.step_second(now, &mut FromIter([Down(One(item))].into_iter())),
            _ => SM::<Down<Two>>::step(self, now, &mut FromIter([Down(Two(item))].into_iter())),
        }
    }

    fn idle_first(&mut self, now: Time) -> Option<Time> {
        self.step_first(now, &mut FromIter(core::iter::empty::<Down<Zero>>()))
    }

    fn take(&mut self, face: usize) -> Option<u32> {
        match face {
            0 => self.next_first().map(|Up(Zero(item))| item),
            1 => self.next_second().map(|Up(One(item))| item),
            _ => Source::<Up<Two>>::next(self).map(|Up(Two(item))| item),
        }
    }

    fn steps(&self) -> [u32; 4] {
        let fork = self.lower();
        [
            fork.base().steps,
            fork.first().steps,
            fork.second().steps,
            self.upper().steps,
        ]
    }
}

const fn nothing() -> FromIter<core::iter::Empty<Up<u32>>> {
    FromIter(core::iter::empty())
}

#[test]
fn each_item_reaches_the_upper_machine_of_its_face() {
    let mut three = three();
    let mut wire = FromIter([Up(3u32), Up(4), Up(5)].into_iter());
    let now = Time(1);

    for _ in 0..3 {
        assert_eq!(SM::<Up<u32>>::step(&mut three, now, &mut wire), Some(now));
    }
    assert_eq!(SM::<Up<u32>>::step(&mut three, now, &mut wire), None);

    for (face, item) in [(0, 3), (1, 4), (2, 5)] {
        assert_eq!(three.take(face), Some(item), "face {face}");
        assert_eq!(three.take(face), None, "face {face} gave one item");
    }
}

#[test]
fn all_three_upper_machines_send_down_through_the_one_lower_machine() {
    let mut three = three();
    let now = Time(1);

    for (face, item) in [(0, 6), (1, 7), (2, 8)] {
        assert_eq!(three.give(now, face, item), Some(now), "face {face}");
        let Some(Down(sent)) = Source::<Down<u32>>::next(&mut three) else {
            panic!("what upper machine {face} sent reached the bottom");
        };
        assert_eq!(sent, item);
    }
    assert!(Source::<Down<u32>>::next(&mut three).is_none());
}

#[test]
fn a_step_with_nothing_to_do_steps_only_the_machine_it_was_given() {
    let mut three = three();

    assert_eq!(
        SM::<Up<u32>>::step(&mut three, Time(1), &mut nothing()),
        None
    );
    assert_eq!(
        three.steps(),
        [1, 0, 0, 0],
        "from below: the lower machine alone"
    );

    assert_eq!(three.idle_first(Time(1)), None);
    assert_eq!(
        three.steps(),
        [1, 1, 0, 0],
        "from the first face: the first upper alone"
    );
}

#[test]
fn an_item_steps_only_the_machines_on_its_way() {
    let mut three = three();
    let mut wire = FromIter([Up(2u32)].into_iter());

    assert_eq!(
        SM::<Up<u32>>::step(&mut three, Time(1), &mut wire),
        Some(Time(1))
    );
    assert_eq!(
        three.steps(),
        [1, 0, 0, 1],
        "an item for the third face passes the lower machine and the third upper alone"
    );
}

#[test]
fn a_pull_on_the_third_face_that_makes_room_asks_for_a_step() {
    let mut three = three();
    let mut wire = FromIter([Up(2u32), Up(5), Up(3)].into_iter());
    let now = Time(1);

    // The third upper machine fills, and the next item for it waits in the
    // lower machine.
    assert_eq!(SM::<Up<u32>>::step(&mut three, now, &mut wire), Some(now));
    assert_eq!(SM::<Up<u32>>::step(&mut three, now, &mut wire), Some(now));
    assert_eq!(SM::<Up<u32>>::step(&mut three, now, &mut wire), None);
    assert_eq!(three.wake(), None, "the three are at rest");

    assert_eq!(three.take(2), Some(2));
    assert_eq!(
        three.wake(),
        Some(Time(0)),
        "the waiting item can cross now, at any moment"
    );

    assert_eq!(SM::<Up<u32>>::step(&mut three, now, &mut wire), Some(now));
    assert_eq!(three.take(2), Some(5));
    assert_eq!(SM::<Up<u32>>::step(&mut three, now, &mut wire), Some(now));
    assert_eq!(three.take(0), Some(3));
}

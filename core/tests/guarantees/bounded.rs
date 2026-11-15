//! The bounded pieces, proved with Kani for every input: the pull rule,
//! when a machine is due, one step of `Over` over two parts that say and
//! give anything they like, the handover of `Then`, and the choice of
//! `Either`.
//!
//! The parts keep the two rules every machine keeps: a part gives only in
//! answer to a pull, and it never raises the work left in the turn.

use fictionet_core::{
    AccountId, Arm, Cx, Either, Gave, Gives, Held, In, Input, Machine, Mem, Never, Next, Out,
    Output, Over, Path, Rise, Side, Takes, Then, Time, pull,
};

/// The most work a proved step is given, and so the most things it can
/// carry.
const WORK: u32 = 3;

/// The things a part can be given or give in the steps of one proof.
const ROOM: usize = 8;

/// What crossed one side of a part in one direction, in order.
#[derive(Clone, Copy)]
struct Tally {
    seen: [u32; ROOM],
    count: usize,
}

impl Tally {
    const NONE: Tally = Tally {
        seen: [0; ROOM],
        count: 0,
    };

    fn add(&mut self, one: u32) {
        if let Some(place) = self.seen.get_mut(self.count) {
            *place = one;
        }
        self.count += 1;
    }

    /// True when the two are the same things in the same order.
    fn same(&self, other: &Tally) -> bool {
        self.count == other.count
            && self
                .seen
                .iter()
                .zip(&other.seen)
                .all(|(one, other)| one == other)
    }

    fn last(&self) -> Option<u32> {
        self.count
            .checked_sub(1)
            .and_then(|at| self.seen.get(at))
            .copied()
    }
}

/// One byte of a plain side with facts, lent or not.
#[derive(Clone, Copy)]
struct Byte<const LENT: bool>(u8);

impl<const LENT: bool> Held for Byte<LENT> {
    const LENT: bool = LENT;

    fn hand(&self, _mem: &mut Mem<'_>, _to: AccountId) -> bool {
        true
    }
}

fn any_takes() -> Takes<Never> {
    if kani::any() {
        Takes::Next
    } else {
        Takes::Nothing
    }
}

fn any_gives() -> Gives {
    match kani::any::<u8>() % 3 {
        0 => Gives::Nothing,
        1 => Gives::Item,
        _ => Gives::Fact,
    }
}

fn any_next() -> Next<Never, Never> {
    Next {
        at: kani::any::<bool>().then(|| Time(kani::any())),
        more: kani::any(),
        done: kani::any(),
        below: Side {
            takes: any_takes(),
            gives: any_gives(),
        },
        above: Side {
            takes: any_takes(),
            gives: any_gives(),
        },
    }
}

/// How a thing going up reads in a tally: a fact apart from a byte.
fn read<const LENT: bool>(up: &Rise<Byte<LENT>, u8>) -> u32 {
    match up {
        Rise::Item(byte) => u32::from(byte.0),
        Rise::Fact(fact) => 256 + u32::from(*fact),
    }
}

/// A part that says anything and gives anything, and keeps a tally of
/// what crossed each of its sides.
struct Part<const LENT: bool> {
    said: Next<Never, Never>,
    steps: u32,
    first_was_time: bool,
    stepped_when_done: bool,
    took_below: Tally,
    used_below: Tally,
    gave_down: Tally,
    heard_below: Tally,
    took_above: Tally,
    used_above: Tally,
    gave_up: Tally,
    heard_above: Tally,
    last_used: usize,
}

impl<const LENT: bool> Part<LENT> {
    fn new() -> Self {
        Part {
            said: Next::START,
            steps: 0,
            first_was_time: false,
            stepped_when_done: false,
            took_below: Tally::NONE,
            used_below: Tally::NONE,
            gave_down: Tally::NONE,
            heard_below: Tally::NONE,
            took_above: Tally::NONE,
            used_above: Tally::NONE,
            gave_up: Tally::NONE,
            heard_above: Tally::NONE,
            last_used: 0,
        }
    }
}

impl<const LENT: bool> Machine for Part<LENT> {
    type FromBelow = Rise<Byte<LENT>, u8>;
    type ToBelow = Byte<LENT>;
    type FromAbove = Byte<LENT>;
    type ToAbove = Rise<Byte<LENT>, u8>;
    type LowerKey = Never;
    type UpperKey = Never;
    type Fact = u8;

    fn step(&mut self, _mem: &mut Mem<'_>, _cx: &mut Cx, input: In<Self>) -> Out<Self> {
        if self.steps == 0 {
            self.first_was_time = matches!(input, Input::Time);
        }
        if self.said.done {
            self.stepped_when_done = true;
        }
        self.steps += 1;
        let used = usize::from(kani::any::<u8>());
        let mut gave = Gave::Nothing;
        match input {
            Input::Below(up) => {
                self.took_below.add(read(&up));
                self.used_below.add(used as u32);
            }
            Input::Above(byte) => {
                self.took_above.add(u32::from(byte.0));
                self.used_above.add(used as u32);
            }
            Input::PullDown(_) => {
                if kani::any() {
                    let byte: u8 = kani::any();
                    self.gave_down.add(u32::from(byte));
                    gave = Gave::Down(Byte(byte));
                }
            }
            Input::PullUp(_) => {
                if kani::any() {
                    let up = if kani::any() {
                        Rise::Item(Byte(kani::any()))
                    } else {
                        Rise::Fact(kani::any())
                    };
                    self.gave_up.add(read(&up));
                    gave = Gave::Up(up);
                }
            }
            Input::UsedBelow(count) => self.heard_below.add(count as u32),
            Input::UsedAbove(count) => self.heard_above.add(count as u32),
            Input::Time | Input::Retry => {}
        }
        self.said = any_next();
        self.last_used = used;
        Output {
            gave,
            used,
            next: self.said,
        }
    }
}

fn any_input<const LENT: bool>() -> In<Part<LENT>> {
    match kani::any::<u8>() % 8 {
        0 => Input::Below(Rise::Item(Byte(kani::any()))),
        1 => Input::Below(Rise::Fact(kani::any())),
        2 => Input::Above(Byte(kani::any())),
        3 => Input::Time,
        4 => Input::Retry,
        5 => Input::PullDown(None),
        6 => Input::PullUp(None),
        _ => Input::UsedBelow(usize::from(kani::any::<u8>())),
    }
}

/// Steps a machine once with any time and up to `WORK` units of work.
fn step_any<M: Machine>(machine: &mut M, mem: &mut Mem<'_>, input: In<M>) -> (Out<M>, u32, u32) {
    let work = u32::from(kani::any::<u8>()) % (WORK + 1);
    let mut cx = Cx {
        now: Time(kani::any()),
        account: mem.root(),
        path: Path::new(),
        to: Path::new(),
        work,
        turn: 1,
    };
    let out = machine.step(mem, &mut cx, input);
    (out, work, cx.work)
}

/// The pull rule is the whole of backpressure. A fact is always pulled.
/// Data is pulled only for a taker that takes. A key is pulled by name
/// only when the taker named it and the giver offers nothing unnamed.
#[kani::proof]
fn pull_is_backpressure() {
    let takes = match kani::any::<u8>() % 3 {
        0 => Takes::Nothing,
        1 => Takes::Next,
        _ => Takes::Key(kani::any::<u8>()),
    };
    let gives = any_gives();
    let pick = pull(takes, gives);
    if gives == Gives::Fact {
        assert!(pick == Some(None));
    }
    if takes == Takes::Nothing && gives != Gives::Fact {
        assert!(pick.is_none());
    }
    if gives == Gives::Item && takes != Takes::Nothing {
        assert!(pick == Some(None));
    }
    if let Some(Some(key)) = pick {
        assert!(takes == Takes::Key(key) && gives == Gives::Nothing);
    }
    if let Takes::Key(key) = takes
        && gives == Gives::Nothing
    {
        assert!(pick == Some(Some(key)));
    }
    if takes == Takes::Next && gives == Gives::Nothing {
        assert!(pick.is_none());
    }
}

/// A machine with work left over is due at once. One that asked for a
/// time is due from that time on and not before. One that asked for
/// nothing is never due.
#[kani::proof]
fn due_from_its_time_on() {
    let next = any_next();
    let now = Time(kani::any());
    let later = Time(now.0.saturating_add(kani::any()));
    if next.more {
        assert!(next.due(now));
    }
    if next.due(now) {
        assert!(next.due(later));
    }
    match next.at {
        Some(at) if !next.more => assert!(next.due(now) == (at <= now)),
        None if !next.more => assert!(!next.due(now)),
        _ => {}
    }
}

/// Two steps of `Over`, the first with the time and the second with any
/// input, over two parts that say and give anything.
fn over_carries<const LENT: bool>() {
    let mut mem = Mem::heap(0);
    let mut over = Over::new(Part::<LENT>::new(), Part::<LENT>::new());
    step_any(&mut over, &mut mem, Input::Time);
    let (out, work, left) = step_any(&mut over, &mut mem, any_input());
    let (upper, lower) = (&over.upper, &over.lower);

    // The side between the parts has one history in each direction.
    assert!(upper.gave_down.same(&lower.took_above));
    assert!(lower.gave_up.same(&upper.took_below));
    if LENT {
        assert!(upper.heard_below.same(&lower.used_above));
        assert!(lower.heard_above.same(&upper.used_below));
    }

    // The time is the earliest a part wants.
    let (a, b) = (lower.said.at, upper.said.at);
    match out.next.at {
        Some(at) => {
            assert!(Some(at) == a || Some(at) == b);
            assert!(a.is_none_or(|a| at <= a) && b.is_none_or(|b| at <= b));
        }
        None => assert!(a.is_none() && b.is_none()),
    }

    // The outer sides are the parts' outer sides.
    assert!(out.next.below == lower.said.below);
    assert!(out.next.above == upper.said.above);
    assert!(out.next.done == (lower.said.done && upper.said.done));

    // It says so when something is left to carry, and when a part does.
    let down = pull(lower.said.above.takes, upper.said.below.gives);
    let up = pull(upper.said.below.takes, lower.said.above.gives);
    if down.is_some() || up.is_some() || lower.said.more || upper.said.more {
        assert!(out.next.more);
    }

    // It does no more work than it was given.
    assert!(left <= work);
    let carried = upper.gave_down.count + lower.gave_up.count;
    assert!(carried <= 2 * WORK as usize);
}

#[kani::proof]
#[kani::unwind(10)]
fn over_carries_what_it_pulls() {
    over_carries::<false>();
}

#[kani::proof]
#[kani::unwind(10)]
fn over_carries_what_it_pulls_on_a_lent_side() {
    over_carries::<true>();
}

/// Three steps of `Then` with any inputs. The first machine is never
/// stepped once it has said it is finished, the second is not stepped
/// before that and starts with the time, and the step that hands over
/// reports what the first machine used and gave.
#[kani::proof]
#[kani::unwind(10)]
fn then_hands_over_once() {
    let mut mem = Mem::heap(0);
    let mut then = Then::new(Part::<true>::new(), Part::<true>::new());
    for _ in 0..3 {
        let before = then.handed();
        let gave_before = then.first.gave_up.count + then.first.gave_down.count;
        let (out, _, _) = step_any(&mut then, &mut mem, any_input());
        assert!(!then.first.stepped_when_done);
        if then.handed() {
            assert!(then.first.said.done);
            assert!(then.second.steps > 0 && then.second.first_was_time);
            assert!(out.next == then.second.said);
        } else {
            assert!(then.second.steps == 0);
            assert!(out.next == then.first.said);
        }
        if !before {
            assert!(out.used == then.first.last_used);
            let gave_now = then.first.gave_up.count + then.first.gave_down.count;
            assert!(matches!(out.gave, Gave::Nothing) == (gave_now == gave_before));
            match out.gave {
                Gave::Up(up) => assert!(then.first.gave_up.last() == Some(read(&up))),
                Gave::Down(byte) => {
                    assert!(then.first.gave_down.last() == Some(u32::from(byte.0)));
                }
                Gave::Nothing => {}
            }
        }
    }
}

fn by_remainder(fact: &u8) -> Option<Arm> {
    match fact % 3 {
        1 => Some(Arm::A),
        2 => Some(Arm::B),
        _ => None,
    }
}

/// Two steps of an `Either` that has not chosen, with any inputs. Until
/// a fact chooses it takes nothing, gives nothing and asks for no time.
/// The machine it chooses is started with the time and then hears the
/// fact that chose it, and nothing else.
#[kani::proof]
#[kani::unwind(10)]
fn either_takes_nothing_until_a_fact_chooses() {
    let mut mem = Mem::heap(0);
    let choose: fn(&u8) -> Option<Arm> = by_remainder;
    let mut either = Either::open(Part::<true>::new(), Part::<true>::new(), choose);
    for _ in 0..2 {
        let open = matches!(either, Either::Open(_));
        let input = any_input::<true>();
        let chooses = match &input {
            Input::Below(Rise::Fact(fact)) => by_remainder(fact).map(|arm| (arm, *fact)),
            _ => None,
        };
        let (out, _, _) = step_any(&mut either, &mut mem, input);
        if !open {
            continue;
        }
        match (&either, chooses) {
            (Either::Open(_), None) => {
                assert!(out.next == Next::IDLE && out.used == 0);
                assert!(matches!(out.gave, Gave::Nothing));
            }
            (Either::A(part), Some((Arm::A, fact))) | (Either::B(part), Some((Arm::B, fact))) => {
                assert!(part.steps == 2 && part.first_was_time);
                assert!(part.took_below.count == 1);
                assert!(part.took_below.last() == Some(256 + u32::from(fact)));
                assert!(out.next == part.said);
            }
            _ => panic!("the choice function was not followed"),
        }
    }
}

//! Admission causes and live children's memory waits through the real router.
//!
//! Two children share a budget. Each asks once, either during its visit or
//! while an incoming event is admitted. A separate holder releases its charge
//! before or after either request; children may finish or fail in either order
//! after that release. Keeping both inboxes alive until release ensures the
//! pressure phase has no other source of room.
//! The path is the key, so no private router or waiter state is omitted when
//! merging. The search is finite and replays only public layer operations.
//!
//! A refused opening must report the reason its close carries. Once admitted,
//! memory alone closes nothing, including a request beyond the entire limit.
//! Child refusals must stay on their own views. A release that makes room must
//! wake the runner, and the retry must consume the original request once.
//! There is no separate memory-wait counter in the current router: registering
//! the event's release wake is the observable obligation that counter served.

use std::convert::Infallible;
use std::sync::{
    Arc,
    atomic::{AtomicUsize, Ordering},
};
use std::task::{Wake, Waker};

use fictionet::stdlib::layer::{
    Admit, Budget, Charge, ChildId, ChildReport, Children, ChildrenControl, Chunk, Closing,
    Credited, Driver, Env, Layer, MuxEvent, MuxOp, Port, ScopeSource, Slots, Top,
};
use fictionet::time::Instant;
use fictionet::{Seed, Stream};

use crate::{Model, StateKey};

const LIMIT: usize = 4096;
const NEED: usize = 64;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Case {
    Opening,
    Visit,
    Event,
    Impossible,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Choice {
    Open { reason: u8 },
    Ask(usize),
    Release,
    Finish { child: usize, fail: bool },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Property {
    CauseMatches,
    MemoryClosesNothing,
    OwnView,
    ReleaseWakes,
    TakenOnce,
}

pub struct Memory {
    pub case: Case,
    pub control: ChildrenControl,
}

struct Wire;
enum Input {
    Idle,
    Ask(usize),
    Payload(Chunk),
    Finish,
    Fail,
}
impl Port for Wire {
    type Event = Input;
    type Command = Infallible;
}
impl Credited for Input {
    fn credit(&self) -> u64 {
        0
    }
    fn receive_bytes(_: u64) -> Option<usize> {
        Some(8)
    }
    fn reserve(&mut self, budget: &Budget) -> bool {
        match self {
            Self::Payload(bytes) => bytes.repay(budget),
            _ => true,
        }
    }
}

#[derive(Default)]
struct Kid {
    need: Option<usize>,
    held: Option<Charge>,
    taken: usize,
    terminal: bool,
}
impl Layer for Kid {
    type Lower = Wire;
    type Upper = Top;
    type Report = ();
    type Timer = ();
    type Work = ();
    type Done = ();
    type Error = ();
    fn on_event(&mut self, _: &mut Env<'_, ()>, input: Input) -> Result<Admit<Input>, ()> {
        match input {
            Input::Idle => (),
            Input::Ask(need) => self.need = Some(need),
            Input::Payload(_) => self.taken += 1,
            Input::Finish => self.terminal = true,
            Input::Fail => return Err(()),
        }
        Ok(Admit::Taken)
    }
    fn advance(&mut self, env: &mut Env<'_, ()>) -> Result<bool, ()> {
        if let Some(need) = self.need {
            if self.held.is_none() {
                self.held = env.budget().charge(need);
                if self.held.is_some() {
                    self.taken += 1;
                }
            }
        }
        Ok(false)
    }
    fn on_command(
        &mut self,
        _: &mut Env<'_, ()>,
        never: Infallible,
    ) -> Result<Admit<Infallible>, ()> {
        match never {}
    }
    fn take_command(&mut self, _: &mut Env<'_, ()>) -> Option<Infallible> {
        None
    }
    fn take_event(
        &mut self,
        _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<Infallible> {
        None
    }
    fn is_terminal(&self) -> bool {
        self.terminal
    }
}

#[derive(Default)]
struct Woken(AtomicUsize);
impl Wake for Woken {
    fn wake(self: Arc<Self>) {
        self.wake_by_ref();
    }
    fn wake_by_ref(self: &Arc<Self>) {
        self.0.fetch_add(1, Ordering::SeqCst);
    }
}

pub struct State {
    path: Vec<Choice>,
    world: fictionet::stdlib::layer::LayerWorld,
    driver: Driver<Children<Kid, Top, bool>>,
    slots: Slots<()>,
    ids: Vec<ChildId>,
    budget: Budget,
    since: fictionet_buf::Refusals,
    held: Option<Charge>,
    woken: Arc<Woken>,
    asked: [bool; 2],
    finished: [bool; 2],
    waiting: [Option<MuxEvent<Wire, Top, bool>>; 2],
    expected: [Option<Closing>; 2],
    closed: Vec<(ChildId, Closing)>,
    refused: Vec<(ChildId, Closing)>,
    broken: Option<Property>,
}

impl StateKey for State {
    type Key = (Vec<Choice>, fictionet::stdlib::layer::LayerWorld);
    type Clock = ();
    fn key(&self) -> Self::Key {
        (self.path.clone(), fictionet_buf::Fork::fork(&self.world))
    }
    fn clock(&self) {}
}

impl State {
    fn run(&mut self) {
        self.world
            .enter(self.driver.now(), |room| self.driver.run(room))
            .expect("the fixture keeps its carrier credit");
        while let Some(command) = self
            .world
            .enter(self.driver.now(), |room| self.driver.take_command(room))
        {
            if let MuxOp::Close(id, why) = command.into_op() {
                self.closed.push((id, why));
            }
        }
        for report in self.driver.observations().drain() {
            if let ChildReport::Refused(id, why) = report {
                self.refused.push((id, why));
            }
        }
    }
    fn input(&mut self, child: usize, input: Input) {
        match self
            .world
            .enter(self.driver.now(), |room| {
                self.driver
                    .deliver(room, MuxEvent::Child(self.ids[child], input))
            })
            .unwrap()
        {
            Admit::Taken => (),
            Admit::Blocked(input) => self.waiting[child] = Some(input),
            _ => panic!("this router admits a whole event or leaves it with its mux"),
        }
        self.run();
    }
}

impl Model for Memory {
    type State = State;
    type Choice = Choice;
    type Violation = Property;
    fn start(&self) -> State {
        let budget = Budget::new(LIMIT);
        let child_budget = budget.clone();
        let mut children = Children::new(
            if self.case == Case::Opening { 8 } else { 2 },
            0,
            |_, allowed: bool, _| allowed.then(Kid::default),
        )
        .budgets(move |_, _, _| child_budget.clone())
        .close_finished();
        children.exploration_control(self.control);
        let woken = Arc::new(Woken::default());
        let mut driver = Driver::new(
            children,
            Stream::new(Seed::from_u64(41)),
            Budget::new(100_000),
            Instant::ZERO,
        );
        driver.set_waker(&Waker::from(woken.clone()));
        let mut state = State {
            path: Vec::new(),
            world: fictionet::stdlib::layer::LayerWorld::new(100_000),
            driver,
            slots: Slots::new(&ScopeSource::default(), 9),
            ids: Vec::new(),
            since: budget.refusals(),
            budget,
            held: None,
            woken,
            asked: [false; 2],
            finished: [false; 2],
            waiting: [None, None],
            expected: [None, None],
            closed: Vec::new(),
            refused: Vec::new(),
            broken: None,
        };
        state.run();
        for _ in 0..2 {
            let child = state.slots.insert(()).unwrap();
            state.ids.push(child.id());
            assert!(matches!(
                state.world.enter(state.driver.now(), |room| state
                    .driver
                    .deliver(room, MuxEvent::Opened(child, true, 0))),
                Ok(Admit::Taken)
            ));
            state.run();
        }
        for child in 0..2 {
            state.input(child, Input::Idle);
        }
        state.since = state.budget.refusals();
        if self.case != Case::Opening {
            state.held = state
                .budget
                .charge(state.budget.limit() - state.budget.used());
            assert!(state.held.is_some());
        }
        state
    }
    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        if self.case == Case::Opening {
            if state.path.is_empty() {
                out.extend((0..4).map(|reason| Choice::Open { reason }));
            }
            return;
        }
        if state.held.is_some() {
            out.push(Choice::Release);
        }
        for child in 0..2 {
            if !state.asked[child] {
                out.push(Choice::Ask(child));
            } else if !state.finished[child] && state.held.is_none() {
                out.push(Choice::Finish { child, fail: false });
                out.push(Choice::Finish { child, fail: true });
            }
        }
    }
    fn apply(&self, state: &mut State, choice: Choice) {
        state.path.push(choice);
        match choice {
            Choice::Open { reason } => {
                // A full router, a factory refusal, a missing receive window,
                // and a missing router place are distinct admission decisions.
                if reason == 1 || reason == 2 {
                    for id in state.ids.clone() {
                        let _ = state
                            .world
                            .enter(state.driver.now(), |room| {
                                state.driver.deliver(room, MuxEvent::Closed(id))
                            })
                            .unwrap();
                    }
                    state.run();
                } else {
                    let count = if reason == 0 { 8 } else { 4 };
                    while state.ids.len() < count {
                        let child = state.slots.insert(()).unwrap();
                        state.ids.push(child.id());
                        assert!(matches!(
                            state.world.enter(state.driver.now(), |room| state
                                .driver
                                .deliver(room, MuxEvent::Opened(child, true, 0))),
                            Ok(Admit::Taken)
                        ));
                        state.run();
                    }
                }
                let pressure = match reason {
                    2 => state
                        .budget
                        .charge(state.budget.limit() - state.budget.used()),
                    3 => {
                        // Fill the retained places first so the next opening
                        // needs storage growth on the router's own budget.
                        let budget = state.driver.budget();
                        budget.charge(budget.limit() - budget.used())
                    }
                    _ => None,
                };
                let child = state.slots.insert(()).unwrap();
                let id = child.id();
                let _ = state
                    .world
                    .enter(state.driver.now(), |room| {
                        state
                            .driver
                            .deliver(room, MuxEvent::Opened(child, reason != 1, 0))
                    })
                    .unwrap();
                state.run();
                let expected = if reason < 2 {
                    Closing::Prohibited
                } else {
                    Closing::ResourceShortage
                };
                if !state.closed.contains(&(id, expected))
                    || !state.refused.contains(&(id, expected))
                {
                    state.broken = Some(Property::CauseMatches);
                }
                drop(pressure);
            }
            Choice::Ask(child) => {
                state.asked[child] = true;
                let need = if self.case == Case::Impossible && child == 0 {
                    LIMIT + 1
                } else {
                    NEED
                };
                let input = if self.case == Case::Event {
                    Input::Payload(Chunk::unpaid(vec![9; need]))
                } else {
                    Input::Ask(need)
                };
                state.input(child, input);
            }
            Choice::Release => {
                let waiting = (0..2).any(|child| {
                    state.asked[child]
                        && !state.finished[child]
                        && !(self.case == Case::Impossible && child == 0)
                        && state
                            .driver
                            .layer()
                            .child(state.ids[child])
                            .is_some_and(|kid| kid.taken == 0)
                });
                let before = state.woken.0.load(Ordering::SeqCst);
                drop(state.held.take());
                if waiting && state.woken.0.load(Ordering::SeqCst) == before {
                    state.broken = Some(Property::ReleaseWakes);
                }
                for child in 0..2 {
                    if let Some(input) = state.waiting[child].take() {
                        assert!(matches!(
                            state.world.enter(state.driver.now(), |room| state
                                .driver
                                .deliver(room, input)),
                            Ok(Admit::Taken)
                        ));
                    }
                }
                state.run();
            }
            Choice::Finish { child, fail } => {
                state.finished[child] = true;
                state.expected[child] = Some(if fail { Closing::Failed } else { Closing::Done });
                state.waiting[child] = None;
                state.input(child, if fail { Input::Fail } else { Input::Finish });
            }
        }
    }
    fn check(&self, state: &State) -> Result<(), Property> {
        if let Some(broken) = state.broken {
            return Err(broken);
        }
        if self.case == Case::Opening {
            return Ok(());
        }
        if state.budget.refused_since(state.since) {
            return Err(Property::OwnView);
        }
        for (child, id) in state.ids.iter().enumerate() {
            let closes: Vec<_> = state
                .closed
                .iter()
                .filter(|(found, _)| found == id)
                .collect();
            if closes.len() > 1
                || (!state.finished[child] && state.driver.layer().child(*id).is_none())
            {
                return Err(Property::MemoryClosesNothing);
            }
            if let Some(expected) = state.expected[child] {
                if closes.len() != 1 || closes[0].1 != expected {
                    return Err(Property::CauseMatches);
                }
            } else if let Some(kid) = state.driver.layer().child(*id) {
                let expected = usize::from(
                    state.asked[child]
                        && state.held.is_none()
                        && !(self.case == Case::Impossible && child == 0),
                );
                if kid.taken != expected {
                    return Err(Property::TakenOnce);
                }
            }
        }
        Ok(())
    }
    fn settled(&self, state: &State) -> bool {
        self.case == Case::Opening
            || (state.held.is_none() && state.finished.iter().all(|done| *done))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Bounds, Verdict, explore};

    #[test]
    fn admission_and_live_memory_waits_hold() {
        for case in [Case::Opening, Case::Visit, Case::Event, Case::Impossible] {
            let model = Memory {
                case,
                control: ChildrenControl::Correct,
            };
            let report = explore(
                &model,
                Bounds {
                    states: 100_000,
                    depth: 32,
                },
            );
            assert!(
                matches!(report.verdict, Verdict::Holds),
                "{case:?}: {report}"
            );
        }
    }

    #[test]
    fn each_missing_memory_rule_breaks_its_property() {
        for (case, control, expected) in [
            (
                Case::Opening,
                ChildrenControl::ChangesRefusalCause,
                Property::CauseMatches,
            ),
            (
                Case::Visit,
                ChildrenControl::ClosesOnMemory,
                Property::MemoryClosesNothing,
            ),
            (
                Case::Visit,
                ChildrenControl::SharesRefusalView,
                Property::OwnView,
            ),
            (
                Case::Visit,
                ChildrenControl::ForgetsVisitWait,
                Property::ReleaseWakes,
            ),
            (
                Case::Event,
                ChildrenControl::ForgetsEventWait,
                Property::ReleaseWakes,
            ),
        ] {
            let model = Memory { case, control };
            let report = explore(
                &model,
                Bounds {
                    states: 100_000,
                    depth: 32,
                },
            );
            let Verdict::Violated { path, violation } = &report.verdict else {
                panic!("{control:?}: {report}");
            };
            assert_eq!(*violation, expected, "{control:?}: {report}");
            assert_eq!(model.check(&crate::replay(&model, path)), Err(expected));
        }
    }
}

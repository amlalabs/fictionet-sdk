//! The search: depth first from the start, each new state checked, equal
//! states merged by a fingerprint of their keys, and the graph read for
//! deadlocks and cycles at the end.

use std::collections::{HashMap, HashSet, VecDeque};
use std::fmt;
use std::hash::{DefaultHasher, Hash, Hasher};

use crate::{Model, StateKey};

/// How far an exploration may go before it stops with no verdict.
#[derive(Clone, Copy, Debug)]
pub struct Bounds {
    /// The most distinct states it keeps.
    pub states: usize,
    /// The most choices from the start to any state it keeps.
    pub depth: usize,
}

/// Which bound an exploration reached.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ceiling {
    /// [`Bounds::states`].
    States,
    /// [`Bounds::depth`].
    Depth,
}

/// What an exploration found.
#[derive(Debug)]
pub enum Verdict<C, V> {
    /// Every state reached passed the check, no state is a deadlock, and
    /// no cycle keeps the clock still or stays among unsettled states.
    /// Every execution satisfies the eventuality predicate under time
    /// fairness.
    Holds,
    /// `path` leads from the start to a state that fails the check.
    Violated {
        /// The choices from the start.
        path: Vec<C>,
        /// What the check said.
        violation: V,
    },
    /// `path` leads to a state that is not settled and has no choice.
    Deadlock {
        /// The choices from the start.
        path: Vec<C>,
    },
    /// `path` leads to a state, and `cycle` comes back to it, with the
    /// clock never moving.
    ClockStill {
        /// The choices from the start.
        path: Vec<C>,
        /// The choices round the cycle.
        cycle: Vec<C>,
    },
    /// `path` leads to a state, and `cycle` comes back to it, through
    /// states none of which is settled.
    Livelock {
        /// The choices from the start.
        path: Vec<C>,
        /// The choices round the cycle.
        cycle: Vec<C>,
    },
    /// The predicate was false throughout `path`. An empty `cycle` means
    /// the path ends with no choice. Otherwise repeating `cycle` returns
    /// to the same key, advances time, and keeps the predicate false.
    Eventually {
        /// The choices from the start, avoiding the predicate.
        path: Vec<C>,
        /// The choices round the cycle, or empty for a terminal state.
        cycle: Vec<C>,
    },
    /// `path` reaches a terminal state where the recurring predicate is
    /// false, or a fair cycle on which it stays false.
    Recurrence {
        /// The choices from the start.
        path: Vec<C>,
        /// The choices round the cycle, or empty for a terminal state.
        cycle: Vec<C>,
    },
    /// Running `path` again from the start reached a state with another key
    /// than the first time: the model is not repeatable, so nothing it
    /// found can be trusted.
    Nondeterministic {
        /// The choices from the start.
        path: Vec<C>,
    },
    /// `path` and `other` reach two states with one key, but the two do
    /// not step alike: they offer different choices (`after` is empty),
    /// or taking `after` from each reaches states with different keys or
    /// verdicts. The key merges states with different futures, so what
    /// the exploration found cannot be trusted. Only [`audit`] looks.
    KeyMerges {
        /// The choices that reach the merged state.
        path: Vec<C>,
        /// The choices that first reached the state it merged with.
        other: Vec<C>,
        /// The choice after which the two differ, if any.
        after: Vec<C>,
    },
    /// From [`explore_to_depth`]: every state within `depth` choices of the
    /// start passed the check, each reached by its shortest path, and the
    /// liveness checks found nothing in the graph of those states. States
    /// further out were not explored.
    HoldsToDepth {
        /// The most choices from the start to a state explored.
        depth: usize,
    },
    /// From [`explore_set`]: every state reached passed the check, no
    /// state is a deadlock, and no cycle it found on its path kept the
    /// clock still or stayed among unsettled states. It keeps no graph, so
    /// it did not check eventuality or recurrence, and its cycle check is
    /// complete only where the clock follows from the key.
    HoldsBySet,
    /// The exploration reached a bound with nothing found. No verdict.
    Unfinished {
        /// The bound it reached.
        ceiling: Ceiling,
    },
}

/// An exploration's verdict, and how much it saw.
#[derive(Debug)]
pub struct Report<C, V> {
    /// Distinct states kept.
    pub states: usize,
    /// Choices applied, including those that led to a state already kept.
    pub transitions: usize,
    /// The most choices on a shortest path from the start to a state
    /// kept, which is how TLC counts the depth of its search.
    pub depth: usize,
    /// What it found.
    pub verdict: Verdict<C, V>,
}

impl<C: fmt::Debug, V: fmt::Debug> fmt::Display for Report<C, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let counts = format!(
            "{} states, {} transitions, depth {}",
            self.states, self.transitions, self.depth
        );
        let steps = |f: &mut fmt::Formatter<'_>, title: &str, steps: &[C]| {
            writeln!(f, "  {title} ({} choices):", steps.len())?;
            steps
                .iter()
                .enumerate()
                .try_for_each(|(i, step)| writeln!(f, "    {:>4}. {step:?}", i + 1))
        };
        match &self.verdict {
            Verdict::Holds => writeln!(f, "holds: {counts}"),
            Verdict::Violated { path, violation } => {
                writeln!(f, "violated, {violation:?}: {counts}")?;
                steps(f, "path", path)
            }
            Verdict::Deadlock { path } => {
                writeln!(f, "deadlock: {counts}")?;
                steps(f, "path", path)
            }
            Verdict::ClockStill { path, cycle } => {
                writeln!(f, "a cycle with the clock still: {counts}")?;
                steps(f, "path", path)?;
                steps(f, "cycle", cycle)
            }
            Verdict::Livelock { path, cycle } => {
                writeln!(f, "livelock: {counts}")?;
                steps(f, "path", path)?;
                steps(f, "cycle", cycle)
            }
            Verdict::Eventually { path, cycle } => {
                writeln!(f, "eventuality not reached: {counts}")?;
                steps(f, "path", path)?;
                if cycle.is_empty() {
                    writeln!(f, "  no further choice")
                } else {
                    steps(f, "cycle", cycle)
                }
            }
            Verdict::Recurrence { path, cycle } => {
                writeln!(f, "recurring predicate not reached again: {counts}")?;
                steps(f, "path", path)?;
                if cycle.is_empty() {
                    writeln!(f, "  no further choice")
                } else {
                    steps(f, "cycle", cycle)
                }
            }
            Verdict::Nondeterministic { path } => {
                writeln!(f, "not repeatable: {counts}")?;
                steps(f, "path", path)
            }
            Verdict::KeyMerges { path, other, after } => {
                writeln!(f, "one key for states that step apart: {counts}")?;
                steps(f, "path", path)?;
                steps(f, "other", other)?;
                steps(f, "after", after)
            }
            Verdict::HoldsToDepth { depth } => {
                writeln!(f, "holds within {depth} choices of the start: {counts}")
            }
            Verdict::HoldsBySet => {
                writeln!(
                    f,
                    "holds, every state checked, no deadlock, no cycle on the path: {counts}"
                )
            }
            Verdict::Unfinished { ceiling } => {
                writeln!(f, "no verdict, reached the {ceiling:?} bound: {counts}")
            }
        }
    }
}

/// Runs `path` from a fresh start and returns the state it reaches.
pub fn replay<M: Model>(model: &M, path: &[M::Choice]) -> M::State {
    let mut state = model.start();
    for choice in path {
        model.apply(&mut state, choice.clone());
    }
    state
}

/// Explores `model` within `bounds`.
pub fn explore<M: Model>(model: &M, bounds: Bounds) -> Report<M::Choice, M::Violation> {
    search(model, bounds, Walk::Depth, |_| None)
}

/// Explores every state of `model` within `depth` choices of the start,
/// keeping at most `states`. The walk is breadth first, so each state is
/// kept when first met by a shortest path, and none within `depth` is
/// missed. Reaching `depth` is then a verdict, [`Verdict::HoldsToDepth`],
/// and not a ceiling. This bounds a model whose state has no end, such as
/// a byte count that only grows, by the number of steps rather than by a
/// counter in its key.
pub fn explore_to_depth<M: Model>(
    model: &M,
    states: usize,
    depth: usize,
) -> Report<M::Choice, M::Violation> {
    search(model, Bounds { states, depth }, Walk::Breadth, |_| None)
}

/// Explores every state of `model` within `bounds` keeping only the
/// fingerprint of each state's key and the path it is walking: no node, no
/// edge. Each state is checked as [`explore`] checks it, and a state with
/// no choice that is not settled is a deadlock.
///
/// It also looks for cycles on the path it walks: a choice that leads back
/// to a state still on the path closes a cycle. One that keeps the clock
/// still is [`Verdict::ClockStill`], and one that moves the clock through
/// states none of which is settled is [`Verdict::Livelock`]. A walk finds a
/// cycle in this way whenever the graph has one, but the cycle it finds
/// may not be the one that keeps the clock still while another does. So
/// its cycle check is complete only for a model whose clock follows from
/// its key, where every cycle keeps the clock still (budget-wake's clock,
/// its count of releases, does). It does not check eventuality or
/// recurrence: a walk that finds nothing is [`Verdict::HoldsBySet`].
///
/// It keeps a fingerprint, 16 bytes, in a hash set for each state, where
/// [`explore`] keeps a node and its edges. It walks depth first and never
/// shortens a path, so the report's depth is the longest path walked, not
/// a shortest one, and reaching [`Bounds::depth`] here does not mean the
/// model is that deep: a state first met at the end of a long path may lie
/// near the start.
pub fn explore_set<M: Model>(model: &M, bounds: Bounds) -> Report<M::Choice, M::Violation> {
    /// A state on the path, with its choices and the next one to take.
    struct Frame<S, C, T> {
        /// Taken out for the last choice, which needs no copy.
        state: Option<S>,
        print: Fingerprint,
        clock: T,
        settled: bool,
        choices: Vec<C>,
        next: usize,
    }
    // Room for the whole bound at once, so the set never grows by copying
    // itself, which would hold the old table and the new together.
    let mut seen: HashSet<Fingerprint> = HashSet::with_capacity(bounds.states + 1);
    // Where on the path each state on it stands.
    let mut on_path: HashMap<Fingerprint, usize> = HashMap::new();
    let mut transitions = 0;
    let mut deepest = 0;
    let mut path: Vec<M::Choice> = Vec::new();
    let verdict = 'walk: {
        let start = model.start();
        let print = fingerprint(&start.key());
        seen.insert(print);
        if let Err(violation) = model.check(&start) {
            break 'walk Verdict::Violated { path, violation };
        }
        let mut choices = Vec::new();
        model.choices(&start, &mut choices);
        let settled = model.settled(&start);
        if choices.is_empty() && !settled {
            break 'walk Verdict::Deadlock { path };
        }
        on_path.insert(print, 0);
        let mut stack = vec![Frame {
            clock: start.clock(),
            state: Some(start),
            print,
            settled,
            choices,
            next: 0,
        }];
        while let Some(top) = stack.last_mut() {
            let Some(choice) = top.choices.get(top.next).cloned() else {
                on_path.remove(&top.print);
                stack.pop();
                path.pop();
                continue;
            };
            top.next += 1;
            let mut state = if top.next == top.choices.len() {
                top.state
                    .take()
                    .expect("a state is kept until its last choice")
            } else {
                let kept = top
                    .state
                    .as_ref()
                    .expect("a state is kept until its last choice");
                model.copy(kept).unwrap_or_else(|| replay(model, &path))
            };
            model.apply(&mut state, choice.clone());
            transitions += 1;
            path.push(choice);
            let print = fingerprint(&state.key());
            if !seen.insert(print) {
                if let Some(&at) = on_path.get(&print) {
                    let cycle = path[at..].to_vec();
                    let back = &stack[at..];
                    if state.clock() == back[0].clock {
                        path.truncate(at);
                        break 'walk Verdict::ClockStill { path, cycle };
                    }
                    if back.iter().all(|frame| !frame.settled) {
                        path.truncate(at);
                        break 'walk Verdict::Livelock { path, cycle };
                    }
                }
                path.pop();
                continue;
            }
            if seen.len() > bounds.states {
                break 'walk Verdict::Unfinished {
                    ceiling: Ceiling::States,
                };
            }
            if path.len() > bounds.depth {
                break 'walk Verdict::Unfinished {
                    ceiling: Ceiling::Depth,
                };
            }
            deepest = deepest.max(path.len());
            if let Err(violation) = model.check(&state) {
                break 'walk Verdict::Violated { path, violation };
            }
            let mut choices = Vec::new();
            model.choices(&state, &mut choices);
            let settled = model.settled(&state);
            if choices.is_empty() {
                if !settled {
                    break 'walk Verdict::Deadlock { path };
                }
                path.pop();
                continue;
            }
            on_path.insert(print, stack.len());
            stack.push(Frame {
                clock: state.clock(),
                state: Some(state),
                print,
                settled,
                choices,
                next: 0,
            });
        }
        Verdict::HoldsBySet
    };
    Report {
        states: seen.len(),
        transitions,
        depth: deepest,
        verdict,
    }
}

/// Explores `model` within `bounds` as [`explore`] does, and checks its
/// key as well: wherever a state merged with one already kept, the two
/// must offer the same choices, and each choice must take both to states
/// with one key and the same verdicts. A key that merges states with
/// different futures is [`Verdict::KeyMerges`]. Each merge is replayed
/// from the start once, and the state it reaches is copied for each of its
/// choices ([`Model::copy`], which [`copies_step_alike`] checks); a model
/// that makes no copy is replayed once for every choice. Either way this
/// costs more than [`explore`].
pub fn audit<M: Model>(model: &M, bounds: Bounds) -> Report<M::Choice, M::Violation>
where
    M::Choice: PartialEq,
{
    search(model, bounds, Walk::Audited, |search| search.audit())
}

/// As [`explore_to_depth`], breadth first within `depth` choices of the
/// start and at most `states` states, with the key audited as [`audit`]
/// audits it: every merge within the depth must step alike with the state
/// it merged with. A step from a state at the depth reaches no kept state
/// and is not compared. For a model explored to a depth because its state
/// has no end, so that its audit covers the same states as its baseline.
pub fn audit_to_depth<M: Model>(
    model: &M,
    states: usize,
    depth: usize,
) -> Report<M::Choice, M::Violation>
where
    M::Choice: PartialEq,
{
    search(
        model,
        Bounds { states, depth },
        Walk::AuditedBreadth,
        |search| search.audit(),
    )
}

/// A state whose copy steps apart from it, from [`copies_step_alike`].
#[derive(Debug)]
pub struct CopyApart<C> {
    /// The choices from the start to the state.
    pub path: Vec<C>,
    /// The choice after which the copy and the state differ, or none when
    /// they differ before any.
    pub after: Option<C>,
}

/// Checks that `model`'s copies ([`Model::copy`]) step as the states they
/// were copied from, on its first `states` distinct states: for each one,
/// reached again from the start, the copy has the same key, the same
/// check, the same choices, and after each choice the same key and check
/// as the state replayed and stepped. The explorer and [`audit`] go on
/// from copies where a model makes them, so a copy that drifts would
/// change what they find. Returns how many states had a copy to compare,
/// or the path to the first state whose copy steps apart, with the
/// choice after which it does, if any.
pub fn copies_step_alike<M: Model>(model: &M, states: usize) -> Result<usize, CopyApart<M::Choice>>
where
    M::Choice: PartialEq,
    M::Violation: PartialEq,
{
    let mut seen = HashSet::new();
    let mut todo = vec![Vec::new()];
    let mut compared = 0;
    while let Some(path) = todo.pop() {
        if seen.len() == states {
            break;
        }
        let state = replay(model, &path);
        if !seen.insert(fingerprint(&state.key())) {
            continue;
        }
        let mut choices = Vec::new();
        model.choices(&state, &mut choices);
        if let Some(copy) = model.copy(&state) {
            compared += 1;
            let mut offered = Vec::new();
            model.choices(&copy, &mut offered);
            if copy.key() != state.key()
                || model.check(&copy) != model.check(&state)
                || offered != choices
            {
                return Err(CopyApart { path, after: None });
            }
            for choice in &choices {
                let mut stepped = replay(model, &path);
                model.apply(&mut stepped, choice.clone());
                let mut copied = model.copy(&state).expect("it copied once");
                model.apply(&mut copied, choice.clone());
                if copied.key() != stepped.key() || model.check(&copied) != model.check(&stepped) {
                    return Err(CopyApart {
                        path,
                        after: Some(choice.clone()),
                    });
                }
            }
        }
        for choice in choices.into_iter().rev() {
            let mut longer = path.clone();
            longer.push(choice);
            todo.push(longer);
        }
    }
    Ok(compared)
}

/// How the graph is built.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Walk {
    /// Depth first, keeping only the transitions a liveness check reads.
    Depth,
    /// Breadth first to a depth, keeping the same transitions.
    Breadth,
    /// Depth first, keeping every transition and every merge for the audit.
    Audited,
    /// Breadth first to a depth, keeping every transition and every merge
    /// for the audit.
    AuditedBreadth,
}

/// Builds the graph, then looks with `more` before reading it for liveness.
fn search<M: Model>(
    model: &M,
    bounds: Bounds,
    walk: Walk,
    more: impl FnOnce(&Search<'_, M>) -> Option<Found<M>>,
) -> Report<M::Choice, M::Violation> {
    let mut search = Search {
        model,
        nodes: Vec::new(),
        index: HashMap::new(),
        edges: Vec::new(),
        merges: Vec::new(),
        transitions: 0,
        ceiling: None,
        every_edge: matches!(walk, Walk::Audited | Walk::AuditedBreadth),
        arrows: matches!(walk, Walk::Depth | Walk::Audited).then(Vec::new),
    };
    let walked = match walk {
        Walk::Breadth | Walk::AuditedBreadth => search.walk_breadth(bounds),
        Walk::Depth | Walk::Audited => search.walk(bounds),
    };
    let verdict = match walked {
        Ok(()) => match more(&search).unwrap_or_else(|| search.liveness()) {
            Verdict::Unfinished {
                ceiling: Ceiling::Depth,
            } if matches!(walk, Walk::Breadth | Walk::AuditedBreadth) => Verdict::HoldsToDepth {
                depth: bounds.depth,
            },
            verdict => verdict,
        },
        Err(verdict) => verdict,
    };
    Report {
        states: search.nodes.len(),
        transitions: search.transitions,
        depth: search.depth(),
        verdict,
    }
}

/// A state's key, folded to 128 bits, as TLC keeps a fingerprint of each
/// state rather than the state. Two keys share a fingerprint with
/// probability about one in 2^128 per pair, so states are merged by key in
/// all but name, and the search holds 16 bytes a state where a full key of
/// a real stack holds kilobytes.
type Fingerprint = u128;

fn fingerprint<K: Hash>(key: &K) -> Fingerprint {
    // Two SipHash runs with fixed keys, one salted, give 128 bits that are
    // the same in every run of the program.
    let mut low = DefaultHasher::new();
    key.hash(&mut low);
    let mut high = DefaultHasher::new();
    u64::MAX.hash(&mut high);
    key.hash(&mut high);
    (u128::from(high.finish()) << 64) | u128::from(low.finish())
}

/// One distinct state.
struct Node<C> {
    print: Fingerprint,
    settled: bool,
    eventually: bool,
    recurring: bool,
    fair_pending: bool,
    /// The state it was first reached from, and the choice taken there.
    parent: Option<(usize, C)>,
    depth: usize,
    /// It was expanded and had no choice.
    stuck: bool,
    /// Its choices while it is being expanded, and for good when the
    /// audit needs them.
    choices: Option<Vec<C>>,
}

/// One transition between distinct states.
struct Edge<C> {
    from: usize,
    /// The index of the choice in `from`'s choices.
    choice: usize,
    /// That choice.
    label: C,
    to: usize,
    /// The clock did not move.
    still: bool,
    fair: bool,
}

/// Where one transition led.
enum Reached {
    /// A state already kept, now the live state's.
    Known(usize),
    /// A new state, kept.
    New(usize),
    /// A new state past a bound, not kept.
    Cut,
}

struct Search<'m, M: Model> {
    model: &'m M,
    nodes: Vec<Node<M::Choice>>,
    index: HashMap<Fingerprint, usize>,
    edges: Vec<Edge<M::Choice>>,
    /// The edges that led to a state already kept, for the audit.
    merges: Vec<usize>,
    transitions: usize,
    ceiling: Option<Ceiling>,
    /// Keep every transition, not only those a liveness check reads.
    every_edge: bool,
    /// Every transition between kept states, as from and to, for the depth
    /// of a depth first search, whose nodes keep the depth they were first
    /// met at rather than their shortest. A breadth first search meets each
    /// node first by a shortest path, so it needs none.
    arrows: Option<Vec<(u32, u32)>>,
}

type Found<M> = Verdict<<M as Model>::Choice, <M as Model>::Violation>;

impl<M: Model> Search<'_, M> {
    /// Keeps the start state, or finds it wrong.
    fn begin(&mut self) -> Result<M::State, Found<M>> {
        let state = self.model.start();
        if let Err(violation) = self.model.check(&state) {
            return Err(Verdict::Violated {
                path: Vec::new(),
                violation,
            });
        }
        self.add(&state, fingerprint(&state.key()), None, 0);
        Ok(state)
    }

    /// Builds the graph, depth first. Returns early with a violation, or
    /// with a model found not to be repeatable.
    fn walk(&mut self, bounds: Bounds) -> Result<(), Found<M>> {
        let mut state = self.begin()?;
        // The node the live state is a state of, if any.
        let mut live = Some(0);
        // Each node on the current path, with the index of its next choice,
        // and a copy of its state to go back to, if the model makes one.
        let mut stack: Vec<(usize, usize, Option<M::State>)> = vec![(0, 0, None)];
        while let Some(&mut (node, next, ref mut saved)) = stack.last_mut() {
            if self.nodes[node].choices.is_none() {
                // A node is expanded right after it is added, while the
                // live state is still its state.
                debug_assert_eq!(live, Some(node));
                self.expand(node, &state);
                if self.choices(node).len() > 1 {
                    *saved = self.model.copy(&state);
                }
            }
            if next == self.choices(node).len() {
                stack.pop();
                self.retire(node);
                continue;
            }
            if let Some(top) = stack.last_mut() {
                top.1 += 1;
            }
            if live != Some(node) {
                let copy = stack
                    .last()
                    .and_then(|(_, _, saved)| saved.as_ref())
                    .and_then(|saved| self.model.copy(saved));
                state = match copy {
                    Some(copy) => copy,
                    None => self.rebuild(node)?,
                };
            }
            match self.step(node, next, &mut state, bounds)? {
                // Same key, same meaning: the live state serves as `to`'s.
                Reached::Known(to) => live = Some(to),
                Reached::New(to) => {
                    stack.push((to, 0, None));
                    live = Some(to);
                }
                Reached::Cut => live = None,
            }
        }
        Ok(())
    }

    /// Builds the graph breadth first, so that each state is first met,
    /// and kept, by a shortest path from the start. Returns early as
    /// [`walk`](Self::walk) does.
    fn walk_breadth(&mut self, bounds: Bounds) -> Result<(), Found<M>> {
        // The start state serves the start node; every other node's state
        // is reached again from the start, or copied when the model makes
        // copies, once for each of its choices.
        let mut start = Some(self.begin()?);
        let mut queue = VecDeque::from([0]);
        while let Some(node) = queue.pop_front() {
            let state = match start.take() {
                Some(state) => state,
                None => self.rebuild(node)?,
            };
            self.expand(node, &state);
            // A copy of the node's state for each choice after the first,
            // if the model makes one, or else the state reached again.
            let saved = (self.choices(node).len() > 1)
                .then(|| self.model.copy(&state))
                .flatten();
            let mut live = Some(state);
            for next in 0..self.choices(node).len() {
                let mut state = match live.take() {
                    Some(state) => state,
                    None => match saved.as_ref().and_then(|saved| self.model.copy(saved)) {
                        Some(copy) => copy,
                        None => self.rebuild(node)?,
                    },
                };
                if let Reached::New(to) = self.step(node, next, &mut state, bounds)? {
                    queue.push_back(to);
                }
            }
            self.retire(node);
        }
        Ok(())
    }

    /// Records `node`'s choices in `state`, its state.
    fn expand(&mut self, node: usize, state: &M::State) {
        let mut choices = Vec::new();
        self.model.choices(state, &mut choices);
        self.nodes[node].stuck = choices.is_empty();
        self.nodes[node].choices = Some(choices);
    }

    /// Lets go of `node`'s choices once every one has been taken, unless
    /// the audit compares them later. Paths and kept transitions carry the
    /// choices they need.
    fn retire(&mut self, node: usize) {
        if !self.every_edge {
            self.nodes[node].choices = None;
        }
    }

    /// Applies `node`'s choice `next` to `state`, which is `node`'s state,
    /// checks what it reaches, and keeps it if it is new and within the
    /// bounds.
    fn step(
        &mut self,
        node: usize,
        next: usize,
        state: &mut M::State,
        bounds: Bounds,
    ) -> Result<Reached, Found<M>> {
        let choice = self.choices(node)[next].clone();
        let fair = self.model.fair_choice(state, &choice);
        let before = state.clock();
        self.model.apply(state, choice.clone());
        self.transitions += 1;
        let still = state.clock() == before;
        let print = fingerprint(&state.key());
        if let Err(violation) = self.model.check(state) {
            let mut path = self.path(node);
            path.push(choice);
            return Err(Verdict::Violated { path, violation });
        }
        let edge = |to, label| Edge {
            from: node,
            choice: next,
            label,
            to,
            still,
            fair,
        };
        if let Some(&to) = self.index.get(&print) {
            if !self.agrees(state, to) {
                let mut path = self.path(node);
                path.push(choice);
                return Err(Verdict::Nondeterministic { path });
            }
            if self.link(edge(to, choice)) {
                self.merges.push(self.edges.len() - 1);
            }
            self.arrow(node, to);
            return Ok(Reached::Known(to));
        }
        let depth = self.nodes[node].depth + 1;
        let reached = if self.nodes.len() >= bounds.states {
            Some(Ceiling::States)
        } else if depth > bounds.depth {
            Some(Ceiling::Depth)
        } else {
            None
        };
        if let Some(ceiling) = reached {
            // The state bound, once reached, is the one reported.
            if self.ceiling != Some(Ceiling::States) {
                self.ceiling = Some(ceiling);
            }
            return Ok(Reached::Cut);
        }
        let to = self.add(state, print, Some((node, choice.clone())), depth);
        self.link(edge(to, choice));
        self.arrow(node, to);
        Ok(Reached::New(to))
    }

    /// Notes a transition between kept states for the depth.
    fn arrow(&mut self, from: usize, to: usize) {
        if let Some(arrows) = &mut self.arrows {
            let index = |node: usize| u32::try_from(node).expect("fewer than 2^32 states");
            arrows.push((index(from), index(to)));
        }
    }

    /// Whether `state` has the verdicts kept for `node`, beside its key.
    fn agrees(&self, state: &M::State, node: usize) -> bool {
        let node = &self.nodes[node];
        self.model.settled(state) == node.settled
            && self.model.eventually(state) == node.eventually
            && self.model.recurring(state) == node.recurring
            && self.model.fair_pending(state) == node.fair_pending
    }

    /// Keeps `edge`, and says so, if the audit wants every transition or a
    /// liveness check can read it: a cycle with the clock still, one among
    /// unsettled states, a path that has not yet met the eventuality, or a
    /// cycle where the recurring predicate is false. Fairness only narrows
    /// those cycles. Any other transition is in none of them.
    fn link(&mut self, edge: Edge<M::Choice>) -> bool {
        let (from, to) = (&self.nodes[edge.from], &self.nodes[edge.to]);
        let read = edge.still
            || (!from.settled && !to.settled)
            || !to.eventually
            || (!from.recurring && !to.recurring);
        if self.every_edge || read {
            self.edges.push(edge);
        }
        self.every_edge || read
    }

    fn add(
        &mut self,
        state: &M::State,
        print: Fingerprint,
        parent: Option<(usize, M::Choice)>,
        depth: usize,
    ) -> usize {
        let id = self.nodes.len();
        self.index.insert(print, id);
        self.nodes.push(Node {
            print,
            settled: self.model.settled(state),
            eventually: self.model.eventually(state),
            recurring: self.model.recurring(state),
            fair_pending: self.model.fair_pending(state),
            parent,
            depth,
            stuck: false,
            choices: None,
        });
        id
    }

    fn choices(&self, node: usize) -> &[M::Choice] {
        self.nodes[node]
            .choices
            .as_deref()
            .expect("a node on the path has been expanded")
    }

    /// The choices that first reached `node`.
    fn path(&self, node: usize) -> Vec<M::Choice> {
        let mut path = Vec::with_capacity(self.nodes[node].depth);
        let mut at = node;
        while let Some((parent, choice)) = &self.nodes[at].parent {
            path.push(choice.clone());
            at = *parent;
        }
        path.reverse();
        path
    }

    /// `node`'s state, reached again from the start.
    fn rebuild(&self, node: usize) -> Result<M::State, Found<M>> {
        let path = self.path(node);
        let state = replay(self.model, &path);
        if fingerprint(&state.key()) == self.nodes[node].print && self.agrees(&state, node) {
            Ok(state)
        } else {
            Err(Verdict::Nondeterministic { path })
        }
    }

    /// The most choices on a shortest path from the start to a node. A
    /// breadth first walk kept each node at that distance; after a depth
    /// first walk it is found breadth first over every transition.
    fn depth(&self) -> usize {
        let Some(arrows) = &self.arrows else {
            return self.nodes.iter().map(|node| node.depth).max().unwrap_or(0);
        };
        let mut out: Vec<Vec<u32>> = vec![Vec::new(); self.nodes.len()];
        for &(from, to) in arrows {
            out[from as usize].push(to);
        }
        let mut distance = vec![None; self.nodes.len()];
        let mut queue = VecDeque::new();
        if !self.nodes.is_empty() {
            distance[0] = Some(0);
            queue.push_back(0);
        }
        let mut deepest = 0;
        while let Some(node) = queue.pop_front() {
            let at = distance[node].expect("a queued node has a distance");
            deepest = at;
            for to in out[node].iter().map(|&to| to as usize) {
                if distance[to].is_none() {
                    distance[to] = Some(at + 1);
                    queue.push_back(to);
                }
            }
        }
        deepest
    }

    /// Reads the finished graph for deadlocks and cycles.
    fn liveness(&self) -> Found<M> {
        let deadlock = self
            .nodes
            .iter()
            .position(|node| !node.settled && node.stuck);
        if let Some(node) = deadlock {
            return Verdict::Deadlock {
                path: self.path(node),
            };
        }
        if let Some((entry, cycle)) = self.cycle(|edge| edge.still, false) {
            return Verdict::ClockStill {
                path: self.path(entry),
                cycle,
            };
        }
        let unsettled =
            |edge: &Edge<M::Choice>| !self.nodes[edge.from].settled && !self.nodes[edge.to].settled;
        if let Some((entry, cycle)) = self.cycle(unsettled, false) {
            return Verdict::Livelock {
                path: self.path(entry),
                cycle,
            };
        }
        if let Some(verdict) = self.eventuality() {
            return verdict;
        }
        if let Some(node) = self
            .nodes
            .iter()
            .position(|node| !node.recurring && node.stuck)
        {
            return Verdict::Recurrence {
                path: self.path(node),
                cycle: Vec::new(),
            };
        }
        if let Some((entry, cycle)) = self.cycle(
            |edge| !self.nodes[edge.from].recurring && !self.nodes[edge.to].recurring,
            true,
        ) {
            return Verdict::Recurrence {
                path: self.path(entry),
                cycle,
            };
        }
        match self.ceiling {
            Some(ceiling) => Verdict::Unfinished { ceiling },
            None => Verdict::Holds,
        }
    }

    /// Only paths that have never reached the predicate still owe it.
    /// Their parents can differ from the graph's original search parents.
    fn eventuality(&self) -> Option<Found<M>> {
        if self.nodes[0].eventually {
            return None;
        }
        let mut out = vec![Vec::new(); self.nodes.len()];
        for (id, edge) in self.edges.iter().enumerate() {
            if !self.nodes[edge.to].eventually {
                out[edge.from].push(id);
            }
        }
        let mut reached = vec![false; self.nodes.len()];
        let mut parents = vec![None; self.nodes.len()];
        let mut pending = vec![0];
        reached[0] = true;
        while let Some(node) = pending.pop() {
            for &id in &out[node] {
                let edge = &self.edges[id];
                if !reached[edge.to] {
                    reached[edge.to] = true;
                    parents[edge.to] = Some(id);
                    pending.push(edge.to);
                }
            }
        }
        let path = |mut node: usize| {
            let mut path = Vec::new();
            while let Some(id) = parents[node] {
                let edge = &self.edges[id];
                path.push(edge.label.clone());
                node = edge.from;
            }
            path.reverse();
            path
        };
        if let Some(node) = reached
            .iter()
            .enumerate()
            .position(|(node, &reached)| reached && self.nodes[node].stuck)
        {
            return Some(Verdict::Eventually {
                path: path(node),
                cycle: Vec::new(),
            });
        }
        // Still-clock cycles were already rejected, so any remaining
        // cycle advances time and repeating it meets time fairness.
        self.cycle(|edge| reached[edge.from] && reached[edge.to], true)
            .map(|(entry, cycle)| Verdict::Eventually {
                path: path(entry),
                cycle,
            })
    }

    /// Finds a cycle in a strongly connected component. A weakly fair
    /// cycle must either take a selected choice or visit a state where
    /// the obligation is not pending. Including such an edge in the witness ensures
    /// that repeating the witness satisfies the fairness assumption.
    fn cycle(
        &self,
        keep: impl Fn(&Edge<M::Choice>) -> bool,
        fair: bool,
    ) -> Option<(usize, Vec<M::Choice>)> {
        let mut out: Vec<Vec<usize>> = vec![Vec::new(); self.nodes.len()];
        let mut incoming = vec![Vec::new(); self.nodes.len()];
        for (i, edge) in self.edges.iter().enumerate() {
            if keep(edge) {
                out[edge.from].push(i);
                incoming[edge.to].push(edge.from);
            }
        }
        let mut visited = vec![false; self.nodes.len()];
        let mut finished = Vec::new();
        for root in 0..self.nodes.len() {
            if visited[root] {
                continue;
            }
            let mut stack = vec![(root, 0usize)];
            visited[root] = true;
            while let Some(&(node, next)) = stack.last() {
                let Some(&e) = out[node].get(next) else {
                    finished.push(node);
                    stack.pop();
                    continue;
                };
                if let Some(top) = stack.last_mut() {
                    top.1 += 1;
                }
                let to = self.edges[e].to;
                if !visited[to] {
                    visited[to] = true;
                    stack.push((to, 0));
                }
            }
        }
        let mut component = vec![None; self.nodes.len()];
        for root in finished.into_iter().rev() {
            if component[root].is_some() {
                continue;
            }
            component[root] = Some(root);
            let mut pending = vec![root];
            while let Some(node) = pending.pop() {
                for &from in &incoming[node] {
                    if component[from].is_none() {
                        component[from] = Some(root);
                        pending.push(from);
                    }
                }
            }
        }
        let (id, edge) = self.edges.iter().enumerate().find(|(_, edge)| {
            keep(edge)
                && component[edge.from] == component[edge.to]
                && (!fair || edge.fair || !self.nodes[edge.from].fair_pending)
        })?;
        let mut parents = vec![None; self.nodes.len()];
        visited.fill(false);
        visited[edge.to] = true;
        let mut pending = vec![edge.to];
        while !visited[edge.from] {
            let node = pending.pop().expect("the component has a return path");
            for &id in &out[node] {
                let next = &self.edges[id];
                if component[next.to] == component[edge.from] && !visited[next.to] {
                    visited[next.to] = true;
                    parents[next.to] = Some(id);
                    pending.push(next.to);
                }
            }
        }
        let mut cycle = Vec::new();
        let mut at = edge.from;
        while at != edge.to {
            let id = parents[at].expect("every return path node has a parent");
            let next = &self.edges[id];
            cycle.push(next.label.clone());
            at = next.from;
        }
        cycle.push(self.edges[id].label.clone());
        cycle.reverse();
        Some((edge.from, cycle))
    }
}

impl<M: Model> Search<'_, M>
where
    M::Choice: PartialEq,
{
    /// Replays each merge and steps it beside the state it merged with:
    /// the first pair that offers other choices, or reaches another key or
    /// verdict under one choice, is returned.
    fn audit(&self) -> Option<Found<M>> {
        let mut next = HashMap::new();
        for edge in &self.edges {
            next.insert((edge.from, edge.choice), edge.to);
        }
        // Every kept state passed the check; its other verdicts are kept.
        let agrees = |state: &M::State, node: usize| {
            self.model.check(state).is_ok() && self.agrees(state, node)
        };
        for &id in &self.merges {
            let edge = &self.edges[id];
            let mut path = self.path(edge.from);
            path.push(edge.label.clone());
            let other = self.path(edge.to);
            let merged = replay(self.model, &path);
            let mut offered = Vec::new();
            self.model.choices(&merged, &mut offered);
            let choices = self.choices(edge.to);
            if offered != choices {
                return Some(Verdict::KeyMerges {
                    path,
                    other,
                    after: Vec::new(),
                });
            }
            for (index, choice) in choices.iter().enumerate() {
                // A step past a bound reached no kept state to compare.
                let Some(&to) = next.get(&(edge.to, index)) else {
                    continue;
                };
                // The merged state, reached once above, copied for each
                // choice where the model copies its states; replayed from
                // the start again where it does not.
                let mut stepped = self
                    .model
                    .copy(&merged)
                    .unwrap_or_else(|| replay(self.model, &path));
                self.model.apply(&mut stepped, choice.clone());

                if fingerprint(&stepped.key()) != self.nodes[to].print || !agrees(&stepped, to) {
                    return Some(Verdict::KeyMerges {
                        path,
                        other,
                        after: vec![choice.clone()],
                    });
                }
            }
        }
        None
    }
}

// ---------------------------------------------------------------------------
// Exploring from other starts

/// `model` explored from the state `prefix` reaches from its start: the
/// same model, its states and choices, with that state for its start.
pub struct After<'a, M: Model> {
    /// The model.
    pub model: &'a M,
    /// The choices made before the exploration starts.
    pub prefix: Vec<M::Choice>,
}

impl<M: Model> Model for After<'_, M> {
    type State = M::State;
    type Choice = M::Choice;
    type Violation = M::Violation;

    fn start(&self) -> M::State {
        replay(self.model, &self.prefix)
    }
    fn choices(&self, state: &M::State, out: &mut Vec<M::Choice>) {
        self.model.choices(state, out);
    }
    fn apply(&self, state: &mut M::State, choice: M::Choice) {
        self.model.apply(state, choice);
    }
    fn check(&self, state: &M::State) -> Result<(), M::Violation> {
        self.model.check(state)
    }
    fn settled(&self, state: &M::State) -> bool {
        self.model.settled(state)
    }
    fn copy(&self, state: &M::State) -> Option<M::State> {
        self.model.copy(state)
    }
    fn eventually(&self, state: &M::State) -> bool {
        self.model.eventually(state)
    }
    fn recurring(&self, state: &M::State) -> bool {
        self.model.recurring(state)
    }
    fn fair_choice(&self, state: &M::State, choice: &M::Choice) -> bool {
        self.model.fair_choice(state, choice)
    }
    fn fair_pending(&self, state: &M::State) -> bool {
        self.model.fair_pending(state)
    }
}

/// `model` explored from several states at once, as one exploration: a
/// root before them, whose choices each begin from a copy of one start,
/// so a state two starts both reach is explored once. A start is a state
/// the model holds already, such as one another exploration reached, and
/// `copy` makes a state that goes on as it would; nothing runs the choices
/// that led to it again.
pub struct FromStates<M: Model, F> {
    /// The model.
    pub model: M,
    /// The states it starts from.
    pub starts: Vec<M::State>,
    /// A state that goes on as the given one would.
    pub copy: F,
}

/// A state of [`FromStates`]: the root, or a state of the model.
pub enum Begun<S> {
    /// Before any start.
    Root,
    /// A state of the model.
    At(S),
}

/// A choice of [`FromStates`]: which start to begin from, at the root, or
/// one of the model's.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Then<C> {
    /// Begins from the start of this index.
    Begin(usize),
    /// A choice of the model.
    Step(C),
}

impl<S: StateKey> StateKey for Begun<S> {
    type Key = Option<S::Key>;
    type Clock = Option<S::Clock>;

    fn key(&self) -> Option<S::Key> {
        match self {
            Begun::Root => None,
            Begun::At(state) => Some(state.key()),
        }
    }
    fn clock(&self) -> Option<S::Clock> {
        match self {
            Begun::Root => None,
            Begun::At(state) => Some(state.clock()),
        }
    }
}

impl<M: Model, F: Fn(&M::State) -> M::State> Model for FromStates<M, F> {
    type State = Begun<M::State>;
    type Choice = Then<M::Choice>;
    type Violation = M::Violation;

    fn start(&self) -> Begun<M::State> {
        Begun::Root
    }
    fn choices(&self, state: &Begun<M::State>, out: &mut Vec<Then<M::Choice>>) {
        match state {
            Begun::Root => out.extend((0..self.starts.len()).map(Then::Begin)),
            Begun::At(state) => {
                let mut choices = Vec::new();
                self.model.choices(state, &mut choices);
                out.extend(choices.into_iter().map(Then::Step));
            }
        }
    }
    fn apply(&self, state: &mut Begun<M::State>, choice: Then<M::Choice>) {
        match (state, choice) {
            (state @ Begun::Root, Then::Begin(start)) => {
                *state = Begun::At((self.copy)(&self.starts[start]));
            }
            (Begun::At(state), Then::Step(choice)) => self.model.apply(state, choice),
            _ => unreachable!("the root begins, and a model's state steps"),
        }
    }
    fn check(&self, state: &Begun<M::State>) -> Result<(), M::Violation> {
        match state {
            Begun::Root => Ok(()),
            Begun::At(state) => self.model.check(state),
        }
    }
    fn settled(&self, state: &Begun<M::State>) -> bool {
        match state {
            Begun::Root => true,
            Begun::At(state) => self.model.settled(state),
        }
    }
    fn copy(&self, state: &Begun<M::State>) -> Option<Begun<M::State>> {
        match state {
            Begun::Root => Some(Begun::Root),
            Begun::At(state) => self.model.copy(state).map(Begun::At),
        }
    }
    fn eventually(&self, state: &Begun<M::State>) -> bool {
        match state {
            Begun::Root => true,
            Begun::At(state) => self.model.eventually(state),
        }
    }
    fn recurring(&self, state: &Begun<M::State>) -> bool {
        match state {
            Begun::Root => true,
            Begun::At(state) => self.model.recurring(state),
        }
    }
    fn fair_choice(&self, state: &Begun<M::State>, choice: &Then<M::Choice>) -> bool {
        match (state, choice) {
            (Begun::At(state), Then::Step(choice)) => self.model.fair_choice(state, choice),
            _ => false,
        }
    }
    fn fair_pending(&self, state: &Begun<M::State>) -> bool {
        match state {
            Begun::Root => false,
            Begun::At(state) => self.model.fair_pending(state),
        }
    }
}

/// Every path of `depth` choices from `model`'s start, and every shorter
/// one that ends where there is no choice: explorations from each of them
/// ([`After`]) reach every state the model reaches `depth` choices or more
/// from its start, and with the states on the way to them
/// ([`explore_in_pieces`] checks those) every state.
pub fn prefixes<M: Model>(model: &M, depth: usize) -> Vec<Vec<M::Choice>> {
    let mut done = Vec::new();
    let mut paths = vec![Vec::new()];
    for _ in 0..depth {
        let mut longer = Vec::new();
        for path in paths {
            let mut choices = Vec::new();
            model.choices(&replay(model, &path), &mut choices);
            if choices.is_empty() {
                done.push(path);
                continue;
            }
            for choice in choices {
                let mut next = path.clone();
                next.push(choice);
                longer.push(next);
            }
        }
        paths = longer;
    }
    done.extend(paths);
    done
}

/// What exploring a model in pieces found.
#[derive(Debug)]
pub struct Pieces<C, V> {
    /// How many explorations ran.
    pub runs: usize,
    /// Their distinct states, added up: a state two pieces both reach
    /// counts twice.
    pub states: usize,
    /// Their transitions, added up.
    pub transitions: usize,
    /// The states on the way to the pieces' starts, checked before them.
    pub on_the_way: usize,
    /// The longest prefix explored from.
    pub deepest: usize,
    /// The first piece whose verdict was not that every property holds,
    /// with the prefix it started after: a broken property, a liveness
    /// failure, or a ceiling reached by a piece that cannot be split.
    pub found: Option<(Vec<C>, Report<C, V>)>,
}

impl<C: fmt::Debug, V: fmt::Debug> fmt::Display for Pieces<C, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} pieces, prefixes of up to {} choices, {} states and {} transitions \
             added up, {} states on the way to them",
            self.runs, self.deepest, self.states, self.transitions, self.on_the_way
        )?;
        match &self.found {
            None => writeln!(f, ", holds"),
            Some((prefix, report)) => write!(f, ", after {prefix:?}: {report}"),
        }
    }
}

/// Explores `model` once from after each of `starts`, in order, each
/// exploration within `bounds`, and together covering every state the
/// model reaches from them. Every state on the way to a start is checked
/// first. A piece that reaches the states ceiling is explored again from
/// after each choice its prefix offers next, one choice longer, so each
/// piece finishes with a verdict. Stops at the first piece with another
/// verdict than that every property holds.
///
/// From the starts `[[]]`, the pieces cover the whole model. From
/// [`prefixes`], they do too, and each is explored only as far as it
/// needs. Each piece is its own graph: liveness is read in each, and a
/// cycle that leaves a piece's states is not in it.
pub fn explore_in_pieces<M: Model>(
    model: &M,
    starts: Vec<Vec<M::Choice>>,
    bounds: Bounds,
) -> Pieces<M::Choice, M::Violation> {
    in_pieces(model, starts, bounds, |piece, bounds| {
        explore(piece, bounds)
    })
}

/// As [`explore_in_pieces`], with each piece's key audited ([`audit`]):
/// wherever a state merged with one already kept, the two must step alike,
/// and a key that merges states with different futures stops it with
/// [`Verdict::KeyMerges`].
pub fn audit_in_pieces<M: Model>(
    model: &M,
    starts: Vec<Vec<M::Choice>>,
    bounds: Bounds,
) -> Pieces<M::Choice, M::Violation>
where
    M::Choice: PartialEq,
{
    in_pieces(model, starts, bounds, |piece, bounds| audit(piece, bounds))
}

/// The pieces of [`explore_in_pieces`], each explored with `walk`. Each
/// piece prints a line when it ends, as a pieced run can take hours.
fn in_pieces<M: Model>(
    model: &M,
    starts: Vec<Vec<M::Choice>>,
    bounds: Bounds,
    walk: impl Fn(&After<'_, M>, Bounds) -> Report<M::Choice, M::Violation>,
) -> Pieces<M::Choice, M::Violation> {
    let mut pieces = Pieces {
        runs: 0,
        states: 0,
        transitions: 0,
        on_the_way: 0,
        deepest: 0,
        found: None,
    };
    let mut checked = std::collections::HashSet::new();
    let mut todo: Vec<Vec<M::Choice>> = starts.into_iter().rev().collect();
    while let Some(prefix) = todo.pop() {
        // The states on the way to the start, each once.
        let mut state = model.start();
        for at in 0..prefix.len() {
            if checked.insert(fingerprint(&state.key())) {
                pieces.on_the_way += 1;
                if let Err(violation) = model.check(&state) {
                    let path = prefix[..at].to_vec();
                    pieces.found = Some((
                        path.clone(),
                        Report {
                            states: 0,
                            transitions: 0,
                            depth: 0,
                            verdict: Verdict::Violated { path, violation },
                        },
                    ));
                    return pieces;
                }
            }
            model.apply(&mut state, prefix[at].clone());
        }
        let piece = After {
            model,
            prefix: prefix.clone(),
        };
        let began = std::time::Instant::now();
        let report = walk(&piece, bounds);
        print!(
            "  piece {} after {} choices {prefix:?}, in {:.2?}: {report}",
            pieces.runs + 1,
            prefix.len(),
            began.elapsed()
        );
        pieces.runs += 1;
        pieces.states += report.states;
        pieces.transitions += report.transitions;
        pieces.deepest = pieces.deepest.max(prefix.len());
        match report.verdict {
            Verdict::Holds => {}
            Verdict::Unfinished {
                ceiling: Ceiling::States,
            } => {
                let mut next = Vec::new();
                piece.choices(&piece.start(), &mut next);
                if next.is_empty() {
                    pieces.found = Some((prefix, report));
                    return pieces;
                }
                // In reverse, so the first choice is explored first.
                for choice in next.into_iter().rev() {
                    let mut longer = prefix.clone();
                    longer.push(choice);
                    todo.push(longer);
                }
            }
            _ => {
                pieces.found = Some((prefix, report));
                return pieces;
            }
        }
    }
    pieces
}
#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::Cell;

    /// A model given as a table: states are numbers, each choice moves to
    /// another state and moves the clock by some amount. The key is the
    /// number alone, so states that differ only in the clock are one.
    struct Table {
        /// `(from, to, clock moves by)`; a state's choices are its rows in
        /// order, named by their index.
        rows: Vec<(u8, u8, u32)>,
        settled: Vec<u8>,
        eventually: Option<Vec<u8>>,
        recurring: Option<Vec<u8>>,
        fair: Vec<usize>,
        pending: Option<Vec<u8>>,
        pending_after: Option<u32>,
        bad: Vec<u8>,
        bad_after: Option<u32>,
        eventually_after: Option<u32>,
        /// When set to `(calls, n)`, the `n`th call of `apply` lands 100
        /// states further on, so one path does not always reach one state.
        flaky: Option<(Cell<u32>, u32)>,
        /// Whether it copies its states.
        copies: bool,
        /// How many times it started.
        starts: Cell<u32>,
    }

    #[derive(Debug)]
    struct At {
        node: u8,
        clock: u32,
    }

    impl StateKey for At {
        type Key = u8;
        type Clock = u32;
        fn key(&self) -> u8 {
            self.node
        }
        fn clock(&self) -> u32 {
            self.clock
        }
    }

    #[derive(Debug, PartialEq)]
    struct Bad(u8);

    impl Model for Table {
        type State = At;
        type Choice = usize;
        type Violation = Bad;
        fn start(&self) -> At {
            self.starts.set(self.starts.get() + 1);
            At { node: 0, clock: 0 }
        }
        fn choices(&self, state: &At, out: &mut Vec<usize>) {
            out.extend(
                self.rows
                    .iter()
                    .enumerate()
                    .filter(|(_, row)| row.0 == state.node)
                    .map(|(i, _)| i),
            );
        }
        fn apply(&self, state: &mut At, choice: usize) {
            let mut row = self.rows[choice];
            assert_eq!(state.node, row.0, "the witness choice must be enabled");
            if let Some((calls, n)) = &self.flaky {
                calls.set(calls.get() + 1);
                if calls.get() == *n {
                    row.1 += 100;
                }
            }
            state.node = row.1;
            state.clock += row.2;
        }
        fn check(&self, state: &At) -> Result<(), Bad> {
            match self.bad.contains(&state.node)
                || self.bad_after.is_some_and(|clock| state.clock >= clock)
            {
                true => Err(Bad(state.node)),
                false => Ok(()),
            }
        }
        fn settled(&self, state: &At) -> bool {
            self.settled.contains(&state.node)
        }
        fn copy(&self, state: &At) -> Option<At> {
            self.copies.then_some(At {
                node: state.node,
                clock: state.clock,
            })
        }
        fn eventually(&self, state: &At) -> bool {
            self.eventually
                .as_ref()
                .is_none_or(|nodes| nodes.contains(&state.node))
                && self
                    .eventually_after
                    .is_none_or(|clock| state.clock >= clock)
        }
        fn recurring(&self, state: &At) -> bool {
            self.recurring
                .as_ref()
                .is_none_or(|nodes| nodes.contains(&state.node))
        }
        fn fair_choice(&self, _state: &At, choice: &usize) -> bool {
            self.fair.contains(choice)
        }
        fn fair_pending(&self, state: &At) -> bool {
            if let Some(clock) = self.pending_after {
                return state.clock >= clock;
            }
            self.pending.as_ref().map_or_else(
                || {
                    self.rows
                        .iter()
                        .enumerate()
                        .any(|(i, row)| row.0 == state.node && self.fair.contains(&i))
                },
                |nodes| nodes.contains(&state.node),
            )
        }
    }

    fn table(rows: &[(u8, u8, u32)], settled: &[u8]) -> Table {
        Table {
            rows: rows.to_vec(),
            settled: settled.to_vec(),
            eventually: None,
            recurring: None,
            fair: Vec::new(),
            pending: None,
            pending_after: None,
            bad: Vec::new(),
            bad_after: None,
            eventually_after: None,
            flaky: None,
            copies: false,
            starts: Cell::new(0),
        }
    }

    const WIDE: Bounds = Bounds {
        states: 1000,
        depth: 1000,
    };

    /// Runs `path` then `cycle` and says whether the cycle came back to
    /// where it started, and whether the clock moved on the way.
    fn goes_round(model: &Table, path: &[usize], cycle: &[usize]) -> (bool, bool) {
        let mut state = replay(model, path);
        let (key, clock) = (state.key(), state.clock());
        for &choice in cycle {
            model.apply(&mut state, choice);
        }
        (state.key() == key, state.clock() != clock)
    }

    #[test]
    fn a_loop_that_lets_time_pass_through_a_settled_state_holds() {
        // 0 -> 1 -> 2 -> 1, time moving on each, and 1 settled.
        let model = table(&[(0, 1, 0), (1, 2, 1), (2, 1, 1)], &[1]);
        let report = explore(&model, WIDE);
        assert!(matches!(report.verdict, Verdict::Holds), "{report}");
        assert_eq!(report.states, 3, "the state at each time is one state");
    }

    #[test]
    fn a_loop_at_one_instant_is_a_cycle_with_the_clock_still() {
        // The same loop with no time on the way back.
        let model = table(&[(0, 1, 0), (1, 2, 0), (2, 1, 0), (1, 3, 5)], &[1, 3]);
        let report = explore(&model, WIDE);
        let Verdict::ClockStill { path, cycle } = &report.verdict else {
            panic!("{report}");
        };
        assert_eq!(goes_round(&model, path, cycle), (true, false));
    }

    #[test]
    fn a_state_that_loops_to_itself_at_one_instant_is_found() {
        let model = table(&[(0, 1, 1), (1, 1, 0)], &[1]);
        let report = explore(&model, WIDE);
        let Verdict::ClockStill { path, cycle } = &report.verdict else {
            panic!("{report}");
        };
        assert_eq!(cycle.len(), 1);
        assert_eq!(goes_round(&model, path, cycle), (true, false));
    }

    #[test]
    fn a_loop_among_unsettled_states_is_a_livelock_even_as_time_moves() {
        let model = table(&[(0, 1, 0), (1, 2, 1), (2, 1, 1), (0, 3, 0)], &[3]);
        let report = explore(&model, WIDE);
        let Verdict::Livelock { path, cycle } = &report.verdict else {
            panic!("{report}");
        };
        assert_eq!(goes_round(&model, path, cycle), (true, true));
    }

    #[test]
    fn an_unsettled_state_with_no_choice_is_a_deadlock() {
        let model = table(&[(0, 1, 0), (0, 2, 0)], &[1]);
        let report = explore(&model, WIDE);
        let Verdict::Deadlock { path } = &report.verdict else {
            panic!("{report}");
        };
        let state = replay(&model, path);
        let mut choices = Vec::new();
        model.choices(&state, &mut choices);
        assert!(choices.is_empty() && !model.settled(&state));
    }

    /// The audit to a depth stops at the depth it is given: a chain longer
    /// than the depth holds to that depth, and no kept state lies past it.
    #[test]
    fn the_audit_to_a_depth_stops_at_that_depth() {
        let rows: Vec<(u8, u8, u32)> = (0..9).map(|n| (n, n + 1, 1)).collect();
        let model = table(&rows, &(0..10).collect::<Vec<u8>>());
        for depth in [2, 5] {
            let report = audit_to_depth(&model, 1000, depth);
            assert!(
                matches!(report.verdict, Verdict::HoldsToDepth { depth: reached } if reached == depth),
                "{report}"
            );
            assert_eq!(report.depth, depth, "{report}");
            assert_eq!(report.states, explore_to_depth(&model, 1000, depth).states);
        }
    }

    /// A table's copies step as its states replayed, and the audit goes on
    /// from them to the same verdict as from replays.
    #[test]
    fn a_copy_steps_alike_and_the_audit_agrees_with_and_without_copies() {
        let rows = [(0, 1, 0), (1, 2, 1), (2, 1, 1), (0, 2, 0)];
        let copying = Table {
            copies: true,
            ..table(&rows, &[1])
        };
        assert!(copies_step_alike(&copying, 100).is_ok_and(|compared| compared > 0));
        let (with, without) = (audit(&copying, WIDE), audit(&table(&rows, &[1]), WIDE));
        assert!(matches!(with.verdict, Verdict::Holds), "{with}");
        assert!(matches!(without.verdict, Verdict::Holds), "{without}");
        assert_eq!(
            (with.states, with.transitions),
            (without.states, without.transitions)
        );
    }

    /// The set walk finds the same verdicts as the graph walk on the
    /// loops above, with a path and a cycle that go round as they say.
    #[test]
    fn the_set_walk_finds_loops_on_its_path() {
        let passes = table(&[(0, 1, 0), (1, 2, 1), (2, 1, 1)], &[1]);
        let report = explore_set(&passes, WIDE);
        assert!(matches!(report.verdict, Verdict::HoldsBySet), "{report}");
        assert_eq!(report.states, 3);

        let still = table(&[(0, 1, 0), (1, 2, 0), (2, 1, 0), (1, 3, 5)], &[1, 3]);
        let report = explore_set(&still, WIDE);
        let Verdict::ClockStill { path, cycle } = &report.verdict else {
            panic!("{report}");
        };
        assert_eq!(goes_round(&still, path, cycle), (true, false));

        let to_itself = table(&[(0, 1, 1), (1, 1, 0)], &[1]);
        let report = explore_set(&to_itself, WIDE);
        let Verdict::ClockStill { path, cycle } = &report.verdict else {
            panic!("{report}");
        };
        assert_eq!(cycle.len(), 1);
        assert_eq!(goes_round(&to_itself, path, cycle), (true, false));

        let unsettled = table(&[(0, 1, 0), (1, 2, 1), (2, 1, 1), (0, 3, 0)], &[3]);
        let report = explore_set(&unsettled, WIDE);
        let Verdict::Livelock { path, cycle } = &report.verdict else {
            panic!("{report}");
        };
        assert_eq!(goes_round(&unsettled, path, cycle), (true, true));

        let stuck = table(&[(0, 1, 0), (0, 2, 0)], &[1]);
        let report = explore_set(&stuck, WIDE);
        let Verdict::Deadlock { path } = &report.verdict else {
            panic!("{report}");
        };
        let state = replay(&stuck, path);
        let mut choices = Vec::new();
        stuck.choices(&state, &mut choices);
        assert!(choices.is_empty() && !stuck.settled(&state));
    }

    #[test]
    fn a_bad_state_is_reported_with_the_path_to_it() {
        let mut model = table(&[(0, 1, 0), (1, 2, 0), (0, 3, 0), (3, 4, 0)], &[2, 4]);
        model.bad = vec![4];
        let report = explore(&model, WIDE);
        let Verdict::Violated { path, violation } = &report.verdict else {
            panic!("{report}");
        };
        assert_eq!(violation, &Bad(4));
        assert!(model.check(&replay(&model, path)).is_err());
    }

    #[test]
    fn states_reached_many_ways_are_explored_once() {
        // A diamond of diamonds: 2^3 paths to the end, 7 states.
        let model = table(
            &[
                (0, 1, 0),
                (0, 2, 0),
                (1, 3, 0),
                (2, 3, 0),
                (3, 4, 0),
                (3, 5, 0),
                (4, 6, 0),
                (5, 6, 0),
            ],
            &[6],
        );
        let report = explore(&model, WIDE);
        assert!(matches!(report.verdict, Verdict::Holds), "{report}");
        assert_eq!(report.states, 7);
        assert_eq!(report.transitions, 8, "each choice is applied once");
    }

    /// A model that copies its states is gone back to by its copies, not
    /// started again, and is explored as one that does not.
    #[test]
    fn a_model_that_copies_its_states_is_not_started_again() {
        let rows = [(0, 1, 0), (0, 2, 1), (1, 3, 0), (2, 3, 1), (3, 4, 0)];
        let runs = [false, true].map(|copies| {
            let model = Table {
                copies,
                ..table(&rows, &[4])
            };
            let report = explore(&model, WIDE);
            assert!(matches!(report.verdict, Verdict::Holds), "{report}");
            (report.states, report.transitions, model.starts.get())
        });
        let [
            (states, transitions, replays),
            (copied_states, copied_transitions, starts),
        ] = runs;
        assert_eq!((states, transitions), (copied_states, copied_transitions));
        assert!(replays > 1, "without copies the explorer replays");
        assert_eq!(starts, 1, "with copies it starts once");
    }

    #[test]
    fn the_depth_is_the_longest_shortest_path() {
        // Depth first finds 3 through 1 and 2 first, three choices from
        // the start, though one choice reaches it.
        let model = table(&[(0, 1, 0), (0, 3, 0), (1, 2, 0), (2, 3, 0)], &[3]);
        let report = explore(&model, WIDE);
        assert!(matches!(report.verdict, Verdict::Holds), "{report}");
        assert_eq!(report.depth, 2, "2 is two choices from the start");
    }

    #[test]
    fn reaching_a_bound_is_no_verdict() {
        let rows: Vec<_> = (0..20).map(|n| (n, n + 1, 1)).collect();
        let model = table(&rows, &[20]);
        let few = explore(
            &model,
            Bounds {
                states: 5,
                depth: 1000,
            },
        );
        assert!(
            matches!(
                few.verdict,
                Verdict::Unfinished {
                    ceiling: Ceiling::States
                }
            ),
            "{few}"
        );
        let shallow = explore(
            &model,
            Bounds {
                states: 1000,
                depth: 5,
            },
        );
        assert!(
            matches!(
                shallow.verdict,
                Verdict::Unfinished {
                    ceiling: Ceiling::Depth
                }
            ),
            "{shallow}"
        );
        assert!(matches!(explore(&model, WIDE).verdict, Verdict::Holds));
    }

    #[test]
    fn a_state_met_first_by_a_long_path_is_explored_from_its_shortest() {
        // Depth first meets 2 at depth two, through 1, and stops at 3, past
        // a depth bound of two; the bad 4 lies past 3. 2 is also one choice
        // from the start, which puts 3 within the bound and 4 just past it,
        // where every state met is still checked.
        let mut model = table(
            &[(0, 1, 1), (1, 2, 1), (2, 3, 1), (3, 4, 1), (0, 2, 1)],
            &[4],
        );
        model.bad = vec![4];
        let plain = explore(
            &model,
            Bounds {
                states: 1000,
                depth: 2,
            },
        );
        assert!(
            matches!(
                plain.verdict,
                Verdict::Unfinished {
                    ceiling: Ceiling::Depth
                }
            ),
            "{plain}"
        );
        let shortest = explore_to_depth(&model, 1000, 2);
        let Verdict::Violated { path, violation } = &shortest.verdict else {
            panic!("{shortest}");
        };
        assert_eq!(violation, &Bad(4));
        assert_eq!(path.len(), 3);
        model.bad.clear();
        let clean = explore_to_depth(&model, 1000, 2);
        assert!(
            matches!(clean.verdict, Verdict::HoldsToDepth { depth: 2 }),
            "{clean}"
        );
    }

    #[test]
    fn liveness_and_the_audit_see_the_same_graph_with_fewer_transitions_kept() {
        // A loop at one instant among settled states: no cycle check of an
        // unsettled loop reads it, but the clock check does, so it is kept.
        let still = table(&[(0, 1, 1), (1, 2, 0), (2, 1, 0)], &[0, 1, 2]);
        assert!(matches!(
            explore(&still, WIDE).verdict,
            Verdict::ClockStill { .. }
        ));
        // The same loop with time moving is in no cycle check and holds.
        let moving = table(&[(0, 1, 1), (1, 2, 1), (2, 1, 1)], &[0, 1, 2]);
        assert!(matches!(explore(&moving, WIDE).verdict, Verdict::Holds));
        // A loop that never meets the eventuality is still found.
        let mut owed = table(&[(0, 1, 1), (1, 2, 1), (2, 1, 1), (0, 3, 1)], &[0, 1, 2, 3]);
        owed.eventually = Some(vec![3]);
        assert!(matches!(
            explore(&owed, WIDE).verdict,
            Verdict::Eventually { .. }
        ));
    }

    #[test]
    fn a_cycle_found_before_the_bound_still_counts() {
        // A loop at one instant early on, and a long chain after it.
        let mut rows = vec![(0, 1, 0), (1, 0, 0), (0, 2, 1)];
        rows.extend((2..30).map(|n| (n, n + 1, 1)));
        let model = table(&rows, &[30]);
        let report = explore(
            &model,
            Bounds {
                states: 10,
                depth: 1000,
            },
        );
        assert!(
            matches!(report.verdict, Verdict::ClockStill { .. }),
            "{report}"
        );
    }

    #[test]
    fn a_model_that_does_not_repeat_itself_is_caught() {
        // Two choices from state 1: the second needs state 1 again, and
        // the replay that rebuilds it, the third call, goes astray.
        let mut model = table(&[(0, 1, 0), (1, 2, 0), (1, 3, 0)], &[2, 3, 101]);
        model.flaky = Some((Cell::new(0), 3));
        let report = explore(&model, WIDE);
        assert!(
            matches!(report.verdict, Verdict::Nondeterministic { .. }),
            "{report}"
        );
    }

    /// Replays a temporal counterexample and checks the predicate on
    /// every state of its suffix, including both ends of the cycle.
    fn misses(model: &Table, path: &[usize], cycle: &[usize], eventual: bool) {
        let predicate = |state: &At| {
            if eventual {
                model.eventually(state)
            } else {
                model.recurring(state)
            }
        };
        let mut state = model.start();
        for &choice in path {
            if eventual {
                assert!(!predicate(&state));
            }
            model.apply(&mut state, choice);
        }
        assert!(!predicate(&state));
        let key = state.key();
        let clock = state.clock();
        let mut fair = false;
        for &choice in cycle {
            fair |= !model.fair_pending(&state) || model.fair_choice(&state, &choice);
            model.apply(&mut state, choice);
            assert!(!predicate(&state));
        }
        if cycle.is_empty() {
            let mut enabled = Vec::new();
            model.choices(&state, &mut enabled);
            assert!(enabled.is_empty());
        } else {
            assert_eq!(state.key(), key);
            assert!(state.clock() > clock);
            assert!(fair, "repeating the witness must meet weak fairness");
        }
    }

    #[test]
    fn settled_time_advancing_cycle_does_not_satisfy_eventuality() {
        let mut model = table(&[(0, 1, 0), (1, 2, 1), (2, 1, 1)], &[1, 2]);
        model.eventually = Some(vec![3]);
        let report = explore(&model, WIDE);
        let Verdict::Eventually { path, cycle } = &report.verdict else {
            panic!("{report}");
        };
        misses(&model, path, cycle, true);
    }

    #[test]
    fn a_settled_terminal_state_can_miss_eventuality() {
        let mut model = table(&[(0, 1, 0)], &[1]);
        model.eventually = Some(vec![2]);
        let report = explore(&model, WIDE);
        let Verdict::Eventually { path, cycle } = &report.verdict else {
            panic!("{report}");
        };
        assert!(cycle.is_empty());
        misses(&model, path, cycle, true);
    }

    #[test]
    fn reaching_the_goal_once_discharges_eventuality() {
        let mut model = table(&[(0, 1, 0), (1, 2, 1), (2, 2, 1)], &[2]);
        model.eventually = Some(vec![1]);
        let report = explore(&model, WIDE);
        assert!(matches!(report.verdict, Verdict::Holds), "{report}");
        model.recurring = Some(vec![1]);
        let report = explore(&model, WIDE);
        let Verdict::Recurrence { path, cycle } = &report.verdict else {
            panic!("{report}");
        };
        misses(&model, path, cycle, false);
    }

    #[test]
    fn a_goal_at_the_start_discharges_eventuality() {
        let mut model = table(&[(0, 1, 1)], &[1]);
        model.eventually = Some(vec![0]);
        let report = explore(&model, WIDE);
        assert!(matches!(report.verdict, Verdict::Holds), "{report}");
    }

    #[test]
    fn a_merged_witness_uses_the_path_that_never_reached_the_goal() {
        let mut model = table(
            &[(0, 1, 0), (1, 3, 0), (0, 2, 0), (2, 3, 0), (3, 3, 1)],
            &[3],
        );
        model.eventually = Some(vec![1]);
        let report = explore(&model, WIDE);
        let Verdict::Eventually { path, cycle } = &report.verdict else {
            panic!("{report}");
        };
        misses(&model, path, cycle, true);
    }

    #[test]
    fn weak_fairness_excludes_continuously_refusing_the_selected_action() {
        let mut model = table(&[(0, 0, 1), (0, 1, 1)], &[0, 1]);
        model.eventually = Some(vec![1]);
        let report = explore(&model, WIDE);
        assert!(
            matches!(report.verdict, Verdict::Eventually { .. }),
            "{report}"
        );
        model.fair = vec![1];
        let report = explore(&model, WIDE);
        assert!(matches!(report.verdict, Verdict::Holds), "{report}");
    }

    #[test]
    fn weak_fairness_allows_refusal_when_the_action_is_disabled_repeatedly() {
        let mut model = table(&[(0, 1, 1), (1, 0, 1), (0, 2, 1)], &[0, 1, 2]);
        model.eventually = Some(vec![2]);
        model.fair = vec![2];
        let report = explore(&model, WIDE);
        let Verdict::Eventually { path, cycle } = &report.verdict else {
            panic!("{report}");
        };
        misses(&model, path, cycle, true);
    }

    #[test]
    fn a_fair_witness_takes_the_selected_edge_even_if_an_unfair_loop_is_found_first() {
        let mut model = table(&[(0, 0, 1), (0, 1, 1), (1, 0, 1)], &[0, 1]);
        model.eventually = Some(vec![2]);
        model.fair = vec![1, 2];
        let report = explore(&model, WIDE);
        let Verdict::Eventually { path, cycle } = &report.verdict else {
            panic!("{report}");
        };
        misses(&model, path, cycle, true);
    }

    #[test]
    fn fairness_does_not_hide_a_cycle_with_the_clock_still() {
        let mut model = table(&[(0, 0, 0), (0, 1, 1)], &[0, 1]);
        model.eventually = Some(vec![1]);
        model.fair = vec![1];
        let report = explore(&model, WIDE);
        assert!(
            matches!(report.verdict, Verdict::ClockStill { .. }),
            "{report}"
        );
    }

    #[test]
    fn a_fair_obligation_can_persist_between_scheduler_turns() {
        let mut model = table(&[(0, 1, 1), (1, 0, 1), (0, 2, 1)], &[0, 1, 2]);
        model.eventually = Some(vec![2]);
        model.fair = vec![2];
        model.pending = Some(vec![0, 1]);
        let report = explore(&model, WIDE);
        assert!(matches!(report.verdict, Verdict::Holds), "{report}");
        model.rows.push((2, 0, 1));
        model.recurring = Some(vec![3]);
        let report = explore(&model, WIDE);
        let Verdict::Recurrence { path, cycle } = &report.verdict else {
            panic!("{report}");
        };
        misses(&model, path, cycle, false);
    }

    #[test]
    fn an_unexplored_goal_does_not_discharge_eventuality() {
        let mut model = table(&[(0, 1, 1), (1, 2, 1)], &[0, 1, 2]);
        model.eventually = Some(vec![2]);
        let report = explore(
            &model,
            Bounds {
                states: 2,
                depth: 2,
            },
        );
        assert!(
            matches!(report.verdict, Verdict::Unfinished { .. }),
            "{report}"
        );
    }

    #[test]
    fn safety_is_checked_before_merging_an_arrival() {
        let mut model = table(&[(0, 0, 1)], &[0]);
        model.bad_after = Some(1);
        let report = explore(&model, WIDE);
        let Verdict::Violated { path, .. } = &report.verdict else {
            panic!("{report}");
        };
        assert!(model.check(&replay(&model, path)).is_err());
    }

    #[test]
    fn equal_keys_must_agree_on_eventuality() {
        let mut model = table(&[(0, 0, 1)], &[0]);
        model.eventually_after = Some(1);
        let report = explore(&model, WIDE);
        assert!(
            matches!(report.verdict, Verdict::Nondeterministic { .. }),
            "{report}"
        );
    }

    #[test]
    fn equal_keys_must_agree_on_fair_obligations() {
        let mut model = table(&[(0, 0, 1)], &[0]);
        model.pending_after = Some(1);
        let report = explore(&model, WIDE);
        assert!(
            matches!(report.verdict, Verdict::Nondeterministic { .. }),
            "{report}"
        );
    }

    #[test]
    fn terminal_states_must_satisfy_recurrence() {
        let mut model = table(&[(0, 1, 1)], &[1]);
        model.recurring = Some(vec![0]);
        let report = explore(&model, WIDE);
        let Verdict::Recurrence { path, cycle } = &report.verdict else {
            panic!("{report}");
        };
        misses(&model, path, cycle, false);
    }

    /// Two ways to state 1, which remembers the way in a bit its key
    /// leaves out, or not, and then goes to 2 or 3 by that bit.
    struct Forgetful {
        /// Whether the key holds the bit.
        keyed: bool,
    }

    #[derive(Debug)]
    struct Remembers {
        node: u8,
        bit: bool,
        keyed: bool,
        clock: u32,
    }

    impl StateKey for Remembers {
        type Key = (u8, Option<bool>);
        type Clock = u32;
        fn key(&self) -> (u8, Option<bool>) {
            (self.node, self.keyed.then_some(self.bit))
        }
        fn clock(&self) -> u32 {
            self.clock
        }
    }

    impl Model for Forgetful {
        type State = Remembers;
        type Choice = bool;
        type Violation = Bad;
        fn start(&self) -> Remembers {
            Remembers {
                node: 0,
                bit: false,
                keyed: self.keyed,
                clock: 0,
            }
        }
        fn choices(&self, state: &Remembers, out: &mut Vec<bool>) {
            match state.node {
                0 => out.extend([false, true]),
                1 => out.push(false),
                _ => {}
            }
        }
        fn apply(&self, state: &mut Remembers, choice: bool) {
            state.clock += 1;
            state.node = match state.node {
                0 => {
                    state.bit = choice;
                    1
                }
                _ if state.bit => 2,
                _ => 3,
            };
        }
        fn check(&self, _: &Remembers) -> Result<(), Bad> {
            Ok(())
        }
        fn settled(&self, _: &Remembers) -> bool {
            true
        }
    }

    #[test]
    fn the_audit_finds_a_key_that_merges_different_futures() {
        let model = Forgetful { keyed: false };
        let report = explore(&model, WIDE);
        assert!(matches!(report.verdict, Verdict::Holds), "{report}");
        let report = audit(&model, WIDE);
        let Verdict::KeyMerges { path, other, after } = &report.verdict else {
            panic!("{report}");
        };
        let mut merged = replay(&model, path);
        let mut kept = replay(&model, other);
        assert_eq!(merged.key(), kept.key());
        for &choice in after {
            model.apply(&mut merged, choice);
            model.apply(&mut kept, choice);
        }
        assert_ne!(merged.key(), kept.key());
    }

    #[test]
    fn the_audit_passes_a_key_that_holds_the_state() {
        let report = audit(&Forgetful { keyed: true }, WIDE);
        assert!(matches!(report.verdict, Verdict::Holds), "{report}");
    }

    /// A chain 0 → 1 → 2 → 3 with a branch 1 → 4: pieces with a ceiling of
    /// one state split down to single states and still reach all five, and
    /// a bad state on the way to a fixed-depth start is found.
    #[test]
    fn pieces_cover_the_model_and_check_the_way_to_their_starts() {
        let rows = [(0, 1, 1), (1, 2, 1), (2, 3, 1), (1, 4, 1)];
        let model = table(&rows, &[3, 4]);
        let whole = explore(&model, WIDE);
        assert!(matches!(whole.verdict, Verdict::Holds), "{whole}");
        let one = Bounds {
            states: 1,
            depth: 1000,
        };
        let pieces = explore_in_pieces(&model, vec![Vec::new()], one);
        assert!(pieces.found.is_none(), "{pieces}");
        assert!(pieces.runs > 1, "{pieces}");
        // Every state but the start is some piece's start, the start
        // being on the way.
        let mut bad = table(&rows, &[3, 4]);
        bad.bad = vec![1];
        let pieces = explore_in_pieces(&bad, prefixes(&bad, 2), WIDE);
        match pieces.found {
            Some((path, report)) => {
                assert_eq!(path, vec![0]);
                assert!(matches!(
                    report.verdict,
                    Verdict::Violated {
                        violation: Bad(1),
                        ..
                    }
                ));
            }
            None => panic!("the bad state on the way was missed: {pieces}"),
        }
    }

    /// Two starts held as states, explored as one graph from a root: the
    /// states both reach are explored once.
    #[test]
    fn several_starts_are_one_graph() {
        let rows = [(0, 1, 1), (0, 2, 1), (1, 3, 1), (2, 3, 1)];
        let model = table(&rows, &[3]);
        let starts = vec![replay(&model, &[0]), replay(&model, &[1])];
        let from = FromStates {
            model,
            starts,
            copy: |at: &At| At {
                node: at.node,
                clock: at.clock,
            },
        };
        let report = explore(&from, WIDE);
        assert!(matches!(report.verdict, Verdict::Holds), "{report}");
        // The root, 1, 2 and 3.
        assert_eq!(report.states, 4);
    }
}

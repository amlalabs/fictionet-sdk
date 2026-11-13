//! The search: depth first from the start, each new state checked, equal
//! states merged by a fingerprint of their keys, and the graph read for
//! deadlocks and cycles at the end.

use std::collections::{HashMap, VecDeque};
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
    /// Running `path` again from the start reached a state with another key
    /// than the first time: the model is not repeatable, so nothing it
    /// found can be trusted.
    Nondeterministic {
        /// The choices from the start.
        path: Vec<C>,
    },
    /// From [`explore_to_depth`]: every state within `depth` choices of the
    /// start passed the check, each reached by its shortest path, and no
    /// state reached is a deadlock and no cycle among them keeps the clock
    /// still or stays among unsettled states. States further out were not
    /// explored.
    HoldsToDepth {
        /// The most choices from the start to a state explored.
        depth: usize,
    },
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
    /// What it found.
    pub verdict: Verdict<C, V>,
}

impl<C: fmt::Debug, V: fmt::Debug> fmt::Display for Report<C, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let counts = format!("{} states, {} transitions", self.states, self.transitions);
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
            Verdict::Nondeterministic { path } => {
                writeln!(f, "not repeatable: {counts}")?;
                steps(f, "path", path)
            }
            Verdict::HoldsToDepth { depth } => {
                writeln!(f, "holds within {depth} choices of the start: {counts}")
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
    run(model, bounds, false)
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
    run(model, Bounds { states, depth }, true)
}

fn run<M: Model>(model: &M, bounds: Bounds, shortest: bool) -> Report<M::Choice, M::Violation> {
    let mut search = Search {
        model,
        nodes: Vec::new(),
        index: HashMap::new(),
        edges: Vec::new(),
        transitions: 0,
        ceiling: None,
    };
    let walked = match shortest {
        true => search.walk_breadth(bounds),
        false => search.walk(bounds),
    };
    let verdict = match walked {
        Ok(()) => match search.liveness() {
            Verdict::Unfinished {
                ceiling: Ceiling::Depth,
            } if shortest => Verdict::HoldsToDepth {
                depth: bounds.depth,
            },
            verdict => verdict,
        },
        Err(verdict) => verdict,
    };
    Report {
        states: search.nodes.len(),
        transitions: search.transitions,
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
    settled: bool,
    /// The state it was first reached from, and the choice taken there.
    parent: Option<(usize, C)>,
    depth: usize,
    /// It was expanded and had no choice.
    stuck: bool,
}

/// One transition between distinct states.
struct Edge<C> {
    from: usize,
    choice: C,
    to: usize,
    /// The clock did not move.
    still: bool,
}

/// A node on the current path, its choices once expanded, and the index
/// of the next one to take.
struct Frame<C> {
    node: usize,
    choices: Option<Vec<C>>,
    next: usize,
}

struct Search<'m, M: Model> {
    model: &'m M,
    nodes: Vec<Node<M::Choice>>,
    index: HashMap<Fingerprint, usize>,
    edges: Vec<Edge<M::Choice>>,
    transitions: usize,
    ceiling: Option<Ceiling>,
}

type Found<M> = Verdict<<M as Model>::Choice, <M as Model>::Violation>;

/// Where one transition led.
enum Reached {
    /// A state already kept, now the live state's.
    Known(usize),
    /// A new state, kept.
    New(usize),
    /// A new state past a bound, not kept.
    Cut,
}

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
        let frame = |node| Frame {
            node,
            choices: None,
            next: 0,
        };
        let mut stack = vec![frame(0)];
        while let Some(top) = stack.last_mut() {
            let node = top.node;
            let choices = top.choices.get_or_insert_with(|| {
                // A node is expanded right after it is pushed, while the
                // live state is still its state.
                debug_assert_eq!(live, Some(node));
                self.expand(node, &state)
            });
            let Some(choice) = choices.get(top.next).cloned() else {
                stack.pop();
                continue;
            };
            top.next += 1;
            if live != Some(node) {
                state = self.rebuild(node)?;
            }
            match self.step(node, choice, &mut state, bounds)? {
                // Same key, same meaning: the live state serves as `to`'s.
                Reached::Known(to) => live = Some(to),
                Reached::New(to) => {
                    stack.push(frame(to));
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
        // is reached again from the start, once for each of its choices.
        let mut start = Some(self.begin()?);
        let mut queue = VecDeque::from([0]);
        while let Some(node) = queue.pop_front() {
            let state = match start.take() {
                Some(state) => state,
                None => self.rebuild(node)?,
            };
            let choices = self.expand(node, &state);
            let mut live = Some(state);
            for choice in choices {
                let mut state = match live.take() {
                    Some(state) => state,
                    None => self.rebuild(node)?,
                };
                if let Reached::New(to) = self.step(node, choice, &mut state, bounds)? {
                    queue.push_back(to);
                }
            }
        }
        Ok(())
    }

    /// `node`'s choices in `state`, its state.
    fn expand(&mut self, node: usize, state: &M::State) -> Vec<M::Choice> {
        let mut choices = Vec::new();
        self.model.choices(state, &mut choices);
        self.nodes[node].stuck = choices.is_empty();
        choices
    }

    /// Applies `choice` to `state`, which is `node`'s state, checks what it
    /// reaches if it is new, and keeps it if it is within the bounds.
    fn step(
        &mut self,
        node: usize,
        choice: M::Choice,
        state: &mut M::State,
        bounds: Bounds,
    ) -> Result<Reached, Found<M>> {
        let before = state.clock();
        self.model.apply(state, choice.clone());
        self.transitions += 1;
        let still = state.clock() == before;
        let print = fingerprint(&state.key());
        if let Some(&to) = self.index.get(&print) {
            self.link(node, choice, to, still);
            return Ok(Reached::Known(to));
        }
        if let Err(violation) = self.model.check(state) {
            let mut path = self.path(node);
            path.push(choice);
            return Err(Verdict::Violated { path, violation });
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
        self.link(node, choice, to, still);
        Ok(Reached::New(to))
    }

    /// Keeps the transition if a cycle the liveness check looks for can
    /// pass through it: one with the clock still, or one between unsettled
    /// states. Any other transition can be in neither, so it is not kept.
    fn link(&mut self, from: usize, choice: M::Choice, to: usize, still: bool) {
        if still || (!self.nodes[from].settled && !self.nodes[to].settled) {
            self.edges.push(Edge {
                from,
                choice,
                to,
                still,
            });
        }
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
            settled: self.model.settled(state),
            parent,
            depth,
            stuck: false,
        });
        id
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
        // The index holds each fingerprint once; a node is known by its
        // fingerprint there.
        if self.index.get(&fingerprint(&state.key())) == Some(&node) {
            Ok(state)
        } else {
            Err(Verdict::Nondeterministic { path })
        }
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
        if let Some((entry, cycle)) = self.cycle(|edge| edge.still) {
            return Verdict::ClockStill {
                path: self.path(entry),
                cycle,
            };
        }
        let unsettled =
            |edge: &Edge<M::Choice>| !self.nodes[edge.from].settled && !self.nodes[edge.to].settled;
        if let Some((entry, cycle)) = self.cycle(unsettled) {
            return Verdict::Livelock {
                path: self.path(entry),
                cycle,
            };
        }
        match self.ceiling {
            Some(ceiling) => Verdict::Unfinished { ceiling },
            None => Verdict::Holds,
        }
    }

    /// A cycle made only of edges that `keep` keeps: the node it starts
    /// and ends at, and the choices round it. Depth first over those
    /// edges; an edge back to a node on the current path closes a cycle,
    /// and a graph with any cycle has such an edge.
    fn cycle(&self, keep: impl Fn(&Edge<M::Choice>) -> bool) -> Option<(usize, Vec<M::Choice>)> {
        let mut out: Vec<Vec<usize>> = vec![Vec::new(); self.nodes.len()];
        for (i, edge) in self.edges.iter().enumerate() {
            if keep(edge) {
                out[edge.from].push(i);
            }
        }
        #[derive(Clone, Copy, PartialEq)]
        enum Mark {
            New,
            OnPath,
            Done,
        }
        let mut mark = vec![Mark::New; self.nodes.len()];
        for root in 0..self.nodes.len() {
            if mark[root] != Mark::New {
                continue;
            }
            // Nodes on the path with their next edge, and the edges taken.
            let mut stack = vec![(root, 0usize)];
            let mut taken: Vec<usize> = Vec::new();
            mark[root] = Mark::OnPath;
            while let Some(&(node, next)) = stack.last() {
                let Some(&e) = out[node].get(next) else {
                    mark[node] = Mark::Done;
                    stack.pop();
                    taken.pop();
                    continue;
                };
                if let Some(top) = stack.last_mut() {
                    top.1 += 1;
                }
                let to = self.edges[e].to;
                match mark[to] {
                    Mark::New => {
                        mark[to] = Mark::OnPath;
                        stack.push((to, 0));
                        taken.push(e);
                    }
                    Mark::OnPath => {
                        let from = stack
                            .iter()
                            .position(|&(n, _)| n == to)
                            .expect("a node on the path is on the stack");
                        let cycle = taken[from..]
                            .iter()
                            .chain(std::iter::once(&e))
                            .map(|&e| self.edges[e].choice.clone())
                            .collect();
                        return Some((to, cycle));
                    }
                    Mark::Done => {}
                }
            }
        }
        None
    }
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
        bad: Vec<u8>,
        /// When set to `(calls, n)`, the `n`th call of `apply` lands 100
        /// states further on, so one path does not always reach one state.
        flaky: Option<(Cell<u32>, u32)>,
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
            match self.bad.contains(&state.node) {
                true => Err(Bad(state.node)),
                false => Ok(()),
            }
        }
        fn settled(&self, state: &At) -> bool {
            self.settled.contains(&state.node)
        }
    }

    fn table(rows: &[(u8, u8, u32)], settled: &[u8]) -> Table {
        Table {
            rows: rows.to_vec(),
            settled: settled.to_vec(),
            bad: Vec::new(),
            flaky: None,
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
}

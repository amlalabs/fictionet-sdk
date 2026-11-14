//! Budgets and their holders, as they are on this branch: the world's tree
//! of budget nodes (`src/world/budget.rs`, reached through `World`, `Env`
//! and `View`), the flat `Budget` and `Charge` of `fictionet-buf`
//! (`buf/src/budget.rs`), and the charged containers that hold a `Charge`
//! inside (`src/stdlib/layer/charged.rs`). The input is a program of
//! charge, release, grow, shrink, split, absorb, transfer and retire
//! calls on both.
//!
//! The specification is a reference model kept beside the code: each
//! node's limit, parent and count, and each holder's bytes. A call is
//! accepted when the model says the bytes fit, and after every call the
//! code's counts must be the model's. The properties are the plan's
//! (`crm/ideas/step-conversion-plan-fable-20261112.md`, "Proving releases"
//! and "Budgets") and `verification/resources/tla/Resources.tla`:
//!
//! * **Tracks.** After every call the charges the holders own are what
//!   each node counts (`Resources.tla`'s `StoresTrack`).
//! * **Within its limit.** A node never counts more than its limit
//!   (`Resources.tla`'s `BudgetsWithinLimit`).
//! * **A refused charge changes nothing.**
//! * **Empty at the end.** After a node retires nothing is counted for it,
//!   and a charge against it gives nothing back.
//! * **A parent counts at least its children.**
//! * **Storage first.** A charged container's allocation is never more
//!   than its charge.
//!
//! A world's tree is read only through [`View::room`]: the least room of a
//! node and every node above it. The model computes the same quantity, so
//! a node whose count differs from the model's shows at it, or at the
//! nearest node above it with less room. Each proc's node, unlimited and
//! directly under the root, shows the root's count exactly.
//!
//! What the program cannot do on this branch: fork. `World::fork` needs
//! the state and procs to be `fictionet_buf::Fork`, a trait `fictionet`
//! does not re-export and this crate does not depend on, and a
//! `fictionet-buf` `Charge` is a claim on a shared count, which has no
//! fork. The world's `Charge` has no grow or shrink; those calls are on
//! the `fictionet-buf` charges and containers.

use std::task::Poll;

use fictionet::stdlib::layer::{Audit, ChargedBytes, ChargedDeque, ChargedVec, Held};
use fictionet::time::{Instant, ms};
use fictionet::world::{BudgetId, Charge as NodeCharge, Env, ProcId, Step, Turn, World};
use fictionet::{Budget, Charge};

use crate::input::Input;

/// The most calls one input makes, and the most live procs, nodes,
/// budgets and holders. Every loop below is bounded by one of these.
const CALLS: usize = 96;
const PROCS: usize = 10;
const NODES: usize = 24;
const BUDGETS: usize = 3;
const HOLDERS: usize = 12;

// ---------------------------------------------------------------------------
// The world's tree

/// What the harness asks one proc to do in its next step.
enum Order {
    Charge(usize),
    Release(usize),
    Child(usize),
    SpawnIn(BudgetId),
    Retire(BudgetId),
    Give(usize),
    Take,
    Finish,
}

/// What the proc did.
#[derive(Debug)]
enum Outcome {
    Charged(bool),
    Done,
    Child(BudgetId),
    Spawned(ProcId, usize),
}

/// The world's state: one order in flight, its outcome, a charge being
/// handed from one proc to another, and the next proc number.
#[derive(Default)]
struct Mail {
    order: Option<(usize, Order)>,
    out: Option<Outcome>,
    handed: Option<NodeCharge>,
    next: usize,
}

/// A proc that runs the orders addressed to it, one a step, and holds its
/// charges. It is stepped every millisecond.
struct Prog {
    index: usize,
    charges: Vec<Option<NodeCharge>>,
    finish: bool,
}

impl Prog {
    fn new(index: usize) -> Prog {
        Prog {
            index,
            charges: Vec::new(),
            finish: false,
        }
    }
}

impl Step<Mail, Prog> for Prog {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, Mail, Prog>) -> Poll<()> {
        let mine = matches!(&env.state().order, Some((to, _)) if *to == self.index);
        if mine {
            let (_, order) = env.state().order.take().expect("matched above");
            let out = match order {
                Order::Charge(bytes) => {
                    let charge = env.charge(bytes);
                    let charged = charge.is_some();
                    if charged {
                        self.charges.push(charge);
                    }
                    Outcome::Charged(charged)
                }
                Order::Release(at) => {
                    let charge = self.charges[at].take().expect("a charge not given back");
                    env.release(charge);
                    Outcome::Done
                }
                Order::Child(limit) => Outcome::Child(env.child_budget(limit)),
                Order::SpawnIn(node) => {
                    let index = env.state().next;
                    env.state().next += 1;
                    let id = env.spawn_in(node, Prog::new(index));
                    Outcome::Spawned(id, index)
                }
                Order::Retire(node) => {
                    env.retire(node);
                    Outcome::Done
                }
                Order::Give(at) => {
                    env.state().handed = self.charges[at].take();
                    Outcome::Done
                }
                Order::Take => {
                    let charge = env.state().handed.take();
                    self.charges.push(charge);
                    Outcome::Done
                }
                Order::Finish => {
                    self.finish = true;
                    Outcome::Done
                }
            };
            env.state().out = Some(out);
        }
        if self.finish {
            return Poll::Ready(());
        }
        env.wake_at(env.now() + ms(1))
            .expect("a millisecond on is later");
        Poll::Pending
    }
}

/// The model of one node.
struct Node {
    /// The node's id, or `None` for the root, which no call names.
    id: Option<BudgetId>,
    limit: usize,
    used: usize,
    parent: Option<usize>,
    live: bool,
}

/// The model of one proc.
struct Proc {
    index: usize,
    node: usize,
    /// Each charge it holds: the node it was made against and its bytes,
    /// or `None` once given back.
    charges: Vec<Option<(usize, usize)>>,
    live: bool,
}

/// The world, its procs, and the model of its tree.
struct Tree {
    world: World<Mail, Prog>,
    now: Instant,
    nodes: Vec<Node>,
    procs: Vec<Proc>,
}

impl Tree {
    fn new() -> Tree {
        Tree {
            world: World::new(Mail::default()),
            now: Instant::ZERO,
            nodes: vec![Node {
                id: None,
                limit: usize::MAX,
                used: 0,
                parent: None,
                live: true,
            }],
            procs: Vec::new(),
        }
    }

    /// One millisecond of the world: every proc is stepped once.
    fn tick(&mut self) {
        self.now = self.now + ms(1);
        let turned = self.world.step(self.now).expect("the clock moves on");
        assert_eq!(turned, Turn::Settled, "no proc of the model missteps");
    }

    /// Runs `order` in proc `p`'s next step and returns what it did. A
    /// tick with no order follows, in which every proc's step asks for no
    /// charge, so no wait for room outlives the call.
    fn run(&mut self, p: usize, order: Order) -> Outcome {
        let index = self.procs[p].index;
        self.world.state_mut().order = Some((index, order));
        self.tick();
        let out = self
            .world
            .state_mut()
            .out
            .take()
            .expect("the proc ran its order");
        self.tick();
        out
    }

    /// The node of a proc, as the world reports it.
    fn node_of(&self, id: ProcId) -> BudgetId {
        self.world
            .view()
            .procs()
            .find(|p| p.id == id)
            .expect("a proc just made is live")
            .budget
    }

    fn add_node(&mut self, id: BudgetId, limit: usize, parent: usize) -> usize {
        self.nodes.push(Node {
            id: Some(id),
            limit,
            used: 0,
            parent: Some(parent),
            live: true,
        });
        self.nodes.len() - 1
    }

    fn add_proc(&mut self, index: usize, id: ProcId, above: usize) {
        let node = self.node_of(id);
        let node = self.add_node(node, usize::MAX, above);
        self.procs.push(Proc {
            index,
            node,
            charges: Vec::new(),
            live: true,
        });
    }

    /// Whether model node `n` is `above` or under it.
    fn within(&self, mut n: usize, above: usize) -> bool {
        for _ in 0..self.nodes.len() {
            if n == above {
                return true;
            }
            match self.nodes[n].parent {
                Some(p) => n = p,
                None => return false,
            }
        }
        false
    }

    /// The model's room: the least of `limit - used` over the node and
    /// every node above it, or 0 for a retired node.
    fn room(&self, mut n: usize) -> usize {
        if !self.nodes[n].live {
            return 0;
        }
        let mut room = usize::MAX;
        for _ in 0..self.nodes.len() {
            let node = &self.nodes[n];
            room = room.min(node.limit - node.used);
            match node.parent {
                Some(p) => n = p,
                None => break,
            }
        }
        room
    }

    /// Adds `bytes` (or takes them off) at `n` and every node above it.
    fn count(&mut self, mut n: usize, bytes: usize, add: bool) {
        for _ in 0..self.nodes.len() {
            let node = &mut self.nodes[n];
            if add {
                node.used += bytes;
            } else {
                node.used -= bytes;
            }
            match node.parent {
                Some(p) => n = p,
                None => break,
            }
        }
    }

    /// Retires `n` and every node under it, as the model says retiring
    /// does: what `n` held goes back to the nodes above it.
    fn retire(&mut self, n: usize) {
        if !self.nodes[n].live {
            return;
        }
        let used = self.nodes[n].used;
        if let Some(p) = self.nodes[n].parent {
            self.count(p, used, false);
        }
        for m in 0..self.nodes.len() {
            if self.nodes[m].live && self.within(m, n) {
                self.nodes[m].live = false;
            }
        }
        for p in 0..self.procs.len() {
            if self.procs[p].live && !self.nodes[self.procs[p].node].live {
                self.procs[p].live = false;
            }
        }
    }

    /// The model nodes whose rooms the world reports, with their rooms
    /// as the world reports them.
    fn rooms(&self) -> Vec<usize> {
        let view = self.world.view();
        self.nodes
            .iter()
            .map(|n| n.id.map_or(0, |id| view.room(id)))
            .collect()
    }

    /// Every property that holds after every call.
    fn check(&self) {
        let rooms = self.rooms();
        for (n, node) in self.nodes.iter().enumerate() {
            if node.id.is_none() {
                continue;
            }
            if node.live {
                // Within its limit: a node with room past its limit
                // counts more than its limit (`limit - used` wrapped).
                // mutant: src/world/budget.rs:uncount `.checked_sub(bytes)` -> `.checked_add(bytes)`
                // input: seed-1
                assert!(
                    rooms[n] <= node.limit,
                    "a live node counts past its limit: node {n}"
                );
                // A parent counts at least its children: a charge to a
                // child fits only where it fits the parent.
                // mutant: src/world/budget.rs:room `room = room.min(parent.limit - parent.used);` -> `room = room.min(room);`
                // input: seed-1
                if let Some(p) = node.parent
                    && self.nodes[p].id.is_some()
                {
                    assert!(
                        rooms[n] <= rooms[p],
                        "a node has more room than its parent: node {n}"
                    );
                }
            } else {
                // Empty at the end: a retired node counts nothing and has
                // no room.
                // mutant: src/world/budget.rs:retire `self.nodes.remove(node.0);` -> `if node != id { self.nodes.remove(node.0); }`
                // input: seed-1
                assert_eq!(rooms[n], 0, "a retired node has room");
            }
        }
        for (n, node) in self.nodes.iter().enumerate() {
            if node.id.is_some() {
                // Tracks: the room the world reports for each node is the
                // model's, from the charges the procs hold.
                // A charge counts at its node and at every node above it.
                // mutant: src/world/budget.rs:count `node.used += bytes;` -> `node.used += bytes + 1;`
                // mutant: src/world/budget.rs:count `at = node.parent;` -> `at = None;`
                // Retiring a node takes out that node and those under it,
                // and no other.
                // mutant: src/world/budget.rs:retire `let gone = self.under(id);` -> `let gone = self.under(self.parent(id).unwrap_or(id));`
                // input: seed-1
                assert_eq!(rooms[n], self.room(n), "Tracks: node {n}'s room");
            }
        }
    }

    /// One call of the program on the tree.
    fn call(&mut self, input: &mut Input<'_>) {
        let live: Vec<usize> = (0..self.procs.len())
            .filter(|&p| self.procs[p].live)
            .collect();
        let op = input.u8() % 8;
        let pick = usize::from(input.u16());
        let arg = input.u16();
        if live.is_empty() || op == 0 {
            if live.len() < PROCS && self.nodes.len() < NODES {
                let index = self.world.state().next;
                self.world.state_mut().next += 1;
                let id = self.world.spawn(None, Prog::new(index));
                self.tick();
                self.add_proc(index, id, 0);
            }
            return;
        }
        let p = live[pick % live.len()];
        let node = self.procs[p].node;
        match op {
            1 => {
                let bytes = usize::from(arg % 600);
                let before = self.rooms();
                let fits = self.room(node) >= bytes;
                let Outcome::Charged(charged) = self.run(p, Order::Charge(bytes)) else {
                    panic!("a charge order gives a charge outcome");
                };
                if !charged {
                    // A refused charge changes nothing.
                    // mutant: src/world/budget.rs:charge `return None;` -> `self.count(id, 1); return None;`
                    // input: seed-1
                    assert_eq!(self.rooms(), before, "a refused charge changed a count");
                }
                // A charge is made exactly when it fits the node and every
                // node above it; the root never refuses.
                // mutant: src/world/budget.rs:charge `if self.room(id) < bytes {` -> `if self.room(id) <= bytes {`
                // input: seed-1
                assert_eq!(
                    charged, fits,
                    "a charge to a node is made exactly when it fits: {bytes} bytes"
                );
                if charged {
                    self.count(node, bytes, true);
                    self.procs[p].charges.push(Some((node, bytes)));
                }
            }
            2 => {
                let held: Vec<usize> = (0..self.procs[p].charges.len())
                    .filter(|&c| self.procs[p].charges[c].is_some())
                    .collect();
                if held.is_empty() {
                    return;
                }
                let c = held[usize::from(arg) % held.len()];
                let (at, bytes) = self.procs[p].charges[c].take().expect("held");
                let before = self.rooms();
                self.run(p, Order::Release(c));
                if self.nodes[at].live {
                    self.count(at, bytes, false);
                } else {
                    // A charge against a retired node gives nothing back.
                    // mutant: src/world/budget.rs:uncount `return false;` -> `let root = self.nodes.iter().find(|(_, n)| n.parent.is_none()).map(|(r, _)| BudgetId(r)); if let Some(r) = root { return self.uncount(r, bytes); } return false;`
                    // input: seed-2
                    assert_eq!(self.rooms(), before, "a charge to a retired node gave back");
                }
            }
            7 => {
                // A proc hands one of its charges to another, through the
                // world's state: a charge is plain data, and outlives the
                // proc that made it.
                let held: Vec<usize> = (0..self.procs[p].charges.len())
                    .filter(|&c| self.procs[p].charges[c].is_some())
                    .collect();
                let others: Vec<usize> = live.iter().copied().filter(|&q| q != p).collect();
                if held.is_empty() || others.is_empty() {
                    return;
                }
                let c = held[usize::from(arg) % held.len()];
                let q = others[usize::from(arg >> 8) % others.len()];
                let charge = self.procs[p].charges[c].take().expect("held");
                self.run(p, Order::Give(c));
                self.run(q, Order::Take);
                self.procs[q].charges.push(Some(charge));
            }
            3 => {
                if self.nodes.len() >= NODES {
                    return;
                }
                let limit = usize::from(arg % 1200);
                let Outcome::Child(id) = self.run(p, Order::Child(limit)) else {
                    panic!("a child order gives a node");
                };
                // `Env::child_budget` makes the node under the proc's own.
                self.add_node(id, limit, node);
            }
            4 => {
                if live.len() >= PROCS || self.nodes.len() >= NODES {
                    return;
                }
                let into: Vec<usize> = (0..self.nodes.len())
                    .filter(|&n| self.nodes[n].live && self.within(n, node))
                    .collect();
                let at = into[usize::from(arg) % into.len()];
                let id = self.nodes[at].id.expect("a node under a proc has an id");
                let Outcome::Spawned(child, index) = self.run(p, Order::SpawnIn(id)) else {
                    panic!("a spawn order gives a proc");
                };
                self.add_proc(index, child, at);
            }
            5 => {
                // A node under the proc's own that no live proc charges.
                let free: Vec<usize> = (0..self.nodes.len())
                    .filter(|&n| {
                        n != node
                            && self.nodes[n].live
                            && self.within(n, node)
                            && !self.procs.iter().any(|q| q.live && self.within(q.node, n))
                    })
                    .collect();
                if free.is_empty() {
                    return;
                }
                let n = free[usize::from(arg) % free.len()];
                let id = self.nodes[n].id.expect("a node under a proc has an id");
                self.run(p, Order::Retire(id));
                self.retire(n);
            }
            6 => {
                // The proc ends: its children are cancelled and its node
                // retires, with every node under it.
                self.run(p, Order::Finish);
                self.retire(node);
            }
            _ => {}
        }
    }
}

// ---------------------------------------------------------------------------
// The flat budgets of `fictionet-buf` and the charged containers

/// One holder of a charge, and the budget it counts against.
enum Holder {
    /// A plain charge, with the bytes the model says it holds.
    Plain(usize, Charge, usize),
    Vec(usize, ChargedVec<u32>),
    Deque(usize, ChargedDeque<u16>),
    Bytes(usize, ChargedBytes),
}

impl Holder {
    fn budget(&self) -> usize {
        match self {
            Holder::Plain(b, ..)
            | Holder::Vec(b, _)
            | Holder::Deque(b, _)
            | Holder::Bytes(b, _) => *b,
        }
    }

    /// The bytes it holds, as the model says for a plain charge and as
    /// the container's allocation says for a container: its places times
    /// an item's size, or its capacity.
    fn model(&self) -> usize {
        match self {
            Holder::Plain(_, _, bytes) => *bytes,
            Holder::Vec(_, v) => v.places() * size_of::<u32>(),
            Holder::Deque(_, d) => d.places() * size_of::<u16>(),
            Holder::Bytes(_, x) => x.capacity(),
        }
    }

    /// What the holder reports it holds: its charge.
    fn charged(&self) -> usize {
        match self {
            Holder::Plain(_, c, _) => c.bytes(),
            Holder::Vec(_, v) => v.charged(),
            Holder::Deque(_, d) => d.charged(),
            Holder::Bytes(_, x) => x.charged(),
        }
    }

    fn audit(&self, held: &mut Held) {
        match self {
            Holder::Plain(_, c, _) => c.audit(held),
            Holder::Vec(_, v) => v.audit(held),
            Holder::Deque(_, d) => d.audit(held),
            Holder::Bytes(_, x) => x.audit(held),
        }
    }

    /// What a refusal must leave as it was: the charge, and the
    /// container's length and allocation.
    fn shape(&self) -> (usize, usize, usize) {
        match self {
            Holder::Plain(_, c, _) => (c.bytes(), 0, 0),
            Holder::Vec(_, v) => (v.charged(), v.len(), v.places()),
            Holder::Deque(_, d) => (d.charged(), d.len(), d.places()),
            Holder::Bytes(_, x) => (x.charged(), x.len(), x.capacity()),
        }
    }
}

/// The budgets, their holders, and the bytes taken from each with no
/// charge to hold them.
struct Flat {
    budgets: Vec<(Budget, usize)>,
    taken: Vec<usize>,
    holders: Vec<Holder>,
}

impl Flat {
    fn new(input: &mut Input<'_>) -> Flat {
        let budgets: Vec<(Budget, usize)> = (0..BUDGETS)
            .map(|_| {
                let limit = usize::from(input.u16() % 2048);
                (Budget::new(limit), limit)
            })
            .collect();
        Flat {
            taken: vec![0; budgets.len()],
            budgets,
            holders: Vec::new(),
        }
    }

    /// The model's room: the limit less what the holders hold and what
    /// was taken.
    fn room(&self, b: usize) -> usize {
        self.budgets[b].1 - self.model(b)
    }

    /// What budget `b` counts, as the model says: the bytes taken, and
    /// what each holder on it holds.
    fn model(&self, b: usize) -> usize {
        self.taken[b]
            + self
                .holders
                .iter()
                .filter(|h| h.budget() == b)
                .map(Holder::model)
                .sum::<usize>()
    }

    fn counts(&self) -> Vec<usize> {
        self.budgets.iter().map(|(b, _)| b.used()).collect()
    }

    /// Every property that holds after every call.
    fn check(&self) {
        for h in &self.holders {
            // Storage first: a container's allocation is no more than its
            // charge, and the charge no more than the allocation.
            // mutant: src/stdlib/layer/charged.rs:ChargedVec::shrink_to `.shrink_to(self.items.capacity() * size_of::<T>());` -> `.shrink_to(self.items.capacity() * size_of::<T>() / 2);`
            // input: seed-4
            assert_eq!(
                h.charged(),
                h.model(),
                "a holder's charge is its allocation"
            );
        }
        let mut held = Held::new();
        for h in &self.holders {
            h.audit(&mut held);
        }
        for (b, (budget, limit)) in self.budgets.iter().enumerate() {
            // Within its limit.
            // mutant: buf/src/budget.rs:release `self.inner.used.fetch_sub(bytes, Ordering::SeqCst) - bytes` -> `self.inner.used.fetch_add(bytes, Ordering::SeqCst) + bytes`
            // input: seed-3
            assert!(
                budget.used() <= *limit,
                "a budget counts past its limit: budget {b}"
            );
            // Tracks: the budget counts what its holders hold, as the
            // model and the containers' allocations say.
            // mutant: buf/src/budget.rs:shrink_to `self.budget.release(freed);` -> `self.budget.release(freed / 2);`
            // input: seed-3
            assert_eq!(budget.used(), self.model(b), "Tracks: budget {b}'s count");
            // Tracks, as the holders report it in an audit.
            // mutant: buf/src/audit.rs:Charge::audit `held.charge(self);` -> `held.taken(self.budget(), self.bytes() + 1);`
            // input: seed-3
            assert_eq!(
                held.of(budget) + self.taken[b],
                budget.used(),
                "Tracks: budget {b}'s audit"
            );
        }
    }

    /// One call of the program on the flat budgets.
    fn call(&mut self, input: &mut Input<'_>) {
        let b = usize::from(input.u16()) % self.budgets.len();
        let op = input.u8() % 12;
        let amount = usize::from(input.u16() % 700);
        let pick = input.u16();
        let other = usize::from(input.u16());
        let at = (!self.holders.is_empty()).then(|| usize::from(pick) % self.holders.len());
        let before = self.counts();
        let room = self.room(b);
        match op {
            // A plain charge, exact or within a range.
            0 | 1 => {
                if self.holders.len() >= HOLDERS {
                    return;
                }
                let budget = self.budgets[b].0.view();
                let want = if op == 0 {
                    amount..=amount
                } else {
                    amount / 3..=amount
                };
                let charge = if op == 0 {
                    budget.charge(amount)
                } else {
                    budget.charge_within(want.clone())
                };
                if charge.is_none() {
                    // A refused charge changes nothing.
                    // mutant: buf/src/budget.rs:take_with `let refused = self.view.refused.fetch_add(1, Ordering::SeqCst) + 1;` -> `let refused = self.view.refused.fetch_add(1, Ordering::SeqCst) + 1; self.inner.used.fetch_add(1, Ordering::SeqCst);`
                    // input: seed-11
                    assert_eq!(self.counts(), before, "a refused charge changed a count");
                }
                // A charge is made exactly when the start of what it wants
                // fits, and takes as much of it as there is room for.
                // mutant: buf/src/budget.rs:take `(take >= *want.start())` -> `(take > *want.start())`
                // input: seed-3
                assert_eq!(
                    charge.as_ref().map(Charge::bytes),
                    (*want.start() <= room).then(|| (*want.end()).min(room)),
                    "a charge is made exactly when the start of what it wants fits: {want:?} with room {room}"
                );
                if let Some(charge) = charge {
                    let bytes = charge.bytes();
                    self.holders.push(Holder::Plain(b, charge, bytes));
                }
            }
            // A container, empty or with room made first.
            2..=4 => {
                if self.holders.len() >= HOLDERS {
                    return;
                }
                let budget = &self.budgets[b].0;
                let (made, need) = match op {
                    2 => (
                        ChargedVec::with_places(budget, amount / 8, 64).map(|v| Holder::Vec(b, v)),
                        (amount / 8).min(64) * size_of::<u32>(),
                    ),
                    3 => (Some(Holder::Deque(b, ChargedDeque::new(budget, 48))), 0),
                    _ => (
                        ChargedBytes::with_capacity(budget, amount).map(|x| Holder::Bytes(b, x)),
                        amount,
                    ),
                };
                if made.is_none() {
                    // A refused container changes nothing.
                    // mutant: buf/src/budget.rs:take_with `let refused = self.view.refused.fetch_add(1, Ordering::SeqCst) + 1;` -> `let refused = self.view.refused.fetch_add(1, Ordering::SeqCst) + 1; self.inner.used.fetch_add(1, Ordering::SeqCst);`
                    // input: seed-8
                    assert_eq!(self.counts(), before, "a refused container changed a count");
                }
                // A container is made exactly when the room it asks for
                // fits.
                // mutant: src/stdlib/layer/charged.rs:ChargedVec::with_places `let places = places.min(most);` -> `let places = places.min(most).min(8);`
                // input: seed-6
                assert_eq!(
                    made.is_some(),
                    need <= room,
                    "a container of {need} bytes with room {room}"
                );
                if let Some(h) = made {
                    self.holders.push(h);
                }
            }
            // Grow a holder: as a container grows, its old allocation is
            // charged too while what it holds moves to the new one.
            5 => {
                let Some(at) = at else { return };
                let room = self.room(self.holders[at].budget());
                let shape = self.holders[at].shape();
                let (grew, fits) = match &mut self.holders[at] {
                    Holder::Plain(_, c, model) => {
                        let to = *model + amount;
                        let grew = c.grow_to(to);
                        if grew {
                            *model = to;
                        }
                        (grew, amount <= room)
                    }
                    Holder::Vec(_, v) => {
                        let more = amount % 24;
                        let wanted = v.len() + more;
                        let fits = wanted <= 64 && (wanted <= v.places() || wanted * 4 <= room);
                        (v.reserve(more), fits)
                    }
                    Holder::Deque(_, d) => {
                        let wanted = d.len() + 1;
                        let fits = wanted <= 48 && (wanted <= d.places() || wanted * 2 <= room);
                        (d.push_back(pick).is_ok(), fits)
                    }
                    Holder::Bytes(_, x) => {
                        let to = x.capacity() + amount;
                        (x.grow_to(to), amount == 0 || to <= room)
                    }
                };
                if !grew {
                    // A refused growth changes nothing: not its holder,
                    // mutant: src/stdlib/layer/charged.rs:ChargedDeque::reserve `        ) else {` -> `        ) else { self.items.reserve_exact(1);`
                    // input: seed-4
                    assert_eq!(
                        self.holders[at].shape(),
                        shape,
                        "a refused growth changed its holder"
                    );
                    // and not a count.
                    // mutant: buf/src/budget.rs:take_with `let refused = self.view.refused.fetch_add(1, Ordering::SeqCst) + 1;` -> `let refused = self.view.refused.fetch_add(1, Ordering::SeqCst) + 1; self.inner.used.fetch_add(1, Ordering::SeqCst);`
                    // input: seed-9
                    assert_eq!(self.counts(), before, "a refused growth changed a count");
                }
                // A growth is made exactly when the budget has room for
                // it.
                // mutant: src/stdlib/layer/charged.rs:charge_places `size, moving)` -> `size, 0)`
                // input: seed-6
                assert_eq!(
                    grew, fits,
                    "a growth is made exactly when it fits: {amount} with room {room}"
                );
            }
            // Shrink a holder.
            6 => {
                let Some(at) = at else { return };
                match &mut self.holders[at] {
                    Holder::Plain(_, c, model) => {
                        let to = (*model).min(amount);
                        c.shrink_to(to);
                        *model = to;
                    }
                    Holder::Vec(_, v) => {
                        v.pop();
                        v.shrink_to(amount % 16);
                    }
                    Holder::Deque(_, d) => {
                        d.pop_front();
                        d.shrink_to(amount % 16);
                    }
                    Holder::Bytes(_, x) => {
                        let fill = [7u8; 64];
                        let n = x.room().min(amount % 64);
                        x.extend_within(&fill[..n]).expect("within the room");
                        x.truncate(amount % 32);
                        x.trim();
                    }
                }
            }
            // Release: the holder goes, and its charge with it.
            7 => {
                let Some(at) = at else { return };
                drop(self.holders.swap_remove(at));
            }
            // Split a plain charge, or take a container's charge out of it.
            8 => {
                let Some(at) = at else { return };
                if self.holders.len() >= HOLDERS {
                    return;
                }
                if let Holder::Plain(hb, c, model) = &mut self.holders[at] {
                    let hb = *hb;
                    let split = c.split(amount);
                    // A split moves bytes the charge holds, and only those.
                    // mutant: buf/src/budget.rs:split `if bytes > self.now {` -> `if bytes >= self.now {`
                    // input: seed-6
                    assert_eq!(
                        split.is_some(),
                        amount <= *model,
                        "a split moves only bytes the charge holds: {amount}"
                    );
                    if let Some(split) = split {
                        *model -= amount;
                        self.holders.push(Holder::Plain(hb, split, amount));
                    }
                } else if matches!(self.holders[at], Holder::Bytes(..))
                    && let Holder::Bytes(hb, x) = self.holders.swap_remove(at)
                {
                    let capacity = x.capacity();
                    let (bytes, charge) = x.into_parts();
                    drop(bytes);
                    self.holders.push(Holder::Plain(hb, charge, capacity));
                }
            }
            // Absorb one plain charge into another.
            9 => {
                let Some(at) = at else { return };
                let other = other % self.holders.len();
                if other == at {
                    return;
                }
                let (hi, lo) = (at.max(other), at.min(other));
                let taken = self.holders.swap_remove(hi);
                match (&mut self.holders[lo], taken) {
                    (Holder::Plain(ib, ic, im), Holder::Plain(tb, tc, tm)) => {
                        let same = *ib == tb;
                        match ic.absorb(tc) {
                            Ok(()) => {
                                // A charge absorbs only one of its own
                                // budget, whose count then does not change.
                                // mutant: buf/src/budget.rs:absorb `if !self.budget.same(&other.budget) {` -> `if false {`
                                // input: seed-11
                                assert!(same, "a charge absorbed one of another budget");
                                *im += tm;
                            }
                            Err(back) => {
                                // mutant: buf/src/budget.rs:absorb `if !self.budget.same(&other.budget) {` -> `if self.budget.same(&other.budget) {`
                                // input: seed-3
                                assert!(!same, "a charge refused one of its own budget");
                                self.holders.push(Holder::Plain(tb, back, tm));
                            }
                        }
                    }
                    (_, taken) => self.holders.push(taken),
                }
            }
            // Transfer a holder to another budget: charged there first,
            // given back here after, so a refusal changes nothing.
            10 => {
                let Some(at) = at else { return };
                let from = self.holders[at].budget();
                let need = self.holders[at].model();
                let to = self.budgets[b].0.clone();
                let moved = match &mut self.holders[at] {
                    Holder::Plain(hb, c, _) => c.transfer(&to).then(|| *hb = b),
                    Holder::Bytes(hb, x) => x.transfer(&to).then(|| *hb = b),
                    _ => return,
                };
                if moved.is_none() {
                    // A refused transfer changes nothing.
                    // mutant: buf/src/budget.rs:take_with `let refused = self.view.refused.fetch_add(1, Ordering::SeqCst) + 1;` -> `let refused = self.view.refused.fetch_add(1, Ordering::SeqCst) + 1; self.inner.used.fetch_add(1, Ordering::SeqCst);`
                    // input: seed-7
                    assert_eq!(self.counts(), before, "a refused transfer changed a count");
                }
                // A transfer is made exactly when the new budget has room,
                // and always within one budget.
                // mutant: buf/src/budget.rs:transfer `if to.take(self.now..=self.now).is_none() {` -> `if to.take(0..=self.now).is_none() {`
                // input: seed-3
                assert_eq!(
                    moved.is_some(),
                    from == b || need <= room,
                    "a transfer of {need} with room {room}"
                );
            }
            // Bytes taken with no charge, and given back.
            _ => {
                if pick & 1 == 0 {
                    let got = self.budgets[b].0.take(0..=amount);
                    // A take with no charge takes as much as there is
                    // room for, and counts it.
                    // mutant: buf/src/budget.rs:take `let take = (*want.end()).min(room);` -> `let take = (*want.end()).min(room).saturating_sub(1);`
                    // input: seed-10
                    assert_eq!(got, Some(amount.min(room)), "a take of up to {amount}");
                    self.taken[b] += got.unwrap_or(0);
                } else {
                    let back = self.taken[b].min(amount);
                    self.budgets[b].0.release(back);
                    self.taken[b] -= back;
                }
            }
        }
    }

    /// Retires every budget: each holder goes, and the bytes taken are
    /// given back. Each budget then counts nothing.
    fn retire(mut self) {
        self.holders.clear();
        for (b, (budget, _)) in self.budgets.iter().enumerate() {
            budget.release(self.taken[b]);
            // Empty at the end.
            // mutant: buf/src/budget.rs:Charge::drop `self.budget.release(self.now);` -> `self.budget.release(self.now.saturating_sub(1));`
            // input: seed-5
            assert_eq!(
                budget.used(),
                0,
                "a retired budget counts bytes no holder holds: budget {b}"
            );
        }
    }
}

/// Inputs that reach every check.
pub fn seeds() -> Vec<Vec<u8>> {
    // A call on the tree: [0, op, proc (2 bytes), argument (2)].
    let tree = |op: u8, pick: u16, arg: u16| {
        let mut s = vec![0, op];
        s.extend_from_slice(&pick.to_be_bytes());
        s.extend_from_slice(&arg.to_be_bytes());
        s
    };
    // A call on the flat budgets: [1, budget (2), op, amount (2), holder
    // (2), other holder (2)].
    let flat = |b: u16, op: u8, amount: u16, pick: u16| {
        let mut s = vec![1];
        s.extend_from_slice(&b.to_be_bytes());
        s.push(op);
        s.extend_from_slice(&amount.to_be_bytes());
        s.extend_from_slice(&pick.to_be_bytes());
        s.extend_from_slice(&1u16.to_be_bytes());
        s
    };
    let limits = |a: u16, b: u16, c: u16| [a, b, c].iter().flat_map(|l| l.to_be_bytes()).collect();
    let cat = |parts: Vec<Vec<u8>>| parts.concat();
    vec![
        Vec::new(),
        // seed-1: proc A, a node of 500 under it, proc B spawned into it,
        // a node of 1000 under B, charges that fit, one that fills the
        // node exactly and one that does not fit, a release, B ending, and
        // a node of A's retired.
        cat(vec![
            limits(0, 0, 0),
            tree(0, 0, 0),
            tree(3, 0, 500),
            tree(4, 0, 1),
            tree(3, 1, 1000),
            tree(1, 1, 300),
            tree(1, 1, 150),
            tree(1, 1, 50),
            tree(1, 1, 100),
            tree(1, 0, 40),
            tree(2, 1, 0),
            tree(1, 1, 100),
            tree(3, 0, 200),
            tree(6, 1, 0),
            tree(5, 0, 0),
            tree(1, 0, 10),
        ]),
        // seed-2: procs A and C under the root, A holding a charge; a
        // charge of B's (under A) is handed to A, B ends, and A gives the
        // handed charge back after B's node retired.
        cat(vec![
            limits(0, 0, 0),
            tree(0, 0, 0),
            tree(0, 0, 0),
            tree(1, 0, 300),
            tree(3, 0, 400),
            tree(4, 0, 1),
            tree(1, 2, 120),
            tree(7, 2, 0),
            tree(6, 2, 0),
            tree(2, 0, 1),
            tree(1, 0, 5),
        ]),
        // seed-3: plain charges, ranges, growths, shrinks, splits,
        // absorbs, transfers and taken bytes on three budgets.
        cat(vec![
            limits(1000, 600, 300),
            flat(0, 0, 300, 0),
            flat(0, 0, 500, 0),
            flat(0, 1, 600, 0),
            flat(0, 1, 0, 0),
            flat(1, 0, 0, 0),
            flat(1, 5, 200, 0),
            flat(0, 5, 650, 0),
            flat(0, 5, 100, 1),
            flat(0, 6, 50, 0),
            flat(0, 8, 20, 0),
            flat(0, 9, 0, 0),
            flat(2, 10, 0, 0),
            flat(1, 10, 0, 1),
            flat(1, 11, 100, 0),
            flat(1, 11, 30, 1),
            flat(2, 0, 400, 0),
            flat(2, 1, 400, 0),
            flat(0, 7, 0, 0),
        ]),
        // seed-4: containers growing past their room, shrinking, and
        // moving to a smaller allocation.
        cat(vec![
            limits(900, 12, 64),
            flat(0, 2, 80, 0),
            flat(0, 5, 20, 0),
            flat(0, 5, 23, 0),
            flat(0, 6, 3, 0),
            flat(1, 3, 0, 0),
            flat(1, 5, 0, 1),
            flat(1, 5, 0, 1),
            flat(1, 5, 0, 1),
            flat(1, 5, 0, 1),
            flat(1, 5, 0, 1),
            flat(1, 6, 1, 1),
            flat(2, 4, 40, 0),
            flat(2, 5, 30, 2),
            flat(2, 6, 60, 2),
            flat(2, 6, 3, 2),
            flat(0, 4, 100, 0),
            flat(0, 5, 600, 3),
            flat(0, 8, 0, 3),
            flat(2, 0, 700, 0),
        ]),
        // seed-5: charges and containers held to the end.
        cat(vec![
            limits(500, 500, 500),
            flat(0, 0, 100, 0),
            flat(1, 2, 64, 0),
            flat(2, 4, 50, 0),
        ]),
        // seed-6: a vector whose growth fits only without the allocation
        // it moves out of, a vector too large for the room left, and a
        // split of all of a charge.
        cat(vec![
            limits(0, 0, 64),
            flat(2, 2, 40, 0),
            flat(2, 5, 12, 0),
            flat(2, 2, 96, 0),
            flat(2, 0, 30, 0),
            flat(2, 8, 30, 1),
        ]),
        // seed-7: a transfer to a budget without room for it.
        cat(vec![
            limits(100, 50, 0),
            flat(0, 0, 80, 0),
            flat(1, 10, 0, 0),
        ]),
        // seed-8: a container too large for its budget.
        cat(vec![limits(10, 0, 0), flat(0, 4, 50, 0)]),
        // seed-9: a charge that cannot grow.
        cat(vec![
            limits(100, 0, 0),
            flat(0, 0, 60, 0),
            flat(0, 5, 50, 0),
        ]),
        // seed-10: bytes taken with no charge.
        cat(vec![limits(100, 0, 0), flat(0, 11, 30, 0)]),
        // seed-11: a charge too large for its budget, then charges on two
        // budgets, one absorbed into the other.
        cat(vec![
            limits(10, 100, 0),
            flat(0, 0, 50, 0),
            flat(0, 0, 5, 0),
            flat(1, 0, 5, 0),
            flat(0, 9, 0, 0),
        ]),
    ]
}

pub fn run(data: &[u8]) {
    let mut input = Input::new(data);
    let mut flat = Flat::new(&mut input);
    let mut tree = Tree::new();
    for _ in 0..CALLS {
        if input.is_empty() {
            break;
        }
        if input.bool() {
            flat.call(&mut input);
            flat.check();
        } else {
            tree.call(&mut input);
            tree.check();
        }
    }
    flat.retire();
}

//! The real routing combinators, `Chain`, `Switch` and the `Driver`, with
//! tiny scripted layers.
//!
//! [`Routing`] is the stack `Chain<L, Switch<A, B>>` run by a `Driver`,
//! with the explorer as its owner: it sends tokens from below and from
//! above and offers them to the stack, and after each thing it does it
//! runs the stack and offers its output each way to its sinks until they
//! take nothing more. Every byte is a token: the n-th sent from below is
//! `n`, and so is the n-th sent from above. `L` and `B` pass tokens on.
//! `A` is a protocol that may use tokens from below itself, pass tokens
//! either way, and reach its boundary, after which it hands what it holds
//! over to `B` in pieces of any size. The layers do what the explorer lets
//! them: each takes as many tokens as the room it was given, so it answers
//! an offer with `Taken`, `Partial` or `Blocked`, and the explorer may
//! close its input, after which it answers `Closed`. Room is given, and an
//! input closed, only where tokens wait. The owner's sinks take tokens the
//! same way. `A`'s moves are the explorer's orders, carried out at its
//! next advance.
//!
//! What the stack holds between its parts (the chain's slots, the switch's
//! leftovers, the driver's held output) is read through [`Audit`]: each
//! token is visited under a budget of its own, so the visit says how many
//! times the stack holds each token, and in what order and in what pieces.
//! The key is the parts' state, the owner's, the visit, and where each
//! token was last seen, which says which of the stack's places a held token
//! is in.
//!
//! On every state:
//!
//! - **UpConserved** and **DownConserved.** Every token sent is in exactly
//!   one place: the owner's queue, a part, the stack between parts, the
//!   other side's output, used by `A`, or dropped by an input that closed.
//!   The output each side has taken, and what each part holds, is in the
//!   order the tokens were sent.
//! - **HandoverOnce.** `A` hands over at most once.
//! - **RunEnds.** A run of the driver ends because nothing moved. With a
//!   handful of tokens, a run that uses its whole allowance of steps is
//!   going round.
//!
//! The controls are wrong parts that each must break the property they
//! name: a part between the chain and the switch that drops what the
//! switch refuses ([`ChainFlaw::DropsBlocked`]), that keeps the whole of
//! an item the switch took part of ([`ChainFlaw::KeepsWhole`]), or that
//! counts a refusal as progress ([`ChainFlaw::BlockedMoves`]); a switch
//! that lets new input pass the leftovers ([`SwitchFlaw::NewFirst`]), puts
//! a rest behind the other leftovers ([`SwitchFlaw::RestLast`]), drops the
//! handover's commands ([`SwitchFlaw::DropsCommands`]), or keeps running
//! `A` after the handover ([`SwitchFlaw::KeepsFirst`]); and a carrier
//! side that drops the rest it hands the driver back
//! ([`Sends::DropRest`]).
//!
//! [`Urgent`] is the urgent edge: a write completion goes from the lower
//! part through the chain's urgent slot, the upper part and the driver's
//! urgent slot to the owner, while both normal edges hold data the next
//! part refuses until the completion comes. Every completion must be in
//! exactly one place (**UrgentConserved**), and the completion and the data
//! must all arrive (**UrgentProgress**). Parts that hand their completion
//! behind their data are the control: the run stops with the completion
//! stuck behind data that waits for it, a deadlock.

use std::cell::RefCell;
use std::collections::VecDeque;
use std::convert::Infallible;
use std::fmt::Debug;
use std::rc::Rc;
use std::sync::LazyLock;

use fictionet::Seed;
use fictionet::stdlib::layer::{
    Admit, Audit, Budget, Chain, CommandOf, Driver, Env, EventOf, Handoff, Handover, Held, Layer,
    Lower as LowerSide, Port, Side, Successor, Switch, Top, Upper as UpperSide,
};
use fictionet::time::Instant;

use crate::{Model, StateKey};

#[cfg(test)]
mod tests;

/// The most tokens sent each way.
pub const MOST: u8 = 4;

/// The port every part of the routing stack has on both sides.
pub struct Tokens;

/// Tokens from below, in the order they were sent.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Up(Vec<u8>);

/// Tokens from above, in the order they were sent.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Down(Vec<u8>);

impl Port for Tokens {
    type Event = Up;
    type Command = Down;
}

/// A budget for each token, and one for each token that starts a piece,
/// that the stack's [`Audit`] visit reaches the tokens it holds by. No
/// budget here is ever charged: a budget is only a name the visit counts
/// under.
struct Marks {
    up: Vec<Budget>,
    up_first: Vec<Budget>,
    down: Vec<Budget>,
    down_first: Vec<Budget>,
    written: Budget,
}

static MARKS: LazyLock<Marks> = LazyLock::new(|| {
    let names = || (0..MOST).map(|_| Budget::new(0)).collect();
    Marks {
        up: names(),
        up_first: names(),
        down: names(),
        down_first: names(),
        written: Budget::new(0),
    }
});

/// What one budget of the visit stands for.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Mark {
    /// Token `n` from below.
    Up(u8),
    /// Token `n` from below starts a piece.
    UpFirst(u8),
    /// Token `n` from above.
    Down(u8),
    /// Token `n` from above starts a piece.
    DownFirst(u8),
    /// The urgent edge's write completion.
    Written,
}

impl Marks {
    fn of(&self, budget: &Budget) -> Option<Mark> {
        let find = |names: &[Budget], mark: fn(u8) -> Mark| {
            names
                .iter()
                .position(|name| name.same(budget))
                .map(|i| mark(i as u8 + 1))
        };
        if self.written.same(budget) {
            return Some(Mark::Written);
        }
        find(&self.up, Mark::Up)
            .or_else(|| find(&self.up_first, Mark::UpFirst))
            .or_else(|| find(&self.down, Mark::Down))
            .or_else(|| find(&self.down_first, Mark::DownFirst))
    }
}

/// Visits a piece's tokens under their names.
fn visit(tokens: &[u8], names: &[Budget], first: &[Budget], held: &mut Held) {
    for (i, &token) in tokens.iter().enumerate() {
        let at = usize::from(token) - 1;
        held.taken(&names[at], 1);
        if i == 0 {
            held.taken(&first[at], 1);
        }
    }
}

impl Audit for Up {
    fn audit(&self, held: &mut Held) {
        visit(&self.0, &MARKS.up, &MARKS.up_first, held);
    }
}

impl Audit for Down {
    fn audit(&self, held: &mut Held) {
        visit(&self.0, &MARKS.down, &MARKS.down_first, held);
    }
}

/// What a value of the stack holds between its parts, in the order the
/// visit reached it, with how many times.
fn held_by(value: &impl Audit) -> Vec<(Mark, usize)> {
    let mut held = Held::new();
    value.audit(&mut held);
    held.budgets()
        .filter_map(|(budget, n)| MARKS.of(budget).map(|mark| (mark, n)))
        .collect()
}

/// How many times `mark` is in `visit`.
fn times(visit: &[(Mark, usize)], mark: Mark) -> usize {
    visit
        .iter()
        .filter(|(m, _)| *m == mark)
        .map(|(_, n)| n)
        .sum()
}

/// Which scripted part.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Role {
    /// Below the switch.
    L,
    /// The switch's first part.
    A,
    /// The switch's successor.
    B,
}

/// Where a token was last seen.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum Stage {
    /// Not sent yet.
    #[default]
    Unsent,
    /// In the owner's queue.
    Owner,
    /// Taken by a part, which holds it.
    In(Role),
    /// Handed on by a part: in the stack between parts, or in the driver.
    Passed(Role),
    /// Handed over by `A` at its boundary, for `B`.
    Left,
    /// Taken by the owner's sink on the other side.
    Out,
    /// Used by `A` as its own protocol.
    Used,
    /// Refused by an input that closed, and dropped.
    Dropped,
}

/// What a scripted part holds and may do.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct PartState {
    up_in: Vec<u8>,
    up_out: VecDeque<Vec<u8>>,
    down_in: Vec<u8>,
    down_out: VecDeque<Vec<u8>>,
    /// Tokens it takes from below before it refuses.
    room_up: u8,
    /// Tokens it takes from above before it refuses.
    room_down: u8,
    closed_up: bool,
    closed_down: bool,
}

impl PartState {
    /// The tokens from below it holds, in the order it holds them.
    fn up_line(&self) -> impl Iterator<Item = u8> + '_ {
        self.up_out.iter().flatten().chain(&self.up_in).copied()
    }

    fn down_line(&self) -> impl Iterator<Item = u8> + '_ {
        self.down_out.iter().flatten().chain(&self.down_in).copied()
    }
}

/// `tokens` cut into pieces of `size`, the last one shorter if need be.
fn pieces(tokens: &[u8], size: u8) -> Vec<Vec<u8>> {
    tokens
        .chunks(usize::from(size))
        .map(<[u8]>::to_vec)
        .collect()
}

/// What `A` does at its next advance.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Order {
    /// Uses its first token from below as its own protocol.
    Use,
    /// Passes what it holds from below up.
    PassUp,
    /// Passes what it holds from above down.
    PassDown,
    /// Reaches its boundary, to hand over what it holds in pieces of
    /// these sizes.
    Boundary {
        /// The size of the pieces of what it holds from below.
        below: u8,
        /// The size of the pieces of what it holds from above.
        above: u8,
    },
}

/// The scripted parts' state, and what the owner can see of every token.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Shared {
    l: PartState,
    a: PartState,
    b: PartState,
    order: Option<Order>,
    /// `A` reached its boundary, and the sizes of the pieces it hands over.
    boundary: Option<(u8, u8)>,
    /// `B` was made.
    b_live: bool,
    handovers: u8,
    used: Vec<u8>,
    up_dropped: Vec<u8>,
    down_dropped: Vec<u8>,
    up: [Stage; MOST as usize],
    down: [Stage; MOST as usize],
}

impl Shared {
    fn part(&mut self, role: Role) -> &mut PartState {
        match role {
            Role::L => &mut self.l,
            Role::A => &mut self.a,
            Role::B => &mut self.b,
        }
    }

    fn set_up(&mut self, tokens: &[u8], stage: Stage) {
        for &t in tokens {
            self.up[usize::from(t) - 1] = stage;
        }
    }

    fn set_down(&mut self, tokens: &[u8], stage: Stage) {
        for &t in tokens {
            self.down[usize::from(t) - 1] = stage;
        }
    }

    /// Tokens that wait to pass into `gate`: offered to it, or next to be.
    /// Room is given, and an input closed, only where tokens wait, so the
    /// exploration does not multiply room no token is near.
    fn waiting(&self, gate: Gate) -> u8 {
        let (stages, waits): (&[Stage], fn(Stage) -> bool) = match gate {
            Gate::LUp => (&self.up, |s| s == Stage::Owner),
            Gate::AUp => (&self.up, |s| s == Stage::Passed(Role::L)),
            Gate::BUp => (&self.up, |s| {
                matches!(s, Stage::Passed(Role::L) | Stage::Left)
            }),
            Gate::Top => (&self.up, |s| {
                matches!(s, Stage::Passed(Role::A) | Stage::Passed(Role::B))
            }),
            Gate::ADown => (&self.down, |s| s == Stage::Owner),
            Gate::BDown => (&self.down, |s| matches!(s, Stage::Owner | Stage::Left)),
            Gate::LDown => (&self.down, |s| {
                matches!(s, Stage::Passed(Role::A) | Stage::Passed(Role::B))
            }),
            Gate::Bottom => (&self.down, |s| s == Stage::Passed(Role::L)),
        };
        stages.iter().filter(|&&s| waits(s)).count() as u8
    }

    /// `A` runs and may still be told what to do.
    fn a_free(&self) -> bool {
        !self.b_live && self.boundary.is_none()
    }

    /// Commands from the handover wait for `B`: the switch refuses new
    /// ones until `B` has them.
    fn leftovers_above(&self) -> bool {
        self.down.contains(&Stage::Left)
    }
}

/// Answers an offer of `tokens` with the room a part has: what it takes
/// goes to `into`. A closed input drops them all.
fn answer(
    room: &mut u8,
    closed: bool,
    refuses: bool,
    mut tokens: Vec<u8>,
    into: &mut Vec<u8>,
) -> Admit<Vec<u8>> {
    if closed {
        return Admit::Closed(tokens);
    }
    let took = usize::from(*room).min(tokens.len());
    if refuses || took == 0 {
        return Admit::Blocked(tokens);
    }
    *room -= took as u8;
    into.extend(tokens.drain(..took));
    if tokens.is_empty() {
        Admit::Taken
    } else {
        Admit::Partial(tokens)
    }
}

/// The tokens an answer took from `offered`.
fn taken<'a>(offered: &'a [u8], admit: &Admit<Vec<u8>>) -> &'a [u8] {
    match admit {
        Admit::Taken => offered,
        Admit::Partial(rest) => &offered[..offered.len() - rest.len()],
        Admit::Blocked(_) | Admit::Closed(_) => &[],
    }
}

/// A scripted part. What it holds lives in [`Shared`], where the owner
/// reads it; the stack's audit of it finds nothing, since the check counts
/// those tokens there.
pub struct Part {
    role: Role,
    shared: Rc<RefCell<Shared>>,
}

impl Audit for Part {
    fn audit(&self, _: &mut Held) {}
}

/// What `A` negotiated for `B`: the shared state.
pub struct Negotiated(Rc<RefCell<Shared>>);

impl Layer for Part {
    type Lower = Tokens;
    type Upper = Tokens;
    type Report = ();
    type Timer = ();
    type Work = Infallible;
    type Done = ();
    type Error = Infallible;

    fn on_event(&mut self, _: &mut Env<'_, ()>, event: Up) -> Result<Admit<Up>, Infallible> {
        let mut shared = self.shared.borrow_mut();
        let refuses = self.role == Role::A && shared.boundary.is_some();
        let offered = event.0;
        let part = shared.part(self.role);
        let mut into = Vec::new();
        let admit = answer(
            &mut part.room_up,
            part.closed_up,
            refuses,
            offered.clone(),
            &mut into,
        );
        part.up_in.extend(&into);
        shared.set_up(taken(&offered, &admit), Stage::In(self.role));
        if let Admit::Closed(dropped) = &admit {
            shared.set_up(dropped, Stage::Dropped);
            shared.up_dropped.extend(dropped);
        }
        Ok(admit.map(Up))
    }

    fn on_command(
        &mut self,
        _: &mut Env<'_, ()>,
        command: Down,
    ) -> Result<Admit<Down>, Infallible> {
        let mut shared = self.shared.borrow_mut();
        let refuses = self.role == Role::A && shared.boundary.is_some();
        let offered = command.0;
        let part = shared.part(self.role);
        let mut into = Vec::new();
        let admit = answer(
            &mut part.room_down,
            part.closed_down,
            refuses,
            offered.clone(),
            &mut into,
        );
        part.down_in.extend(&into);
        shared.set_down(taken(&offered, &admit), Stage::In(self.role));
        if let Admit::Closed(dropped) = &admit {
            shared.set_down(dropped, Stage::Dropped);
            shared.down_dropped.extend(dropped);
        }
        Ok(admit.map(Down))
    }

    /// `L` and `B` move what they hold on; `A` carries out its order.
    fn advance(&mut self, env: &mut Env<'_, ()>) -> Result<bool, Infallible> {
        let mut shared = self.shared.borrow_mut();
        if self.role != Role::A {
            let part = shared.part(self.role);
            let up = !part.up_in.is_empty();
            if up {
                let piece = std::mem::take(&mut part.up_in);
                part.up_out.push_back(piece);
            }
            let down = !part.down_in.is_empty();
            if down {
                let piece = std::mem::take(&mut part.down_in);
                part.down_out.push_back(piece);
            }
            // What it passes on is input it took.
            if up || down {
                env.took_input();
            }
            return Ok(up || down);
        }
        let Some(order) = shared.order.take() else {
            return Ok(false);
        };
        match order {
            Order::Use => {
                let token = shared.a.up_in.remove(0);
                shared.used.push(token);
                shared.set_up(&[token], Stage::Used);
            }
            Order::PassUp => {
                let piece = std::mem::take(&mut shared.a.up_in);
                shared.a.up_out.push_back(piece);
            }
            Order::PassDown => {
                let piece = std::mem::take(&mut shared.a.down_in);
                shared.a.down_out.push_back(piece);
            }
            Order::Boundary { below, above } => shared.boundary = Some((below, above)),
        }
        // Each order takes input: a token used, a piece passed on, or the
        // input up to the boundary handed over.
        env.took_input();
        Ok(true)
    }

    fn take_command(&mut self, _: &mut Env<'_, ()>) -> Option<Down> {
        let mut shared = self.shared.borrow_mut();
        let piece = shared.part(self.role).down_out.pop_front()?;
        shared.set_down(&piece, Stage::Passed(self.role));
        Some(Down(piece))
    }

    fn take_event(
        &mut self,
        _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<Up> {
        let mut shared = self.shared.borrow_mut();
        let piece = shared.part(self.role).up_out.pop_front()?;
        shared.set_up(&piece, Stage::Passed(self.role));
        Some(Up(piece))
    }
}

impl Handoff for Part {
    type Next = Negotiated;

    /// Once past its boundary with its output taken, `A` hands over what
    /// it holds, in the cuts it chose, and holds nothing more.
    fn handover(&mut self) -> Option<Handover<Negotiated, Tokens, Tokens>> {
        let mut shared = self.shared.borrow_mut();
        let (below, above) = shared.boundary?;
        if !shared.a.up_out.is_empty() || !shared.a.down_out.is_empty() {
            return None;
        }
        let up = std::mem::take(&mut shared.a.up_in);
        let down = std::mem::take(&mut shared.a.down_in);
        shared.set_up(&up, Stage::Left);
        shared.set_down(&down, Stage::Left);
        shared.handovers = shared.handovers.saturating_add(1);
        Some(Handover {
            next: Negotiated(self.shared.clone()),
            below: pieces(&up, below).into_iter().map(Up).collect(),
            above: pieces(&down, above).into_iter().map(Down).collect(),
        })
    }
}

impl Successor<Negotiated> for Part {
    fn succeed(Negotiated(shared): Negotiated) -> Part {
        shared.borrow_mut().b_live = true;
        Part {
            role: Role::B,
            shared,
        }
    }
}

/// A stack the owner runs, made of the scripted parts.
pub trait Stack:
    Layer<Lower = Tokens, Upper = Tokens, Error: Debug, Report: Audit> + Audit
{
    /// The wrong part it has, if any.
    type Flaw: Copy + Debug;

    /// The stack over the parts that share `shared`.
    fn build(shared: &Rc<RefCell<Shared>>, flaw: Self::Flaw) -> Self;
}

fn part(role: Role, shared: &Rc<RefCell<Shared>>) -> Part {
    Part {
        role,
        shared: shared.clone(),
    }
}

/// The real stack: `Chain<L, Switch<A, B>>`.
pub type Real = Chain<Part, Switch<Part, Part>>;

impl Stack for Real {
    type Flaw = ();

    fn build(shared: &Rc<RefCell<Shared>>, (): ()) -> Real {
        Chain::new(part(Role::L, shared), Switch::new(part(Role::A, shared)))
    }
}

/// A wrong part between the chain and what it carries, standing where the
/// chain's `offer` keeps or drops what its upper part hands back.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ChainFlaw {
    /// Drops an event the upper part refused, as `offer` would if it did
    /// not keep a Blocked item: UpConserved.
    DropsBlocked,
    /// Hands the whole event back when the upper part took a prefix, as
    /// `offer` would if it kept the whole of a partly taken item:
    /// UpConserved.
    KeepsWhole,
    /// Counts an event the upper part refused as progress, as `offer`
    /// would if it reported a Blocked answer as a move: the driver's run
    /// never ends, RunEnds.
    BlockedMoves,
}

/// The upper part of a chain, behind a [`ChainFlaw`].
pub struct Lying<U> {
    part: U,
    flaw: ChainFlaw,
    refused: bool,
}

impl<U: Audit> Audit for Lying<U> {
    fn audit(&self, held: &mut Held) {
        self.part.audit(held);
    }
}

impl<U: Layer> Layer for Lying<U>
where
    EventOf<U::Lower>: Clone,
{
    type Lower = U::Lower;
    type Upper = U::Upper;
    type Report = U::Report;
    type Timer = U::Timer;
    type Work = U::Work;
    type Done = U::Done;
    type Error = U::Error;

    fn on_event(
        &mut self,
        env: &mut Env<'_, U::Report, U::Timer>,
        event: EventOf<U::Lower>,
    ) -> Result<Admit<EventOf<U::Lower>>, U::Error> {
        let whole = event.clone();
        let admit = self.part.on_event(env, event)?;
        Ok(match (self.flaw, admit) {
            (ChainFlaw::DropsBlocked, Admit::Blocked(_)) => Admit::Taken,
            (ChainFlaw::KeepsWhole, Admit::Partial(_)) => Admit::Partial(whole),
            (ChainFlaw::BlockedMoves, admit @ Admit::Blocked(_)) => {
                self.refused = true;
                admit
            }
            (_, admit) => admit,
        })
    }

    fn on_command(
        &mut self,
        env: &mut Env<'_, U::Report, U::Timer>,
        command: CommandOf<U::Upper>,
    ) -> Result<Admit<CommandOf<U::Upper>>, U::Error> {
        self.part.on_command(env, command)
    }

    fn advance(&mut self, env: &mut Env<'_, U::Report, U::Timer>) -> Result<bool, U::Error> {
        let moved = self.part.advance(env)?;
        // A chain notes as input taken what its `offer` counts as a move,
        // so the flawed `offer` notes the refusal it counts.
        let refused = std::mem::take(&mut self.refused);
        if refused {
            env.took_input();
        }
        Ok(moved || refused)
    }

    fn on_timer(
        &mut self,
        env: &mut Env<'_, U::Report, U::Timer>,
        timer: U::Timer,
    ) -> Result<(), U::Error> {
        self.part.on_timer(env, timer)
    }

    fn on_done(
        &mut self,
        env: &mut Env<'_, U::Report, U::Timer>,
        done: U::Done,
    ) -> Result<(), U::Error> {
        self.part.on_done(env, done)
    }

    fn take_command(
        &mut self,
        env: &mut Env<'_, U::Report, U::Timer>,
    ) -> Option<CommandOf<U::Lower>> {
        self.part.take_command(env)
    }

    fn take_event(
        &mut self,
        env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<EventOf<U::Upper>> {
        self.part.take_event(env)
    }

    fn take_urgent(
        &mut self,
        env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<EventOf<U::Upper>> {
        self.part.take_urgent(env)
    }

    fn take_work(
        &mut self,
        env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<U::Work> {
        self.part.take_work(env)
    }

    fn is_terminal(&self) -> bool {
        self.part.is_terminal()
    }

    fn depth(&self) -> usize {
        self.part.depth()
    }
}

/// The real chain over a [`Lying`] switch.
pub type ChainControl = Chain<Part, Lying<Switch<Part, Part>>>;

impl Stack for ChainControl {
    type Flaw = ChainFlaw;

    fn build(shared: &Rc<RefCell<Shared>>, flaw: ChainFlaw) -> ChainControl {
        let switch = Switch::new(part(Role::A, shared));
        Chain::new(
            part(Role::L, shared),
            Lying {
                part: switch,
                flaw,
                refused: false,
            },
        )
    }
}

/// A wrong switch: [`Switch`] as written, with one statement changed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SwitchFlaw {
    /// Lets new input from below pass the leftovers: UpConserved.
    NewFirst,
    /// Puts the rest of a leftover `B` took part of behind the other
    /// leftovers: UpConserved.
    RestLast,
    /// Drops the commands the handover gave it: DownConserved.
    DropsCommands,
    /// Keeps running `A` after the handover: HandoverOnce.
    KeepsFirst,
}

enum Phase<A, B> {
    First(A),
    Then(B),
}

/// A switch with a [`SwitchFlaw`]. It has no timers or work to keep
/// apart, since the parts here have none.
pub struct WrongSwitch<A: Handoff, B> {
    phase: Phase<A, B>,
    below: VecDeque<EventOf<A::Lower>>,
    above: VecDeque<CommandOf<A::Upper>>,
    flaw: SwitchFlaw,
}

impl<A, B> Audit for WrongSwitch<A, B>
where
    A: Handoff + Audit,
    B: Audit,
    EventOf<A::Lower>: Audit,
    CommandOf<A::Upper>: Audit,
{
    fn audit(&self, held: &mut Held) {
        match &self.phase {
            Phase::First(a) => a.audit(held),
            Phase::Then(b) => b.audit(held),
        }
        self.below.audit(held);
        self.above.audit(held);
    }
}

impl<A, B> WrongSwitch<A, B>
where
    A: Handoff,
    B: Successor<A::Next, Lower = A::Lower, Upper = A::Upper>,
{
    /// Offers the first of `queue` to `B` and keeps what it hands back.
    fn feed<T>(queue: &mut VecDeque<T>, admit: Admit<T>, rest_last: bool) -> bool {
        match admit {
            Admit::Taken | Admit::Closed(_) => true,
            Admit::Partial(rest) if rest_last => {
                queue.push_back(rest);
                true
            }
            Admit::Partial(rest) => {
                queue.push_front(rest);
                true
            }
            Admit::Blocked(item) => {
                queue.push_front(item);
                false
            }
        }
    }
}

impl<A, B> Layer for WrongSwitch<A, B>
where
    A: Handoff,
    B: Successor<A::Next, Lower = A::Lower, Upper = A::Upper>,
{
    type Lower = A::Lower;
    type Upper = A::Upper;
    type Report = Side<A::Report, B::Report>;
    type Timer = Side<A::Timer, B::Timer>;
    type Work = Side<A::Work, B::Work>;
    type Done = Side<A::Done, B::Done>;
    type Error = Side<A::Error, B::Error>;

    fn on_event(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
        event: EventOf<A::Lower>,
    ) -> Result<Admit<EventOf<A::Lower>>, Self::Error> {
        let new_first = self.flaw == SwitchFlaw::NewFirst;
        match &mut self.phase {
            Phase::First(a) => env
                .scoped(a, Side::Lower, LowerSide, |a, env| a.on_event(env, event))
                .map_err(Side::Lower),
            Phase::Then(_) if !self.below.is_empty() && !new_first => Ok(Admit::Blocked(event)),
            Phase::Then(b) => env
                .scoped(b, Side::Upper, UpperSide, |b, env| b.on_event(env, event))
                .map_err(Side::Upper),
        }
    }

    fn on_command(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
        command: CommandOf<A::Upper>,
    ) -> Result<Admit<CommandOf<A::Upper>>, Self::Error> {
        match &mut self.phase {
            Phase::First(a) => env
                .scoped(a, Side::Lower, LowerSide, |a, env| {
                    a.on_command(env, command)
                })
                .map_err(Side::Lower),
            Phase::Then(_) if !self.above.is_empty() => Ok(Admit::Blocked(command)),
            Phase::Then(b) => env
                .scoped(b, Side::Upper, UpperSide, |b, env| {
                    b.on_command(env, command)
                })
                .map_err(Side::Upper),
        }
    }

    fn advance(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
    ) -> Result<bool, Self::Error> {
        let rest_last = self.flaw == SwitchFlaw::RestLast;
        match &mut self.phase {
            Phase::First(a) => {
                let moved = env
                    .scoped(a, Side::Lower, LowerSide, |a, env| a.advance(env))
                    .map_err(Side::Lower)?;
                let Some(handover) = a.handover() else {
                    return Ok(moved);
                };
                // What `A` handed over is input the switch took, as the real
                // switch notes it.
                env.took_input();
                self.below.extend(handover.below);
                if self.flaw != SwitchFlaw::DropsCommands {
                    self.above.extend(handover.above);
                }
                if self.flaw != SwitchFlaw::KeepsFirst {
                    self.phase = Phase::Then(B::succeed(handover.next));
                }
                Ok(true)
            }
            Phase::Then(b) => {
                let mut moved = env
                    .scoped(b, Side::Upper, UpperSide, |b, env| b.advance(env))
                    .map_err(Side::Upper)?;
                if let Some(event) = self.below.pop_front() {
                    let admit = env
                        .scoped(b, Side::Upper, UpperSide, |b, env| b.on_event(env, event))
                        .map_err(Side::Upper)?;
                    if Self::feed(&mut self.below, admit, rest_last) {
                        env.took_input();
                        moved = true;
                    }
                }
                if let Some(command) = self.above.pop_front() {
                    let admit = env
                        .scoped(b, Side::Upper, UpperSide, |b, env| {
                            b.on_command(env, command)
                        })
                        .map_err(Side::Upper)?;
                    if Self::feed(&mut self.above, admit, rest_last) {
                        env.took_input();
                        moved = true;
                    }
                }
                Ok(moved)
            }
        }
    }

    fn take_command(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
    ) -> Option<CommandOf<A::Lower>> {
        match &mut self.phase {
            Phase::First(a) => env.scoped(a, Side::Lower, LowerSide, |a, env| a.take_command(env)),
            Phase::Then(b) => env.scoped(b, Side::Upper, UpperSide, |b, env| b.take_command(env)),
        }
    }

    fn take_event(
        &mut self,
        env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<EventOf<A::Upper>> {
        match &mut self.phase {
            Phase::First(a) => env.scoped(a, Side::Lower, LowerSide, |a, env| a.take_event(env)),
            Phase::Then(b) => env.scoped(b, Side::Upper, UpperSide, |b, env| b.take_event(env)),
        }
    }
}

/// The real chain over a [`WrongSwitch`].
pub type SwitchControl = Chain<Part, WrongSwitch<Part, Part>>;

impl Stack for SwitchControl {
    type Flaw = SwitchFlaw;

    fn build(shared: &Rc<RefCell<Shared>>, flaw: SwitchFlaw) -> SwitchControl {
        Chain::new(
            part(Role::L, shared),
            WrongSwitch {
                phase: Phase::First(part(Role::A, shared)),
                below: VecDeque::new(),
                above: VecDeque::new(),
                flaw,
            },
        )
    }
}

/// What the carrier side does with a rest it hands the driver back.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sends {
    /// Hands it back, and the driver keeps it.
    Keep,
    /// A wrong part between the driver and the owner's sinks that says
    /// `Taken` for a rest and drops it, as the driver's `send` would if it
    /// did not keep the rest: UpConserved.
    DropRest,
}

/// Where a part or a sink takes tokens in.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Gate {
    /// `L`, from below.
    LUp,
    /// `L`, from above.
    LDown,
    /// `A`, from below.
    AUp,
    /// `A`, from above.
    ADown,
    /// `B`, from below.
    BUp,
    /// `B`, from above.
    BDown,
    /// The owner's sink above the stack.
    Top,
    /// The owner's sink below the stack.
    Bottom,
}

impl Gate {
    const ALL: [Gate; 8] = [
        Gate::LUp,
        Gate::LDown,
        Gate::AUp,
        Gate::ADown,
        Gate::BUp,
        Gate::BDown,
        Gate::Top,
        Gate::Bottom,
    ];
}

/// One thing the owner, or a part, may do.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Choice {
    /// The peer below sends its next `n` tokens as one piece.
    SendUp(u8),
    /// The application above sends its next `n` tokens as one piece.
    SendDown(u8),
    /// The owner offers the first piece of its queue from below
    /// (`Driver::deliver`).
    Deliver,
    /// The owner offers the first piece of its queue from above
    /// (`Driver::command`).
    Command,
    /// This many more tokens of room at a gate, given at once.
    Room(Gate, u8),
    /// The input at a gate closes.
    Close(Gate),
    /// `A` is told what to do at its next advance.
    Order(Order),
}

/// A sink of the owner's.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Sink {
    took: Vec<u8>,
    room: u8,
    closed: bool,
}

impl Sink {
    fn offer(&mut self, tokens: Vec<u8>) -> Admit<Vec<u8>> {
        let mut into = Vec::new();
        let admit = answer(&mut self.room, self.closed, false, tokens, &mut into);
        self.took.extend(into);
        admit
    }
}

/// The owner's own state.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Owner {
    next_up: u8,
    next_down: u8,
    up_queue: VecDeque<Vec<u8>>,
    down_queue: VecDeque<Vec<u8>>,
    top: Sink,
    bottom: Sink,
    /// A run used its whole allowance.
    spun: bool,
}

/// The routing stack `S` and its owner, with `up` tokens from below and
/// `down` from above.
pub struct Routing<S: Stack> {
    /// Tokens the peer below sends, at most [`MOST`].
    pub up: u8,
    /// Tokens the application above sends, at most [`MOST`].
    pub down: u8,
    /// The stack's wrong part, if any.
    pub flaw: S::Flaw,
    /// What the carrier side does with a rest.
    pub sends: Sends,
}

impl Routing<Real> {
    /// The real stack, with nothing wrong.
    pub fn real(up: u8, down: u8) -> Routing<Real> {
        Routing {
            up,
            down,
            flaw: (),
            sends: Sends::Keep,
        }
    }
}

/// The stack and its owner between two choices.
pub struct Routed<S: Layer> {
    world: fictionet::stdlib::layer::LayerWorld,
    driver: Driver<S>,
    shared: Rc<RefCell<Shared>>,
    owner: Owner,
}

/// What a state of the routing stack means.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    world: fictionet::stdlib::layer::LayerWorld,
    owner: Owner,
    shared: Shared,
    held: Vec<(Mark, usize)>,
}

impl<S: Stack> StateKey for Routed<S> {
    type Key = Key;
    /// The stack has no timers: nothing here moves time.
    type Clock = ();

    fn key(&self) -> Key {
        Key {
            world: fictionet_buf::Fork::fork(&self.world),
            owner: self.owner.clone(),
            shared: self.shared.borrow().clone(),
            held: held_by(&self.driver),
        }
    }

    fn clock(&self) {}
}

/// A property of the routing stack.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Property {
    /// See the module.
    UpConserved,
    /// See the module.
    DownConserved,
    /// See the module.
    HandoverOnce,
    /// See the module.
    RunEnds,
}

/// Why a state of the routing stack is wrong.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Broken {
    /// A token sent from below is in `places` places, not one.
    UpCount {
        /// The token.
        token: u8,
        /// How many places hold it.
        places: usize,
    },
    /// Tokens from below out of the order they were sent in: what the
    /// sink above took, or what a part holds.
    UpOrder(Vec<u8>),
    /// A token sent from above is in `places` places, not one.
    DownCount {
        /// The token.
        token: u8,
        /// How many places hold it.
        places: usize,
    },
    /// Tokens from above out of the order they were sent in.
    DownOrder(Vec<u8>),
    /// `A` handed over this many times.
    Handovers(u8),
    /// A run used its whole allowance.
    Spun,
}

impl Broken {
    /// The property it breaks.
    pub fn property(&self) -> Property {
        match self {
            Broken::UpCount { .. } | Broken::UpOrder(_) => Property::UpConserved,
            Broken::DownCount { .. } | Broken::DownOrder(_) => Property::DownConserved,
            Broken::Handovers(_) => Property::HandoverOnce,
            Broken::Spun => Property::RunEnds,
        }
    }
}

fn increasing(tokens: &[u8]) -> bool {
    tokens.windows(2).all(|w| w[0] < w[1])
}

impl<S: Stack> Routing<S> {
    /// How much more room `gate` may be given: its part is there and takes
    /// input, and as many tokens wait at it as its room and this.
    fn room_left(&self, shared: &Shared, owner: &Owner, gate: Gate) -> u8 {
        let room = match gate {
            Gate::LUp => shared.l.room_up,
            Gate::LDown => shared.l.room_down,
            Gate::AUp if shared.a_free() => shared.a.room_up,
            Gate::ADown if shared.a_free() => shared.a.room_down,
            Gate::BUp if shared.b_live => shared.b.room_up,
            Gate::BDown if shared.b_live => shared.b.room_down,
            Gate::Top => owner.top.room,
            Gate::Bottom => owner.bottom.room,
            Gate::AUp | Gate::ADown | Gate::BUp | Gate::BDown => return 0,
        };
        shared.waiting(gate).saturating_sub(room)
    }

    /// Whether the input at `gate` may close: it is open, `A` never
    /// closes, and tokens wait at it.
    fn may_close(&self, shared: &Shared, owner: &Owner, gate: Gate) -> bool {
        let closed = match gate {
            Gate::LUp => shared.l.closed_up,
            Gate::LDown => shared.l.closed_down,
            Gate::BUp if shared.b_live => shared.b.closed_up,
            Gate::BDown if shared.b_live => shared.b.closed_down,
            Gate::Top => owner.top.closed,
            Gate::Bottom => owner.bottom.closed,
            Gate::AUp | Gate::ADown | Gate::BUp | Gate::BDown => return false,
        };
        !closed && shared.waiting(gate) > 0
    }
}

impl<S: Stack> Routing<S> {
    /// What the owner does after each choice: runs the stack
    /// (`Driver::run`) and offers its output to the sinks below and above
    /// (`Driver::send_below`, `Driver::send_above`), until the sinks take
    /// nothing more. A run that uses its whole allowance stops it.
    fn drive(&self, state: &mut Routed<S>) {
        let Routed {
            world,
            driver,
            shared,
            owner,
        } = state;
        loop {
            world
                .enter(driver.now(), |room| driver.run(room))
                .expect("the parts never fail");
            if driver.exhausted() {
                owner.spun = true;
                return;
            }
            let below = world.enter(driver.now(), |room| {
                driver.send_below(room, |Down(piece)| {
                    let admit = owner.bottom.offer(piece.clone());
                    let mut shared = shared.borrow_mut();
                    shared.set_down(taken(&piece, &admit), Stage::Out);
                    if let Admit::Closed(dropped) = &admit {
                        shared.set_down(dropped, Stage::Dropped);
                        shared.down_dropped.extend(dropped);
                    }
                    admit.map(Down)
                })
            });
            let sends = self.sends;
            let above = world.enter(driver.now(), |room| {
                driver.send_above(room, |Up(piece)| {
                    let admit = owner.top.offer(piece.clone());
                    let mut shared = shared.borrow_mut();
                    shared.set_up(taken(&piece, &admit), Stage::Out);
                    if let Admit::Closed(dropped) = &admit {
                        shared.set_up(dropped, Stage::Dropped);
                        shared.up_dropped.extend(dropped);
                    }
                    match (sends, admit) {
                        (Sends::DropRest, Admit::Partial(_)) => Admit::Taken,
                        (_, admit) => admit.map(Up),
                    }
                })
            });
            if !below && !above {
                return;
            }
        }
    }
}

/// What the owner keeps of the first piece of its queue after `admit`.
fn keep_rest(queue: &mut VecDeque<Vec<u8>>, admit: Admit<Vec<u8>>) {
    match admit {
        Admit::Taken | Admit::Closed(_) => {}
        Admit::Partial(rest) | Admit::Blocked(rest) => queue.push_front(rest),
    }
}

impl<S: Stack> Model for Routing<S> {
    type State = Routed<S>;
    type Choice = Choice;
    type Violation = Broken;

    fn start(&self) -> Routed<S> {
        assert!(self.up <= MOST && self.down <= MOST);
        let shared = Rc::new(RefCell::new(Shared::default()));
        let driver = Driver::new(
            S::build(&shared, self.flaw),
            fictionet::Stream::new(Seed::from_u64(0)),
            Budget::unlimited(),
            Instant::ZERO,
        );
        Routed {
            world: fictionet::stdlib::layer::LayerWorld::new(1 << 20),
            driver,
            shared,
            owner: Owner {
                next_up: 1,
                next_down: 1,
                ..Owner::default()
            },
        }
    }

    fn choices(&self, state: &Routed<S>, out: &mut Vec<Choice>) {
        let shared = state.shared.borrow();
        let owner = &state.owner;
        for n in 1..=(self.up + 1).saturating_sub(owner.next_up) {
            out.push(Choice::SendUp(n));
        }
        for n in 1..=(self.down + 1).saturating_sub(owner.next_down) {
            out.push(Choice::SendDown(n));
        }
        if !owner.up_queue.is_empty() && (shared.l.closed_up || shared.l.room_up > 0) {
            out.push(Choice::Deliver);
        }
        // A command goes through the switch to `A`, or to `B` once the
        // leftover commands are in.
        let takes = if shared.b_live {
            !shared.leftovers_above() && (shared.b.closed_down || shared.b.room_down > 0)
        } else {
            shared.a_free() && shared.a.room_down > 0
        };
        if !owner.down_queue.is_empty() && takes {
            out.push(Choice::Command);
        }
        for gate in Gate::ALL {
            for more in 1..=self.room_left(&shared, owner, gate) {
                out.push(Choice::Room(gate, more));
            }
            if self.may_close(&shared, owner, gate) {
                out.push(Choice::Close(gate));
            }
        }
        if shared.a_free() && shared.order.is_none() {
            if !shared.a.up_in.is_empty() {
                out.extend([Choice::Order(Order::Use), Choice::Order(Order::PassUp)]);
            }
            if !shared.a.down_in.is_empty() {
                out.push(Choice::Order(Order::PassDown));
            }
            // Every size up to the whole: a piece for each token, the
            // first ones in pairs, or one piece.
            let sizes = |held: usize| 1..=(held.max(1) as u8);
            for below in sizes(shared.a.up_in.len()) {
                for above in sizes(shared.a.down_in.len()) {
                    out.push(Choice::Order(Order::Boundary { below, above }));
                }
            }
        }
    }

    fn apply(&self, state: &mut Routed<S>, choice: Choice) {
        let Routed {
            world,
            driver,
            shared,
            owner,
        } = state;
        match choice {
            Choice::SendUp(n) => {
                let piece: Vec<u8> = (owner.next_up..owner.next_up + n).collect();
                shared.borrow_mut().set_up(&piece, Stage::Owner);
                owner.up_queue.push_back(piece);
                owner.next_up += n;
            }
            Choice::SendDown(n) => {
                let piece: Vec<u8> = (owner.next_down..owner.next_down + n).collect();
                shared.borrow_mut().set_down(&piece, Stage::Owner);
                owner.down_queue.push_back(piece);
                owner.next_down += n;
            }
            Choice::Deliver => {
                let piece = owner.up_queue.pop_front().expect("offered with a piece");
                let admit = world
                    .enter(driver.now(), |room| driver.deliver(room, Up(piece)))
                    .expect("the parts never fail");
                keep_rest(&mut owner.up_queue, admit.map(|up| up.0));
            }
            Choice::Command => {
                let piece = owner.down_queue.pop_front().expect("offered with a piece");
                let admit = world
                    .enter(driver.now(), |room| driver.command(room, Down(piece)))
                    .expect("the parts never fail");
                keep_rest(&mut owner.down_queue, admit.map(|down| down.0));
            }
            Choice::Room(gate, more) => {
                let mut shared = shared.borrow_mut();
                let room = match gate {
                    Gate::LUp => &mut shared.l.room_up,
                    Gate::LDown => &mut shared.l.room_down,
                    Gate::AUp => &mut shared.a.room_up,
                    Gate::ADown => &mut shared.a.room_down,
                    Gate::BUp => &mut shared.b.room_up,
                    Gate::BDown => &mut shared.b.room_down,
                    Gate::Top => &mut owner.top.room,
                    Gate::Bottom => &mut owner.bottom.room,
                };
                *room += more;
            }
            Choice::Close(gate) => {
                let mut shared = shared.borrow_mut();
                let closed = match gate {
                    Gate::LUp => &mut shared.l.closed_up,
                    Gate::LDown => &mut shared.l.closed_down,
                    Gate::BUp => &mut shared.b.closed_up,
                    Gate::BDown => &mut shared.b.closed_down,
                    Gate::Top => &mut owner.top.closed,
                    Gate::Bottom => &mut owner.bottom.closed,
                    Gate::AUp | Gate::ADown => unreachable!("A never closes"),
                };
                *closed = true;
            }
            Choice::Order(order) => shared.borrow_mut().order = Some(order),
        }
        self.drive(state);
    }

    fn check(&self, state: &Routed<S>) -> Result<(), Broken> {
        let shared = state.shared.borrow();
        let owner = &state.owner;
        if shared.handovers > 1 {
            return Err(Broken::Handovers(shared.handovers));
        }
        let held = held_by(&state.driver);
        let parts = [&shared.l, &shared.a, &shared.b];
        // How many times `token` is among `seen`, the places the owner and
        // the parts show, and in the stack between parts.
        let places = |token: u8, seen: Vec<u8>, mark: Mark| {
            seen.iter().filter(|&&t| t == token).count() + times(&held, mark)
        };
        for token in 1..owner.next_up {
            let seen = (owner.up_queue.iter().flatten().copied())
                .chain(parts.iter().flat_map(|p| p.up_line()))
                .chain(owner.top.took.iter().copied())
                .chain(shared.used.iter().copied())
                .chain(shared.up_dropped.iter().copied())
                .collect();
            match places(token, seen, Mark::Up(token)) {
                1 => {}
                places => return Err(Broken::UpCount { token, places }),
            }
        }
        for token in 1..owner.next_down {
            let seen = (owner.down_queue.iter().flatten().copied())
                .chain(parts.iter().flat_map(|p| p.down_line()))
                .chain(owner.bottom.took.iter().copied())
                .chain(shared.down_dropped.iter().copied())
                .collect();
            match places(token, seen, Mark::Down(token)) {
                1 => {}
                places => return Err(Broken::DownCount { token, places }),
            }
        }
        let up_lines = parts.iter().map(|p| p.up_line().collect::<Vec<_>>());
        for line in std::iter::once(owner.top.took.clone()).chain(up_lines) {
            if !increasing(&line) {
                return Err(Broken::UpOrder(line));
            }
        }
        let down_lines = parts.iter().map(|p| p.down_line().collect::<Vec<_>>());
        for line in std::iter::once(owner.bottom.took.clone()).chain(down_lines) {
            if !increasing(&line) {
                return Err(Broken::DownOrder(line));
            }
        }
        // Last: a run that goes round is often how a token out of place
        // shows, and that is the finding then.
        if owner.spun {
            return Err(Broken::Spun);
        }
        Ok(())
    }

    /// Every state is a fine place to stop: the owner may always stop
    /// sending. What must hold of a run is checked on each state.
    fn settled(&self, _: &Routed<S>) -> bool {
        true
    }
}

/// How the parts of the urgent edge hand their write completion on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Completion {
    /// Past refused data, through `take_urgent`.
    Bypass,
    /// Behind their data, through `take_event`: the control.
    Behind,
}

/// The urgent edge's port: data, and a write completion that may pass
/// data the receiver refused.
pub struct Completions;

/// What travels up the urgent edge.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Flow {
    /// The data item numbered so.
    Data(u8),
    /// The write completion.
    Written,
}

impl Port for Completions {
    type Event = Flow;
    type Command = Infallible;

    fn urgent(event: &Flow) -> bool {
        matches!(event, Flow::Written)
    }
}

impl Audit for Flow {
    fn audit(&self, held: &mut Held) {
        match self {
            Flow::Data(n) => visit(&[*n], &MARKS.up, &MARKS.up_first, held),
            Flow::Written => held.taken(&MARKS.written, 1),
        }
    }
}

/// The data item the lower part sends.
const LOWER_DATA: u8 = 1;
/// The data item the upper part sends.
const UPPER_DATA: u8 = 2;

/// What the two parts of the urgent edge and the owner hold.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Edge {
    /// The lower part's data, until handed up.
    lower_data: bool,
    /// The write completed: the lower part holds the completion, until
    /// handed up.
    lower_written: bool,
    /// The completion may still come.
    pending: bool,
    /// The upper part saw the completion.
    upper_saw: bool,
    /// The upper part holds the completion for above.
    upper_written: bool,
    /// What the upper part holds for above, in order.
    upper_data: VecDeque<u8>,
    /// What the owner took, in order.
    top: Vec<Flow>,
    /// Something changed since the stack last ran and sent.
    stale: bool,
}

/// The lower part of the urgent edge.
pub struct Lower {
    edge: Rc<RefCell<Edge>>,
    completion: Completion,
}

/// The upper part of the urgent edge.
pub struct Upper {
    edge: Rc<RefCell<Edge>>,
    completion: Completion,
}

impl Audit for Lower {
    fn audit(&self, _: &mut Held) {}
}

impl Audit for Upper {
    fn audit(&self, _: &mut Held) {}
}

impl Layer for Lower {
    type Lower = Top;
    type Upper = Completions;
    type Report = ();
    type Timer = ();
    type Work = Infallible;
    type Done = ();
    type Error = Infallible;

    fn on_event(
        &mut self,
        _: &mut Env<'_, ()>,
        event: Infallible,
    ) -> Result<Admit<Infallible>, Infallible> {
        match event {}
    }

    fn on_command(
        &mut self,
        _: &mut Env<'_, ()>,
        command: Infallible,
    ) -> Result<Admit<Infallible>, Infallible> {
        match command {}
    }

    fn take_command(&mut self, _: &mut Env<'_, ()>) -> Option<Infallible> {
        None
    }

    fn take_event(
        &mut self,
        env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<Flow> {
        let mut edge = self.edge.borrow_mut();
        if std::mem::take(&mut edge.lower_data) {
            return Some(Flow::Data(LOWER_DATA));
        }
        (self.completion == Completion::Behind && std::mem::take(&mut edge.lower_written))
            .then_some(Flow::Written)
    }

    fn take_urgent(
        &mut self,
        _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<Flow> {
        let mut edge = self.edge.borrow_mut();
        (self.completion == Completion::Bypass && std::mem::take(&mut edge.lower_written))
            .then_some(Flow::Written)
    }
}

impl Layer for Upper {
    type Lower = Completions;
    type Upper = Completions;
    type Report = ();
    type Timer = ();
    type Work = Infallible;
    type Done = ();
    type Error = Infallible;

    /// Takes data only once it has seen the completion, which it passes
    /// up as its own.
    fn on_event(&mut self, _: &mut Env<'_, ()>, event: Flow) -> Result<Admit<Flow>, Infallible> {
        let mut edge = self.edge.borrow_mut();
        Ok(match event {
            Flow::Written => {
                edge.upper_saw = true;
                edge.upper_written = true;
                Admit::Taken
            }
            Flow::Data(n) if edge.upper_saw => {
                edge.upper_data.push_back(n);
                Admit::Taken
            }
            data @ Flow::Data(_) => Admit::Blocked(data),
        })
    }

    fn on_command(
        &mut self,
        _: &mut Env<'_, ()>,
        command: Infallible,
    ) -> Result<Admit<Infallible>, Infallible> {
        match command {}
    }

    fn take_command(&mut self, _: &mut Env<'_, ()>) -> Option<Infallible> {
        None
    }

    fn take_event(
        &mut self,
        env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<Flow> {
        let mut edge = self.edge.borrow_mut();
        if let Some(n) = edge.upper_data.pop_front() {
            return Some(Flow::Data(n));
        }
        (self.completion == Completion::Behind && std::mem::take(&mut edge.upper_written))
            .then_some(Flow::Written)
    }

    fn take_urgent(
        &mut self,
        _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<Flow> {
        let mut edge = self.edge.borrow_mut();
        (self.completion == Completion::Bypass && std::mem::take(&mut edge.upper_written))
            .then_some(Flow::Written)
    }
}

/// The urgent edge: `Chain<Lower, Upper>` run by a `Driver`, whose owner
/// takes data above only once it has the completion. The lower part has a
/// data item for the upper part from the start, and the upper part one
/// for the owner; the write completes when the explorer says.
pub struct Urgent {
    /// How the parts hand the completion on.
    pub completion: Completion,
}

/// The urgent edge between two choices.
pub struct UrgentState {
    world: fictionet::stdlib::layer::LayerWorld,
    driver: Driver<Chain<Lower, Upper>>,
    edge: Rc<RefCell<Edge>>,
}

/// What a state of the urgent edge means.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct UrgentKey {
    world: fictionet::stdlib::layer::LayerWorld,
    edge: Edge,
    held: Vec<(Mark, usize)>,
}

impl StateKey for UrgentState {
    type Key = UrgentKey;
    /// No timers here either.
    type Clock = ();

    fn key(&self) -> UrgentKey {
        UrgentKey {
            world: fictionet_buf::Fork::fork(&self.world),
            edge: self.edge.borrow().clone(),
            held: held_by(&self.driver),
        }
    }

    fn clock(&self) {}
}

/// One thing the urgent edge's environment may do.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UrgentChoice {
    /// The write below completes.
    Complete,
    /// The owner runs the stack and offers its output above.
    Drive,
}

/// A property of the urgent edge.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UrgentProperty {
    /// See the module.
    UrgentConserved,
    /// See the module.
    UrgentProgress,
}

/// Why a state of the urgent edge is wrong.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UrgentBroken {
    /// The completion is in this many places once it came.
    Completions(usize),
}

impl UrgentBroken {
    /// The property it breaks.
    pub fn property(&self) -> UrgentProperty {
        match self {
            UrgentBroken::Completions(_) => UrgentProperty::UrgentConserved,
        }
    }
}

impl UrgentState {
    /// Whether the owner has the completion and both data items.
    fn arrived(&self) -> bool {
        let edge = self.edge.borrow();
        [
            Flow::Written,
            Flow::Data(UPPER_DATA),
            Flow::Data(LOWER_DATA),
        ]
        .iter()
        .all(|flow| edge.top.contains(flow))
    }

    /// The liveness property this state still waits on, if any.
    pub fn pending(&self) -> Option<UrgentProperty> {
        (!self.arrived()).then_some(UrgentProperty::UrgentProgress)
    }
}

impl Model for Urgent {
    type State = UrgentState;
    type Choice = UrgentChoice;
    type Violation = UrgentBroken;

    fn start(&self) -> UrgentState {
        let edge = Rc::new(RefCell::new(Edge {
            lower_data: true,
            pending: true,
            upper_data: VecDeque::from([UPPER_DATA]),
            stale: true,
            ..Edge::default()
        }));
        let stack = Chain::new(
            Lower {
                edge: edge.clone(),
                completion: self.completion,
            },
            Upper {
                edge: edge.clone(),
                completion: self.completion,
            },
        );
        UrgentState {
            world: fictionet::stdlib::layer::LayerWorld::new(1 << 20),
            driver: Driver::new(
                stack,
                fictionet::Stream::new(Seed::from_u64(0)),
                Budget::unlimited(),
                Instant::ZERO,
            ),
            edge,
        }
    }

    fn choices(&self, state: &UrgentState, out: &mut Vec<UrgentChoice>) {
        let edge = state.edge.borrow();
        if edge.pending {
            out.push(UrgentChoice::Complete);
        }
        if edge.stale {
            out.push(UrgentChoice::Drive);
        }
    }

    fn apply(&self, state: &mut UrgentState, choice: UrgentChoice) {
        match choice {
            UrgentChoice::Complete => {
                let mut edge = state.edge.borrow_mut();
                edge.pending = false;
                edge.lower_written = true;
                edge.stale = true;
            }
            UrgentChoice::Drive => {
                state
                    .world
                    .enter(state.driver.now(), |room| state.driver.run(room))
                    .expect("the parts never fail");
                let edge = &state.edge;
                // The owner takes data only once it has the completion.
                let moved = state.world.enter(state.driver.now(), |room| {
                    state.driver.send_above(room, |flow| {
                        let mut edge = edge.borrow_mut();
                        if flow != Flow::Written && !edge.top.contains(&Flow::Written) {
                            return Admit::Blocked(flow);
                        }
                        edge.top.push(flow);
                        Admit::Taken
                    })
                });
                state.edge.borrow_mut().stale = moved;
            }
        }
    }

    fn check(&self, state: &UrgentState) -> Result<(), UrgentBroken> {
        let edge = state.edge.borrow();
        let places = usize::from(edge.lower_written)
            + usize::from(edge.upper_written)
            + edge.top.iter().filter(|f| **f == Flow::Written).count()
            + times(&held_by(&state.driver), Mark::Written);
        let expected = usize::from(!edge.pending);
        if places == expected {
            Ok(())
        } else {
            Err(UrgentBroken::Completions(places))
        }
    }

    /// Settled once everything has arrived: a state with nothing left to
    /// do before then is a deadlock.
    fn settled(&self, state: &UrgentState) -> bool {
        state.arrived()
    }
}

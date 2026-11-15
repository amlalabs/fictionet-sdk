//! What the explorations are built from: a lent kind that needs no
//! memory, one small machine, the walk over every choice, and the two
//! worlds the combinators are put in.

use std::collections::VecDeque;
use std::fmt::Debug;

use fictionet_core::{
    AccountId, Cx, Each, Either, Fork, Gave, Gives, Held, In, Input, Keys, Machine, Mem, Never,
    Next, NextOf, Out, Output, Over, Path, Rise, Side, Takes, Then, Time, Told,
};

/// A fact. Its value says which fact it is.
pub type Note = u16;

/// Some bytes of the giver's line: `len` of them, the first at `from`. A
/// byte is known by its place, so the worlds need no memory to tell
/// whether one was lost, repeated or moved.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Fork)]
pub struct Span {
    pub from: u32,
    pub len: u32,
}

impl Held for Span {
    const LENT: bool = true;

    fn hand(&self, _mem: &mut Mem<'_>, _to: AccountId) -> bool {
        true
    }
}

/// Bytes in order, lent: the taker says how many it used and the rest
/// stays with the giver.
pub mod lend {
    use super::{Rise, Span};

    pub type Up<F> = Rise<Span, F>;
    pub type Down = Span;
}

/// A machine with one lent line on each side.
pub trait Lent:
    Machine<
        FromBelow = lend::Up<Note>,
        ToBelow = lend::Down,
        FromAbove = lend::Down,
        ToAbove = lend::Up<Note>,
        LowerKey = Never,
        UpperKey = Never,
        Fact = Note,
    >
{
}

impl<M> Lent for M where
    M: Machine<
            FromBelow = lend::Up<Note>,
            ToBelow = lend::Down,
            FromAbove = lend::Down,
            ToAbove = lend::Up<Note>,
            LowerKey = Never,
            UpperKey = Never,
            Fact = Note,
        >
{
}

/// A machine with one lent line for each key on each side.
pub trait LentByKey:
    Machine<
        FromBelow = Told<u8, lend::Up<Note>>,
        ToBelow = Told<u8, lend::Down>,
        FromAbove = Told<u8, lend::Down>,
        ToAbove = Told<u8, lend::Up<Note>>,
        LowerKey = u8,
        UpperKey = u8,
        Fact = Note,
    >
{
}

impl<M> LentByKey for M where
    M: Machine<
            FromBelow = Told<u8, lend::Up<Note>>,
            ToBelow = Told<u8, lend::Down>,
            FromAbove = Told<u8, lend::Down>,
            ToAbove = Told<u8, lend::Up<Note>>,
            LowerKey = u8,
            UpperKey = u8,
            Fact = Note,
        >
{
}

fn count(used: usize) -> u32 {
    u32::try_from(used).unwrap_or(u32::MAX)
}

/// A pipe: it takes bytes from below and lends them on above, in order,
/// with each fact where it arrived among them. A command from above it
/// keeps, or passes on down.
#[derive(Clone, Debug, Default, Fork)]
pub struct Pipe {
    /// The bytes it can hold.
    pub cap: u32,
    /// The most it uses of one lend.
    pub sip: u32,
    /// It asks for the time this long after it last took bytes.
    pub delay: Option<u64>,
    /// With a number: it uses that many bytes, passes none of them up, and
    /// is then finished.
    pub head: Option<u32>,
    /// True when commands go on down. False when it keeps them.
    pub passes: bool,
    /// A fault, for the controls: facts go up ahead of the bytes that
    /// arrived before them.
    pub facts_first: bool,
    started: bool,
    base: u32,
    taken: u32,
    passed: u32,
    facts: VecDeque<(u32, Note)>,
    down: u32,
    sent_down: u32,
    wake: Option<Time>,
    /// True when it was lent bytes that did not follow the last it used.
    pub gap: bool,
    /// The command bytes it kept.
    pub commands: u32,
    /// The time it last said it wants.
    pub said: Option<Time>,
    /// The inputs it was given from below and from above.
    pub inputs: u32,
}

impl Pipe {
    /// A pipe that holds up to four bytes and uses all it can of a lend.
    pub fn new() -> Self {
        Pipe {
            cap: 4,
            sip: u32::MAX,
            ..Pipe::default()
        }
    }

    pub fn cap(mut self, cap: u32) -> Self {
        self.cap = cap;
        self
    }

    pub fn sip(mut self, sip: u32) -> Self {
        self.sip = sip;
        self
    }

    pub fn delay(mut self, delay: u64) -> Self {
        self.delay = Some(delay);
        self
    }

    pub fn head(mut self, bytes: u32) -> Self {
        self.head = Some(bytes);
        self
    }

    pub fn passes(mut self) -> Self {
        self.passes = true;
        self
    }

    pub fn facts_first(mut self) -> Self {
        self.facts_first = true;
        self
    }

    /// True when it holds bytes it has not passed up.
    pub fn holds(&self) -> bool {
        self.taken > self.passed
    }

    /// The bytes it can still take.
    pub fn room(&self) -> u32 {
        match self.head {
            Some(left) => left,
            None => self.cap.saturating_sub(self.taken - self.passed),
        }
    }

    fn fact_due(&self) -> bool {
        self.facts
            .front()
            .is_some_and(|&(at, _)| at <= self.passed || self.facts_first)
    }

    fn next(&self) -> NextOf<Self> {
        Next {
            at: self.wake,
            more: false,
            done: self.head == Some(0) && self.facts.is_empty(),
            below: Side {
                takes: if self.room() > 0 {
                    Takes::Next
                } else {
                    Takes::Nothing
                },
                gives: if self.down > 0 {
                    Gives::Item
                } else {
                    Gives::Nothing
                },
            },
            above: Side {
                takes: Takes::Next,
                gives: if self.fact_due() {
                    Gives::Fact
                } else if self.taken > self.passed {
                    Gives::Item
                } else {
                    Gives::Nothing
                },
            },
        }
    }
}

impl Machine for Pipe {
    type FromBelow = lend::Up<Note>;
    type ToBelow = lend::Down;
    type FromAbove = lend::Down;
    type ToAbove = lend::Up<Note>;
    type LowerKey = Never;
    type UpperKey = Never;
    type Fact = Note;

    fn step(&mut self, _mem: &mut Mem<'_>, cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        let mut used = 0;
        match input {
            Input::Below(Rise::Item(span)) => {
                self.inputs += 1;
                if !self.started {
                    self.started = true;
                    self.base = span.from.wrapping_sub(self.taken);
                }
                if span.from != self.base.wrapping_add(self.taken) {
                    self.gap = true;
                }
                used = span.len.min(self.sip).min(self.room());
                self.taken += used;
                if let Some(left) = &mut self.head {
                    *left -= used;
                    self.passed += used;
                }
                if used > 0
                    && let Some(delay) = self.delay
                {
                    self.wake = Some(Time(cx.now.0.saturating_add(delay)));
                }
            }
            Input::Below(Rise::Fact(note)) => {
                self.inputs += 1;
                self.facts.push_back((self.taken, note));
            }
            Input::Above(span) => {
                self.inputs += 1;
                used = span.len;
                if self.passes {
                    self.down += used;
                } else {
                    self.commands += used;
                }
            }
            Input::Time => {
                if self.wake.is_some_and(|at| at <= cx.now) {
                    self.wake = None;
                }
            }
            Input::Retry => {}
            Input::PullUp(_) => {
                if self.fact_due() {
                    if let Some((_, note)) = self.facts.pop_front() {
                        gave = Gave::Up(Rise::Fact(note));
                    }
                } else {
                    let end = self
                        .facts
                        .front()
                        .map_or(self.taken, |&(at, _)| at.min(self.taken));
                    if end > self.passed {
                        gave = Gave::Up(Rise::Item(Span {
                            from: self.base.wrapping_add(self.passed),
                            len: end - self.passed,
                        }));
                    }
                }
            }
            Input::UsedAbove(used) => {
                self.passed += count(used).min(self.taken - self.passed);
            }
            Input::PullDown(_) => {
                if self.down > 0 {
                    gave = Gave::Down(Span {
                        from: self.sent_down,
                        len: self.down,
                    });
                }
            }
            Input::UsedBelow(used) => {
                let used = count(used).min(self.down);
                self.down -= used;
                self.sent_down += used;
            }
        }
        let next = self.next();
        self.said = next.at;
        Output {
            gave,
            used: used as usize,
            next,
        }
    }
}

/// The pipes inside a machine that are running now, lowest first. For a
/// table of children, the pipes of the child of `key`.
pub trait Look {
    fn pipes<'a>(&'a self, key: u8, out: &mut Vec<&'a Pipe>);
}

impl Look for Pipe {
    fn pipes<'a>(&'a self, _key: u8, out: &mut Vec<&'a Pipe>) {
        out.push(self);
    }
}

impl<U: Machine + Look, L: Machine + Look> Look for Over<U, L> {
    fn pipes<'a>(&'a self, key: u8, out: &mut Vec<&'a Pipe>) {
        self.lower.pipes(key, out);
        self.upper.pipes(key, out);
    }
}

impl<A: Look, B: Look, C> Look for Either<A, B, C> {
    fn pipes<'a>(&'a self, key: u8, out: &mut Vec<&'a Pipe>) {
        match self {
            Either::A(a) => a.pipes(key, out),
            Either::B(b) => b.pipes(key, out),
            Either::Open(_) => {}
        }
    }
}

impl<A: Look, B: Look> Look for Then<A, B> {
    fn pipes<'a>(&'a self, key: u8, out: &mut Vec<&'a Pipe>) {
        if self.handed() {
            self.second.pipes(key, out);
        } else {
            self.first.pipes(key, out);
        }
    }
}

impl<M, C: Machine + Look> Look for Each<u8, Keys<M>, C> {
    fn pipes<'a>(&'a self, key: u8, out: &mut Vec<&'a Pipe>) {
        if let Some(child) = self.get(&key) {
            child.pipes(key, out);
        }
    }
}

/// One fault, put at the edge of a real combinator: it is given the
/// combinator and each input, and steps the one with the other its own
/// wrong way.
pub trait Twist<R: Machine>: Clone {
    fn step(&mut self, root: &mut R, mem: &mut Mem<'_>, cx: &mut Cx, input: In<R>) -> Out<R>;
}

/// A real combinator with one fault at its edge: a control.
pub struct Bent<R, T> {
    pub root: R,
    pub twist: T,
}

impl<R: Fork, T: Clone> Fork for Bent<R, T> {
    fn fork(&self) -> Self {
        Bent {
            root: self.root.fork(),
            twist: self.twist.clone(),
        }
    }
}

impl<R: Machine, T: Twist<R>> Machine for Bent<R, T> {
    type FromBelow = R::FromBelow;
    type ToBelow = R::ToBelow;
    type FromAbove = R::FromAbove;
    type ToAbove = R::ToAbove;
    type LowerKey = R::LowerKey;
    type UpperKey = R::UpperKey;
    type Fact = R::Fact;

    fn step(&mut self, mem: &mut Mem<'_>, cx: &mut Cx, input: In<Self>) -> Out<Self> {
        self.twist.step(&mut self.root, mem, cx, input)
    }
}

impl<R: Look, T> Look for Bent<R, T> {
    fn pipes<'a>(&'a self, key: u8, out: &mut Vec<&'a Pipe>) {
        self.root.pipes(key, out);
    }
}

/// The property a state broke.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Broke {
    /// A child with room and something waiting for it was not served,
    /// and the combinator did not ask to run again.
    Stalled,
    /// A command did not reach the machine it was for.
    Unreached,
    /// A child did more than one turn of work in one turn.
    Overrun,
    /// Work was left over and the combinator did not say so.
    Unsaid,
    /// The time reported is not the earliest a part wants.
    Late,
    /// Something reached the top out of its place.
    Disorder,
    /// Something that was taken never reached the top.
    Lost,
    /// The world never came to rest.
    Restless,
}

/// Something that can be walked: a state, the choices its environment
/// has in it, and what must hold of it.
pub trait World: Sized {
    type Choice: Copy + Debug;
    fn choices(&self, out: &mut Vec<Self::Choice>);
    fn apply(&mut self, choice: Self::Choice);
    fn copy(&self) -> Self;
    fn broke(&self) -> Option<Broke>;
    /// True in a state that shows the walk reached what the property is
    /// about. A walk that never sees one checked nothing.
    fn witness(&self) -> bool;
}

/// What a walk that found nothing wrong went through.
#[derive(Clone, Copy, Debug, Default)]
pub struct Walked {
    /// The states checked.
    pub states: u64,
    /// Of them, the states that were witnesses.
    pub witnesses: u64,
}

/// A state that broke a property, and the choices that lead to it.
#[derive(Debug)]
pub struct Found<C> {
    pub broke: Broke,
    pub path: Vec<C>,
}

/// Walks every sequence of choices from `start` up to `depth` long and
/// checks every state on the way. Returns what it went through, or the
/// first state that broke a property.
pub fn explore<W: World>(start: &W, depth: usize) -> Result<Walked, Found<W::Choice>> {
    let mut walked = Walked::default();
    let mut path = Vec::new();
    walk(start, depth, &mut path, &mut walked)?;
    Ok(walked)
}

fn walk<W: World>(
    world: &W,
    depth: usize,
    path: &mut Vec<W::Choice>,
    walked: &mut Walked,
) -> Result<(), Found<W::Choice>> {
    walked.states += 1;
    if world.witness() {
        walked.witnesses += 1;
    }
    if let Some(broke) = world.broke() {
        return Err(Found {
            broke,
            path: path.clone(),
        });
    }
    if depth == 0 {
        return Ok(());
    }
    let mut choices = Vec::new();
    world.choices(&mut choices);
    for choice in choices {
        let mut after = world.copy();
        after.apply(choice);
        path.push(choice);
        walk(&after, depth - 1, path, walked)?;
        path.pop();
    }
    Ok(())
}

/// One thing that went in below or came out on top.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Seen {
    /// The byte at this place of the line.
    Byte(u32),
    Fact(Note),
}

/// What the top must see of what went in below: the bytes from
/// `from_byte` on and the facts from the `from_fact`th on, in the order
/// they went in.
pub fn owed(sent: &[Seen], from_byte: u32, from_fact: usize) -> Vec<Seen> {
    let mut facts = 0;
    sent.iter()
        .copied()
        .filter(|one| match one {
            Seen::Byte(at) => *at >= from_byte,
            Seen::Fact(_) => {
                facts += 1;
                facts > from_fact
            }
        })
        .collect()
}

/// Checks that what the top saw is the start of what it is owed. When
/// `whole`, that it is all of it.
pub fn in_place(owed: &[Seen], seen: &[Seen], whole: bool) -> Option<Broke> {
    for (at, got) in seen.iter().enumerate() {
        match (owed.get(at), got) {
            (Some(due), got) if due == got => {}
            (Some(Seen::Byte(_)), Seen::Byte(_)) | (Some(Seen::Fact(_)), Seen::Fact(_))
                if owed.get(at + 1..).is_some_and(|rest| rest.contains(got)) =>
            {
                return Some(Broke::Lost);
            }
            _ => return Some(Broke::Disorder),
        }
    }
    (whole && seen.len() < owed.len()).then_some(Broke::Lost)
}

/// The settings of a world: how much its environment may do.
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    /// The bytes written below in one choice.
    pub write: u32,
    /// The bytes written below in all, on each line.
    pub bytes: u32,
    /// The facts told below in all, on each line.
    pub facts: u16,
    /// The ways a fact can read: its value is its number times four plus
    /// one of these.
    pub fact_kinds: u16,
    /// The command bytes given from above in all, on each line.
    pub commands: u32,
    /// Whether the top takes what each line has for it.
    pub takes: [bool; 2],
    /// True when the top may use a single byte of what it is lent.
    pub sips: bool,
}

impl Limits {
    pub const NONE: Limits = Limits {
        write: 2,
        bytes: 0,
        facts: 0,
        fact_kinds: 1,
        commands: 0,
        takes: [true, true],
        sips: false,
    };
}

/// The steps a world takes before it is called restless.
const PATIENCE: u32 = 10_000;

/// What a world's environment may do next.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Choice {
    /// Write more bytes at the end of a line below.
    Write(usize),
    /// Tell a fact at the end of a line below. The number is how it reads.
    Fact(usize, u16),
    /// Pull one thing from the top of a line and use all of it.
    Take(usize),
    /// Pull one thing from the top of a line and use one byte of it.
    Sip(usize),
    /// Give one command byte from above to a line.
    Command(usize),
    /// Let the clock reach the time the root asked for.
    Wait,
    /// Step the root that asked to run again.
    Turn,
}

/// One line of bytes and facts below, and what came of it on top.
#[derive(Clone, Debug, Default)]
pub struct Line {
    queue: VecDeque<Rise<u32, Note>>,
    /// The bytes written.
    pub wrote: u32,
    /// The bytes the root used.
    pub given: u32,
    facts: u16,
    /// What the root took from below, in order.
    pub sent: Vec<Seen>,
    /// What came out on top, in order.
    pub seen: Vec<Seen>,
    /// The command bytes not yet taken.
    pub orders: u32,
    /// The command bytes taken.
    pub commanded: u32,
    /// The inputs the line's machines were given in the last turn.
    pub units: u32,
    told: bool,
    order_told: bool,
    ready: bool,
}

impl Line {
    /// True when bytes are waiting to be lent.
    pub fn waits(&self) -> bool {
        matches!(self.queue.front(), Some(Rise::Item(_)))
    }

    fn write(&mut self, bytes: u32) {
        self.queue.push_back(Rise::Item(bytes));
        self.wrote += bytes;
    }

    fn tell(&mut self, kind: u16) {
        self.queue.push_back(Rise::Fact(self.facts * 4 + kind));
        self.facts += 1;
    }

    /// Counts `used` bytes of the lend at the front as taken by the root.
    fn lent(&mut self, used: u32) {
        let Some(Rise::Item(len)) = self.queue.front_mut() else {
            return;
        };
        let used = used.min(*len);
        *len -= used;
        if *len == 0 {
            self.queue.pop_front();
        }
        self.sent
            .extend((self.given..self.given + used).map(Seen::Byte));
        self.given += used;
    }

    fn saw(&mut self, span: Span, most: u32) -> usize {
        let used = span.len.min(most);
        self.seen
            .extend((span.from..span.from + used).map(Seen::Byte));
        used as usize
    }

    fn choices(&self, at: usize, limits: &Limits, out: &mut Vec<Choice>) {
        if self.wrote < limits.bytes {
            out.push(Choice::Write(at));
        }
        if self.facts < limits.facts {
            out.extend((0..limits.fact_kinds).map(|kind| Choice::Fact(at, kind)));
        }
        if self.commanded + self.orders < limits.commands {
            out.push(Choice::Command(at));
        }
    }
}

fn clock<K, L>(next: &Next<K, L>, now: Time, out: &mut Vec<Choice>) {
    if next.due(now) {
        out.push(Choice::Turn);
    } else if next.at.is_some() {
        out.push(Choice::Wait);
    }
}

/// A machine with a lent side below and a lent side above, and the
/// environment on both: a line of bytes and facts below that it lends
/// from as the machine takes, and a top that pulls.
pub struct OneLine<R: Machine> {
    pub root: R,
    mem: Mem<'static>,
    /// What the root last said.
    pub next: NextOf<R>,
    pub now: Time,
    turn: u64,
    pub line: Line,
    pub restless: bool,
    pub limits: Limits,
    pub check: fn(&Self) -> Option<Broke>,
    pub witness: fn(&Self) -> bool,
}

impl<R> OneLine<R>
where
    R: Lent + Fork + Look,
{
    pub fn new(
        root: R,
        limits: Limits,
        check: fn(&Self) -> Option<Broke>,
        witness: fn(&Self) -> bool,
    ) -> Self {
        let mut world = OneLine {
            root,
            mem: Mem::heap(1 << 20),
            next: Next::START,
            now: Time(0),
            turn: 0,
            line: Line::default(),
            restless: false,
            limits,
            check,
            witness,
        };
        world.step(Input::Time);
        world
    }

    fn step(&mut self, input: In<R>) -> Out<R> {
        let mut cx = Cx {
            now: self.now,
            account: self.mem.root(),
            path: Path::new(),
            to: Path::new(),
            work: u32::MAX,
            turn: self.turn,
        };
        let out = self.root.step(&mut self.mem, &mut cx, input);
        self.next = out.next;
        out
    }

    /// The pipes running in the root, lowest first.
    pub fn pipes(&self) -> Vec<&Pipe> {
        let mut out = Vec::new();
        self.root.pipes(0, &mut out);
        out
    }

    /// Does what the machine below the root would do unasked: tells each
    /// fact when it is at the front of the line, lends the bytes at the
    /// front while the root takes, and takes what the root sends down.
    fn serve(&mut self) {
        for _ in 0..PATIENCE {
            if self.next.below.gives != Gives::Nothing
                && let Gave::Down(span) = self.step(Input::PullDown(None)).gave
            {
                self.step(Input::UsedBelow(span.len as usize));
                continue;
            }
            match self.line.queue.front().copied() {
                Some(Rise::Fact(note)) => {
                    self.line.queue.pop_front();
                    self.line.sent.push(Seen::Fact(note));
                    self.step(Input::Below(Rise::Fact(note)));
                }
                Some(Rise::Item(len)) if self.next.below.takes != Takes::Nothing => {
                    let from = self.line.given;
                    let used = count(self.step(Input::Below(Rise::Item(Span { from, len }))).used);
                    self.line.lent(used);
                    if used == 0 {
                        return;
                    }
                }
                _ => return,
            }
        }
        self.restless = true;
    }

    fn take(&mut self, most: u32) {
        match self.step(Input::PullUp(None)).gave {
            Gave::Up(Rise::Item(span)) => {
                let used = self.line.saw(span, most);
                self.step(Input::UsedAbove(used));
            }
            Gave::Up(Rise::Fact(note)) => {
                self.line.seen.push(Seen::Fact(note));
                self.step(Input::UsedAbove(0));
            }
            _ => {}
        }
    }

    /// The world after its top has taken everything it can get and every
    /// time the root asked for has come.
    pub fn at_rest(&self) -> Self {
        let mut world = self.copy();
        for _ in 0..PATIENCE {
            let choice = if world.next.above.gives != Gives::Nothing {
                Choice::Take(0)
            } else if world.next.due(world.now) {
                Choice::Turn
            } else if world.next.at.is_some() {
                Choice::Wait
            } else {
                return world;
            };
            world.apply(choice);
        }
        world.restless = true;
        world
    }
}

impl<R> World for OneLine<R>
where
    R: Lent + Fork + Look,
{
    type Choice = Choice;

    fn choices(&self, out: &mut Vec<Choice>) {
        self.line.choices(0, &self.limits, out);
        out.retain(|choice| {
            !matches!(choice, Choice::Command(_)) || self.next.above.takes != Takes::Nothing
        });
        if self.limits.takes[0] && self.next.above.gives != Gives::Nothing {
            out.push(Choice::Take(0));
            if self.limits.sips {
                out.push(Choice::Sip(0));
            }
        }
        clock(&self.next, self.now, out);
    }

    fn apply(&mut self, choice: Choice) {
        self.turn += 1;
        match choice {
            Choice::Write(_) => self.line.write(self.limits.write),
            Choice::Fact(_, kind) => self.line.tell(kind),
            Choice::Take(_) => self.take(u32::MAX),
            Choice::Sip(_) => self.take(1),
            Choice::Command(_) => {
                let from = self.line.commanded;
                let used = count(self.step(Input::Above(Span { from, len: 1 })).used);
                self.line.commanded += used.min(1);
            }
            Choice::Wait => {
                if let Some(at) = self.next.at {
                    self.now = self.now.max(at);
                }
                self.step(Input::Time);
            }
            Choice::Turn => {
                self.step(Input::Time);
            }
        }
        self.serve();
    }

    fn copy(&self) -> Self {
        OneLine {
            root: self.root.fork(),
            mem: self.mem.fork(),
            next: self.next,
            now: self.now,
            turn: self.turn,
            line: self.line.clone(),
            restless: self.restless,
            limits: self.limits,
            check: self.check,
            witness: self.witness,
        }
    }

    fn broke(&self) -> Option<Broke> {
        if self.restless {
            return Some(Broke::Restless);
        }
        (self.check)(self)
    }

    fn witness(&self) -> bool {
        (self.witness)(self)
    }
}

/// The keys of the two lines of a keyed world.
pub const KEYS: [u8; 2] = [1, 2];

fn line_of(key: u8) -> Option<usize> {
    KEYS.iter().position(|&one| one == key)
}

/// A machine with a keyed lent side below and a keyed lent side above,
/// and the environment on both. Below, a line for each key: the
/// environment says once that a line has something, lends from it when
/// the root pulls it by name, and says when it is dry. Above, a top that
/// hears which keys are ready and pulls them by name.
pub struct TwoLines<R: Machine> {
    pub root: R,
    mem: Mem<'static>,
    /// What the root last said.
    pub next: NextOf<R>,
    pub now: Time,
    turn: u64,
    pub lines: [Line; 2],
    pub restless: bool,
    pub limits: Limits,
    pub check: fn(&Self) -> Option<Broke>,
    pub witness: fn(&Self) -> bool,
}

impl<R> TwoLines<R>
where
    R: LentByKey + Fork + Look,
{
    pub fn new(
        root: R,
        limits: Limits,
        check: fn(&Self) -> Option<Broke>,
        witness: fn(&Self) -> bool,
    ) -> Self {
        let mut world = TwoLines {
            root,
            mem: Mem::heap(1 << 20),
            next: Next::START,
            now: Time(0),
            turn: 0,
            lines: [Line::default(), Line::default()],
            restless: false,
            limits,
            check,
            witness,
        };
        world.step(Input::Time);
        world
    }

    fn step(&mut self, input: In<R>) -> Out<R> {
        let mut cx = Cx {
            now: self.now,
            account: self.mem.root(),
            path: Path::new(),
            to: Path::new(),
            work: u32::MAX,
            turn: self.turn,
        };
        let out = self.root.step(&mut self.mem, &mut cx, input);
        self.next = out.next;
        out
    }

    /// The pipes of the child of line `at`, lowest first.
    pub fn pipes(&self, at: usize) -> Vec<&Pipe> {
        let mut out = Vec::new();
        if let Some(&key) = KEYS.get(at) {
            self.root.pipes(key, &mut out);
        }
        out
    }

    fn inputs(&self, at: usize) -> u32 {
        self.pipes(at).iter().map(|pipe| pipe.inputs).sum()
    }

    /// One thing the machines around the root would do unasked. False
    /// when there is nothing to do.
    fn serve_one(&mut self) -> bool {
        for (at, key) in KEYS.into_iter().enumerate() {
            let Some(line) = self.lines.get_mut(at) else {
                continue;
            };
            let front = line.queue.front().copied();
            if front.is_some() && !line.told {
                line.told = true;
                self.step(Input::Below(Told::Ready(key)));
                return true;
            }
            if let Some(Rise::Fact(note)) = front {
                line.queue.pop_front();
                line.sent.push(Seen::Fact(note));
                self.step(Input::Below(Told::Item(key, Rise::Fact(note))));
                return true;
            }
            if line.orders > 0 && !line.order_told {
                line.order_told = true;
                self.step(Input::Above(Told::Ready(key)));
                return true;
            }
        }
        if let Takes::Key(key) = self.next.below.takes
            && let Some(at) = line_of(key)
            && let Some(line) = self.lines.get_mut(at)
        {
            match line.queue.front().copied() {
                Some(Rise::Item(len)) => {
                    let from = line.given;
                    let lend = Told::Item(key, Rise::Item(Span { from, len }));
                    let used = count(self.step(Input::Below(lend)).used);
                    if let Some(line) = self.lines.get_mut(at) {
                        line.lent(used);
                    }
                }
                _ => {
                    line.told = false;
                    self.step(Input::Below(Told::Dry(key)));
                }
            }
            return true;
        }
        if let Takes::Key(key) = self.next.above.takes
            && let Some(at) = line_of(key)
            && let Some(line) = self.lines.get_mut(at)
        {
            if line.orders > 0 {
                let order = Span {
                    from: line.commanded,
                    len: line.orders,
                };
                let used = count(self.step(Input::Above(Told::Item(key, order))).used);
                if let Some(line) = self.lines.get_mut(at) {
                    let used = used.min(line.orders);
                    line.orders -= used;
                    line.commanded += used;
                }
            } else {
                line.order_told = false;
                self.step(Input::Above(Told::Dry(key)));
            }
            return true;
        }
        if self.next.above.gives != Gives::Nothing {
            match self.step(Input::PullUp(None)).gave {
                Gave::Up(Told::Ready(key)) => {
                    if let Some(line) = line_of(key).and_then(|at| self.lines.get_mut(at)) {
                        line.ready = true;
                    }
                }
                Gave::Up(Told::Item(key, Rise::Fact(note))) => {
                    if let Some(line) = line_of(key).and_then(|at| self.lines.get_mut(at)) {
                        line.seen.push(Seen::Fact(note));
                    }
                }
                _ => return false,
            }
            self.step(Input::UsedAbove(0));
            return true;
        }
        false
    }

    fn serve(&mut self) {
        for _ in 0..PATIENCE {
            if !self.serve_one() {
                return;
            }
        }
        self.restless = true;
    }

    fn take(&mut self, at: usize, most: u32) {
        let Some(&key) = KEYS.get(at) else {
            return;
        };
        let gave = self.step(Input::PullUp(Some(key))).gave;
        let Some(line) = self.lines.get_mut(at) else {
            return;
        };
        let used = match gave {
            Gave::Up(Told::Item(_, Rise::Item(span))) => line.saw(span, most),
            Gave::Up(Told::Item(_, Rise::Fact(note))) => {
                line.seen.push(Seen::Fact(note));
                0
            }
            Gave::Up(Told::Dry(_)) => {
                line.ready = false;
                0
            }
            _ => return,
        };
        self.step(Input::UsedAbove(used));
    }

    /// The world after its top has taken everything it can get of the
    /// lines it takes, and every time the root asked for has come.
    pub fn at_rest(&self) -> Self {
        let mut world = self.copy();
        for _ in 0..PATIENCE {
            let ready = (0..KEYS.len()).find(|&at| {
                world.limits.takes.get(at) == Some(&true)
                    && world.lines.get(at).is_some_and(|line| line.ready)
            });
            let choice = if let Some(at) = ready {
                Choice::Take(at)
            } else if world.next.due(world.now) {
                Choice::Turn
            } else if world.next.at.is_some() {
                Choice::Wait
            } else {
                return world;
            };
            world.apply(choice);
        }
        world.restless = true;
        world
    }
}

impl<R> World for TwoLines<R>
where
    R: LentByKey + Fork + Look,
{
    type Choice = Choice;

    fn choices(&self, out: &mut Vec<Choice>) {
        for (at, line) in self.lines.iter().enumerate() {
            line.choices(at, &self.limits, out);
            if line.ready && self.limits.takes.get(at) == Some(&true) {
                out.push(Choice::Take(at));
                if self.limits.sips {
                    out.push(Choice::Sip(at));
                }
            }
        }
        clock(&self.next, self.now, out);
    }

    fn apply(&mut self, choice: Choice) {
        self.turn += 1;
        let before = [self.inputs(0), self.inputs(1)];
        let write = self.limits.write;
        match choice {
            Choice::Write(at) => {
                if let Some(line) = self.lines.get_mut(at) {
                    line.write(write);
                }
            }
            Choice::Fact(at, kind) => {
                if let Some(line) = self.lines.get_mut(at) {
                    line.tell(kind);
                }
            }
            Choice::Take(at) => self.take(at, u32::MAX),
            Choice::Sip(at) => self.take(at, 1),
            Choice::Command(at) => {
                if let Some(line) = self.lines.get_mut(at) {
                    line.orders += 1;
                }
            }
            Choice::Wait => {
                if let Some(at) = self.next.at {
                    self.now = self.now.max(at);
                }
                self.step(Input::Time);
            }
            Choice::Turn => {
                self.step(Input::Time);
            }
        }
        self.serve();
        for (at, before) in before.into_iter().enumerate() {
            let units = self.inputs(at).saturating_sub(before);
            if let Some(line) = self.lines.get_mut(at) {
                line.units = units;
            }
        }
    }

    fn copy(&self) -> Self {
        TwoLines {
            root: self.root.fork(),
            mem: self.mem.fork(),
            next: self.next,
            now: self.now,
            turn: self.turn,
            lines: self.lines.clone(),
            restless: self.restless,
            limits: self.limits,
            check: self.check,
            witness: self.witness,
        }
    }

    fn broke(&self) -> Option<Broke> {
        if self.restless {
            return Some(Broke::Restless);
        }
        (self.check)(self)
    }

    fn witness(&self) -> bool {
        (self.witness)(self)
    }
}

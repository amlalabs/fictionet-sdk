//! What the explorations are built from: one small machine that needs no
//! memory for what it carries, the walk over every choice, and the two
//! worlds the compositions are put in.

use core::convert::Infallible;

use std::collections::VecDeque;

use fictionet_core::fork::Fork;
use fictionet_core::{
    Cx, Driver, Each, Either, Gave, Gives, In, Input, Machine, Mem, Next, NextOf, Out, Output,
    Over, Rise, Side, Takes, Then, Time, Told,
};

/// A fact. Its value says which fact it is.
pub type Note = u16;
/// A thing that goes up: a number or a fact. The numbers of a line count
/// up from zero, so a world can tell whether one was lost, repeated or
/// moved without keeping the bytes.
pub type Up = Rise<u32, Note>;

/// A machine with one line of numbers each way.
pub trait Lined:
    Machine<
        FromBelow = Up,
        ToBelow = u32,
        FromAbove = u32,
        ToAbove = Up,
        LowerKey = Infallible,
        UpperKey = Infallible,
        Fact = Note,
    > + Fork
    + Look
{
}

impl<M> Lined for M where
    M: Machine<
            FromBelow = Up,
            ToBelow = u32,
            FromAbove = u32,
            ToAbove = Up,
            LowerKey = Infallible,
            UpperKey = Infallible,
            Fact = Note,
        > + Fork
        + Look
{
}

/// A pipe: it takes numbers and facts from below and passes them up in
/// the order they came, and takes numbers from above and sends them
/// down. It keeps up to `room` things each way.
#[derive(Clone, Debug, Default, fictionet_core::Fork)]
pub struct Pipe {
    room: usize,
    /// With a number: it finishes once it has taken that many numbers
    /// from below, and passes none of them up.
    head: Option<u32>,
    /// True for a pipe that keeps what it took from below to itself until
    /// it is next told the time, and then has all of it to give at once.
    gated: bool,
    shut: bool,
    /// A fault, for the controls: it passes the newest thing up first.
    newest_first: bool,
    /// A fault, for the controls: it says it gives nothing while it holds
    /// something.
    silent: bool,
    up: VecDeque<Up>,
    down: VecDeque<u32>,
    eaten: u32,
    takes_below: bool,
    takes_above: bool,
    /// True when it was given a number on a side it had not said it takes
    /// from.
    pub forced: bool,
    /// How often it was stepped.
    pub steps: u32,
}

impl Pipe {
    /// A pipe that keeps up to `room` things each way.
    pub fn new(room: usize) -> Self {
        Pipe {
            room,
            ..Pipe::default()
        }
    }

    /// A pipe that takes `count` numbers from below and is then finished.
    pub fn head(count: u32) -> Self {
        Pipe {
            room: 1,
            head: Some(count),
            ..Pipe::default()
        }
    }

    /// A pipe that gives nothing of what it took until it is told the
    /// time.
    pub fn gated(mut self) -> Self {
        self.gated = true;
        self
    }

    pub fn newest_first(mut self) -> Self {
        self.newest_first = true;
        self
    }

    pub fn silent(mut self) -> Self {
        self.silent = true;
        self
    }

    /// The numbers and facts it has to give on the way up.
    pub fn holds(&self) -> usize {
        if self.shut { 0 } else { self.up.len() }
    }

    /// True when it would take a number from below.
    pub fn has_room(&self) -> bool {
        self.up.len() < self.room && !self.finished()
    }

    fn finished(&self) -> bool {
        self.head.is_some_and(|count| self.eaten >= count)
    }
}

impl Machine for Pipe {
    type FromBelow = Up;
    type ToBelow = u32;
    type FromAbove = u32;
    type ToAbove = Up;
    type LowerKey = Infallible;
    type UpperKey = Infallible;
    type Fact = Note;

    fn step(&mut self, _mem: &mut Mem, _cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        self.steps += 1;
        match input {
            Input::Below(Rise::Item(number)) => {
                self.forced |= !self.takes_below;
                self.shut = self.gated;
                if self.head.is_some() {
                    self.eaten += 1;
                } else {
                    self.up.push_back(Rise::Item(number));
                }
            }
            Input::Below(Rise::Fact(note)) => {
                if self.head.is_none() {
                    self.up.push_back(Rise::Fact(note));
                }
            }
            Input::Above(number) => {
                self.forced |= !self.takes_above;
                self.down.push_back(number);
            }
            Input::PullUp(pick) if !self.shut => {
                let fact = matches!(self.up.front(), Some(Rise::Fact(_)));
                if fact || pick == Takes::Next {
                    let thing = if self.newest_first {
                        self.up.pop_back()
                    } else {
                        self.up.pop_front()
                    };
                    if let Some(thing) = thing {
                        gave = Gave::Up(thing);
                    }
                }
            }
            Input::PullDown(_) => {
                if let Some(number) = self.down.pop_front() {
                    gave = Gave::Down(number);
                }
            }
            Input::Time => self.shut = false,
            Input::PullUp(_) | Input::Retry => {}
        }
        self.takes_below = self.has_room();
        self.takes_above = self.down.len() < self.room && self.head.is_none();
        let gives = |has: bool| {
            if has && !self.silent {
                Gives::Item
            } else {
                Gives::Nothing
            }
        };
        let takes = |does: bool| if does { Takes::Next } else { Takes::Nothing };
        Output {
            gave,
            next: Next {
                wait: false,
                at: None,
                more: self.shut,
                done: self.finished(),
                below: Side {
                    takes: takes(self.takes_below),
                    gives: gives(!self.down.is_empty()),
                },
                above: Side {
                    takes: takes(self.takes_above),
                    gives: match self.up.front() {
                        _ if self.shut => Gives::Nothing,
                        Some(Rise::Fact(_)) if !self.silent => Gives::Fact,
                        front => gives(front.is_some()),
                    },
                },
            },
        }
    }
}

/// The pipes inside a machine, lowest first.
pub trait Look {
    fn pipes<'a>(&'a self, into: &mut Vec<&'a Pipe>);
}

impl Look for Pipe {
    fn pipes<'a>(&'a self, into: &mut Vec<&'a Pipe>) {
        into.push(self);
    }
}

impl<U: Machine + Look, L: Machine + Look> Look for Over<U, L> {
    fn pipes<'a>(&'a self, into: &mut Vec<&'a Pipe>) {
        self.lower.pipes(into);
        self.upper.pipes(into);
    }
}

impl<A: Look, B: Look> Look for Either<A, B> {
    fn pipes<'a>(&'a self, into: &mut Vec<&'a Pipe>) {
        match self {
            Either::A(a) => a.pipes(into),
            Either::B(b) => b.pipes(into),
        }
    }
}

impl<A: Look, B: Look, F> Look for Then<A, B, F> {
    fn pipes<'a>(&'a self, into: &mut Vec<&'a Pipe>) {
        if let Some(first) = self.first() {
            first.pipes(into);
        }
        if let Some(second) = self.second() {
            second.pipes(into);
        }
    }
}

/// A machine with a fault, for the controls: it is the machine inside,
/// but once it has been told the time it says it has no more to do,
/// whatever is left.
#[derive(fictionet_core::Fork)]
pub struct Hushed<R>(#[fork] pub R);

impl<R: Machine> Machine for Hushed<R> {
    type FromBelow = R::FromBelow;
    type ToBelow = R::ToBelow;
    type FromAbove = R::FromAbove;
    type ToAbove = R::ToAbove;
    type LowerKey = R::LowerKey;
    type UpperKey = R::UpperKey;
    type Fact = R::Fact;

    fn step(&mut self, mem: &mut Mem, cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let timed = matches!(input, Input::Time);
        let mut out = self.0.step(mem, cx, input);
        if timed {
            out.next.more = false;
        }
        out
    }
}

impl<R: Look> Look for Hushed<R> {
    fn pipes<'a>(&'a self, into: &mut Vec<&'a Pipe>) {
        self.0.pipes(into);
    }
}

/// What a state can break.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Broke {
    /// A number came out that was not the next of its line: one was
    /// lost, repeated or moved.
    Order,
    /// A fact came out before a number that went in ahead of it, or
    /// after one that went in behind it.
    Place,
    /// A machine was given a number on a side it did not take from.
    Forced,
    /// Something could be carried and the machine did not say it has
    /// more to do.
    Unsaid,
    /// Stepped until it said it had no more to do, something could still
    /// be carried.
    Restless,
    /// It kept saying it had more to do.
    Endless,
}

/// A world to explore: a state, the choices its environment has there,
/// and the property.
pub trait World: Sized {
    type Choice: Copy + std::fmt::Debug;
    fn fork(&self) -> Self;
    fn choices(&self) -> Vec<Self::Choice>;
    fn take(&mut self, choice: Self::Choice);
    /// What this state breaks, if anything.
    fn broke(&self) -> Option<Broke>;
    /// True when this state is one the property is about.
    fn witness(&self) -> bool;
}

/// What a walk covered.
pub struct Walked {
    pub states: usize,
    pub witnesses: usize,
}

/// A state that breaks the property, and the choices that led to it.
#[derive(Debug)]
pub struct Found<C> {
    pub broke: Broke,
    pub path: Vec<C>,
}

/// Walks every sequence of choices up to `depth` and checks every state.
pub fn explore<W: World>(start: &W, depth: usize) -> Result<Walked, Found<W::Choice>> {
    let mut walked = Walked {
        states: 0,
        witnesses: 0,
    };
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
    if let Some(broke) = world.broke() {
        return Err(Found {
            broke,
            path: path.clone(),
        });
    }
    if world.witness() {
        walked.witnesses += 1;
    }
    if depth == 0 {
        return Ok(());
    }
    for choice in world.choices() {
        let mut next = world.fork();
        next.take(choice);
        path.push(choice);
        walk(&next, depth - 1, path, walked)?;
        path.pop();
    }
    Ok(())
}

fn cx(mem: &Mem) -> Cx {
    Cx {
        now: Time(1),
        account: mem.root(),
    }
}

/// How many steps with the time a world may take to come to rest before
/// the walk calls it endless. The worlds here hold a handful of things.
const PATIENCE: usize = 1_000;

/// True when a lower pipe holds something the pipe above it has room
/// for: something that can be carried.
fn carriable(pipes: &[&Pipe]) -> bool {
    pipes
        .windows(2)
        .any(|pair| matches!(pair, [lower, upper] if lower.holds() > 0 && upper.has_room()))
}

/// What the environment of a one-line world may do.
#[derive(Clone, Copy, Debug)]
pub enum Choice {
    /// Hands the next number in from below.
    Feed,
    /// Hands a fact in from below.
    Tell,
    /// Hands the next number in from above.
    Command,
    /// Pulls from the upper side.
    PullUp,
    /// Pulls from the lower side.
    PullDown,
    /// Steps the machine with the time.
    Tick,
}

/// One thing that went in from below or came out above.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Seen {
    Number(u32),
    Fact(Note),
}

/// A machine with one line each way, and an environment that keeps the
/// rules: it hands in a number only on a side the machine takes from,
/// and pulls only where the machine says it gives.
pub struct OneLine<R: Lined> {
    pub driver: Driver<R>,
    pub next: NextOf<R>,
    /// The most numbers and facts the environment hands in each way.
    limit: u32,
    /// The numbers the machine uses up itself before it passes any on.
    skip: u32,
    /// True when the machine uses up the first fact itself, to choose
    /// what it goes on as.
    chooses: bool,
    sent: Vec<Seen>,
    got: Vec<Seen>,
    commands: u32,
    came_down: u32,
    broke: Option<Broke>,
}

impl<R: Lined> OneLine<R> {
    pub fn new(root: R, limit: u32, skip: u32) -> Self {
        OneLine {
            driver: Driver::new(root, Mem::heap(1 << 16)),
            next: Next::START,
            limit,
            skip,
            chooses: false,
            sent: Vec::new(),
            got: Vec::new(),
            commands: 0,
            came_down: 0,
            broke: None,
        }
    }

    /// A world whose machine uses up the first fact itself.
    pub fn chooses(mut self) -> Self {
        self.chooses = true;
        self
    }

    fn run(&mut self, input: In<R>) -> Out<R> {
        let mut cx = cx(&self.driver.mem);
        let out = self.driver.root.step(&mut self.driver.mem, &mut cx, input);
        self.next = out.next;
        out
    }

    pub fn pipes(&self) -> Vec<&Pipe> {
        let mut pipes = Vec::new();
        self.driver.root.pipes(&mut pipes);
        pipes
    }

    /// The things that went in from below and must come out above, in
    /// order: all of them but the first `skip` numbers and the facts
    /// among them, and but the first fact when the machine chooses by it.
    fn owed(&self) -> Vec<Seen> {
        let (mut skipped, mut chose) = (0, !self.chooses);
        self.sent
            .iter()
            .filter(|seen| match seen {
                Seen::Number(_) if skipped < self.skip => {
                    skipped += 1;
                    false
                }
                Seen::Fact(_) if skipped < self.skip => false,
                Seen::Fact(_) if !chose => {
                    chose = true;
                    false
                }
                _ => true,
            })
            .copied()
            .collect()
    }

    /// Everything that went in below came out above.
    pub fn delivered(&self) -> bool {
        !self.got.is_empty() && self.got == self.owed()
    }
}

impl<R: Lined> World for OneLine<R> {
    type Choice = Choice;

    fn fork(&self) -> Self {
        OneLine {
            driver: self.driver.clone(),
            next: self.next,
            limit: self.limit,
            skip: self.skip,
            chooses: self.chooses,
            sent: self.sent.clone(),
            got: self.got.clone(),
            commands: self.commands,
            came_down: self.came_down,
            broke: self.broke,
        }
    }

    fn choices(&self) -> Vec<Choice> {
        let mut choices = Vec::new();
        let room = (self.sent.len() as u32) < self.limit;
        if room && self.next.below.takes == Takes::Next {
            choices.push(Choice::Feed);
        }
        if room {
            choices.push(Choice::Tell);
        }
        if self.commands < self.limit && self.next.above.takes == Takes::Next {
            choices.push(Choice::Command);
        }
        if self.next.above.gives != Gives::Nothing {
            choices.push(Choice::PullUp);
        }
        if self.next.below.gives != Gives::Nothing {
            choices.push(Choice::PullDown);
        }
        if self.next.due(Time(1)) {
            choices.push(Choice::Tick);
        }
        choices
    }

    fn take(&mut self, choice: Choice) {
        match choice {
            Choice::Feed => {
                let numbers = self.sent.iter().filter(|s| matches!(s, Seen::Number(_)));
                let number = numbers.count() as u32;
                self.sent.push(Seen::Number(number));
                self.run(Input::Below(Rise::Item(number)));
            }
            Choice::Tell => {
                let note = self.sent.len() as Note;
                self.sent.push(Seen::Fact(note));
                self.run(Input::Below(Rise::Fact(note)));
            }
            Choice::Command => {
                self.run(Input::Above(self.commands));
                self.commands += 1;
            }
            Choice::PullUp => match self.run(Input::PullUp(Takes::Next)).gave {
                Gave::Up(Rise::Item(number)) => self.got.push(Seen::Number(number)),
                Gave::Up(Rise::Fact(note)) => self.got.push(Seen::Fact(note)),
                Gave::Down(_) | Gave::Nothing => {}
            },
            Choice::PullDown => {
                if let Gave::Down(number) = self.run(Input::PullDown(Takes::Next)).gave {
                    if number != self.came_down {
                        self.broke = Some(Broke::Order);
                    }
                    self.came_down += 1;
                }
            }
            Choice::Tick => {
                self.run(Input::Time);
            }
        }
    }

    fn broke(&self) -> Option<Broke> {
        if self.broke.is_some() {
            return self.broke;
        }
        let owed = self.owed();
        if !owed.starts_with(&self.got) {
            let numbers = |all: &[Seen]| -> Vec<Seen> {
                all.iter()
                    .filter(|seen| matches!(seen, Seen::Number(_)))
                    .copied()
                    .collect()
            };
            return Some(if numbers(&owed).starts_with(&numbers(&self.got)) {
                Broke::Place
            } else {
                Broke::Order
            });
        }
        let pipes = self.pipes();
        if pipes.iter().any(|pipe| pipe.forced) {
            return Some(Broke::Forced);
        }
        if carriable(&pipes) && !self.next.more {
            return Some(Broke::Unsaid);
        }
        let mut rest = self.fork();
        let mut steps = 0;
        while rest.next.due(Time(1)) {
            rest.run(Input::Time);
            steps += 1;
            if steps > PATIENCE {
                return Some(Broke::Endless);
            }
        }
        carriable(&rest.pipes()).then_some(Broke::Restless)
    }

    fn witness(&self) -> bool {
        self.delivered()
    }
}

/// The keys of a two-key world.
pub const KEYS: [u8; 2] = [1, 2];

/// What the environment of a two-key world may do.
#[derive(Clone, Copy, Debug)]
pub enum KeyChoice {
    /// One more number waits below for this key.
    Arrive(usize),
    /// Below says this key's line has something.
    Ready(usize),
    /// Below answers the key the `Each` names: the key's next number, or
    /// that its line is dry.
    Answer,
    /// Above pulls the next thing of any key.
    PullUp,
    /// Steps the `Each` with the time.
    Tick,
}

/// An `Each` of two keys, whose children are one-line machines, and an
/// environment that keeps the rules of a keyed side: below it is a giver
/// with a line for each key, and above it takes the next thing of any
/// key.
pub struct TwoKeys<C: Lined> {
    pub driver: Driver<Table<C>>,
    pub next: Next<u8, u8>,
    limit: u32,
    /// For each key: the numbers that arrived below, how many of them
    /// were handed in, whether the `Each` was told, and what came out
    /// above.
    arrived: [u32; 2],
    handed: [u32; 2],
    told: [bool; 2],
    pub got: [u32; 2],
    broke: Option<Broke>,
}

/// A function that makes the child of a key.
pub type Make<C> = fn(&u8, &Cx) -> Option<C>;
type Table<C> = Each<u8, C, Make<C>>;

impl<C: Lined> TwoKeys<C> {
    pub fn new(make: Make<C>, limit: u32) -> Self {
        TwoKeys {
            driver: Driver::new(Each::new(make), Mem::heap(1 << 16)),
            next: Next::START,
            limit,
            arrived: [0; 2],
            handed: [0; 2],
            told: [false; 2],
            got: [0; 2],
            broke: None,
        }
    }

    fn run(&mut self, input: In<Table<C>>) -> Out<Table<C>> {
        let mut cx = cx(&self.driver.mem);
        let out = self.driver.root.step(&mut self.driver.mem, &mut cx, input);
        self.next = out.next;
        out
    }

    pub fn pipes(&self, at: usize) -> Vec<&Pipe> {
        let mut pipes = Vec::new();
        if let Some(child) = self.driver.root.get(&KEYS[at]) {
            child.pipes(&mut pipes);
        }
        pipes
    }
}

impl<C: Lined> World for TwoKeys<C> {
    type Choice = KeyChoice;

    fn fork(&self) -> Self {
        TwoKeys {
            driver: self.driver.clone(),
            next: self.next,
            limit: self.limit,
            arrived: self.arrived,
            handed: self.handed,
            told: self.told,
            got: self.got,
            broke: self.broke,
        }
    }

    fn choices(&self) -> Vec<KeyChoice> {
        let mut choices = Vec::new();
        for at in 0..KEYS.len() {
            if self.arrived[at] < self.limit {
                choices.push(KeyChoice::Arrive(at));
            }
            if !self.told[at] && self.handed[at] < self.arrived[at] {
                choices.push(KeyChoice::Ready(at));
            }
        }
        if matches!(self.next.below.takes, Takes::Key(_)) {
            choices.push(KeyChoice::Answer);
        }
        if self.next.above.gives != Gives::Nothing {
            choices.push(KeyChoice::PullUp);
        }
        if self.next.due(Time(1)) {
            choices.push(KeyChoice::Tick);
        }
        choices
    }

    fn take(&mut self, choice: KeyChoice) {
        match choice {
            KeyChoice::Arrive(at) => self.arrived[at] += 1,
            KeyChoice::Ready(at) => {
                self.told[at] = true;
                self.run(Input::Below(Told::Ready(KEYS[at])));
            }
            KeyChoice::Answer => {
                let Takes::Key(key) = self.next.below.takes else {
                    return;
                };
                let Some(at) = KEYS.iter().position(|&k| k == key) else {
                    return;
                };
                if !self.told[at] {
                    self.broke = Some(Broke::Forced);
                }
                if self.handed[at] < self.arrived[at] {
                    let number = self.handed[at];
                    self.handed[at] += 1;
                    self.run(Input::Below(Told::Item(key, Rise::Item(number))));
                } else {
                    self.told[at] = false;
                    self.run(Input::Below(Told::Dry(key)));
                }
            }
            KeyChoice::PullUp => {
                if let Gave::Up(Told::Item(key, Rise::Item(number))) =
                    self.run(Input::PullUp(Takes::Next)).gave
                {
                    match KEYS.iter().position(|&k| k == key) {
                        Some(at) if number == self.got[at] => self.got[at] += 1,
                        _ => self.broke = Some(Broke::Order),
                    }
                }
            }
            KeyChoice::Tick => {
                self.run(Input::Time);
            }
        }
    }

    fn broke(&self) -> Option<Broke> {
        if self.broke.is_some() {
            return self.broke;
        }
        let stuck = |world: &Self| (0..KEYS.len()).any(|at| carriable(&world.pipes(at)));
        if (0..KEYS.len()).any(|at| self.pipes(at).iter().any(|pipe| pipe.forced)) {
            return Some(Broke::Forced);
        }
        if stuck(self) && !self.next.more {
            return Some(Broke::Unsaid);
        }
        let mut rest = self.fork();
        let mut steps = 0;
        while rest.next.due(Time(1)) {
            rest.run(Input::Time);
            steps += 1;
            if steps > PATIENCE {
                return Some(Broke::Endless);
            }
        }
        stuck(&rest).then_some(Broke::Restless)
    }

    fn witness(&self) -> bool {
        self.got.iter().all(|&got| got > 0)
    }
}

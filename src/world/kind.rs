//! Kinds of world: one that can fork and one that cannot, and what each
//! may hold.

use std::any::{Any, TypeId};
use std::collections::{BTreeMap, VecDeque};
use std::convert::Infallible;
use std::task::Poll;

use fictionet_buf::{Arena, Audit, Fork, Held};

use super::{Env, Step};

/// The kind of a world whose parts need not fork: any [`Step`] that is
/// [`Audit`] can be added, async code included. It has no `fork`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct Opaque;

/// The kind of a world that forks: only parts and data that are
/// [`Fork`] can be added, so [`World::fork`](super::World::fork) copies
/// everything it holds.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct Forks;

mod sealed {
    pub trait Sealed {}
    impl Sealed for super::Opaque {}
    impl Sealed for super::Forks {}
}

/// One of the two kinds of world, [`Opaque`] or [`Forks`]. The author
/// picks it once, with [`World::new`](super::World::new) or
/// [`World::forking`](super::World::forking), and every part and value
/// added after is checked against it when the code is compiled, at the
/// line that adds it.
pub trait Kind: sealed::Sealed + Sized + 'static {
    /// What it takes to fork a part or a value of this kind of world: `()`
    /// in a forking world, and in an opaque one a value that cannot exist,
    /// so an opaque world's parts and values have a fork that can never be
    /// called.
    type ForkToken: Copy;
}

impl Kind for Opaque {
    type ForkToken = Infallible;
}

impl Kind for Forks {
    type ForkToken = ();
}

/// What a world of kind `K` may run as a proc: any [`Step`] that is
/// [`Audit`] in an opaque world, and only one that is also [`Fork`] in a
/// forking world. A forking world refuses anything else where it is
/// added, [`World::spawn`](super::World::spawn) or [`Env::spawn`], when
/// the code is compiled.
///
/// The world drops what a proc's step gives when it is done. A proc with
/// a result to pass on puts it in a state, sends it on a link, or emits
/// it.
pub trait Part<K: Kind> {
    /// The part, boxed, as the world keeps it.
    fn erase(self) -> Box<dyn Erased<K>>;
}

impl<S: Step<Opaque> + Audit + 'static> Part<Opaque> for S {
    fn erase(self) -> Box<dyn Erased<Opaque>> {
        Box::new(Running(self))
    }
}

impl<S: Step<Forks> + Audit + Fork + 'static> Part<Forks> for S {
    fn erase(self) -> Box<dyn Erased<Forks>> {
        Box::new(Running(self))
    }
}

/// A proc's step as a world of kind `K` keeps it, with its type erased.
/// [`Part::erase`] makes one; nothing else needs to.
pub trait Erased<K: Kind> {
    /// Steps the part, dropping its output when it is done.
    fn step(&mut self, env: &mut Env<'_, K>) -> Poll<()>;
    /// Cancels the part.
    fn cancel(self: Box<Self>, env: &mut Env<'_, K>);
    /// Adds what the part holds.
    fn audit(&self, held: &mut Held);
    /// The name of the step's type, for messages.
    fn name(&self) -> &'static str;
    /// A fork of the part, for a fork of its world.
    fn fork(&self, token: K::ForkToken) -> Box<dyn Erased<K>>;
}

/// The one implementation of [`Erased`]: a step, boxed.
struct Running<S>(S);

impl<S: Step<Opaque> + Audit + 'static> Erased<Opaque> for Running<S> {
    fn step(&mut self, env: &mut Env<'_, Opaque>) -> Poll<()> {
        self.0.step(env).map(drop)
    }

    fn cancel(self: Box<Self>, env: &mut Env<'_, Opaque>) {
        self.0.cancel(env);
    }

    fn audit(&self, held: &mut Held) {
        self.0.audit(held);
    }

    fn name(&self) -> &'static str {
        std::any::type_name::<S>()
    }

    fn fork(&self, token: Infallible) -> Box<dyn Erased<Opaque>> {
        match token {}
    }
}

impl<S: Step<Forks> + Audit + Fork + 'static> Erased<Forks> for Running<S> {
    fn step(&mut self, env: &mut Env<'_, Forks>) -> Poll<()> {
        self.0.step(env).map(drop)
    }

    fn cancel(self: Box<Self>, env: &mut Env<'_, Forks>) {
        self.0.cancel(env);
    }

    fn audit(&self, held: &mut Held) {
        self.0.audit(held);
    }

    fn name(&self) -> &'static str {
        std::any::type_name::<S>()
    }

    fn fork(&self, (): ()) -> Box<dyn Erased<Forks>> {
        Box::new(Running(self.0.fork()))
    }
}

/// A value a world of kind `K` may hold as a state or an event: any value
/// that is [`Audit`] in an opaque world, and only one that is also
/// [`Fork`] in a forking world.
pub trait Data<K: Kind>: Audit + Sized + 'static {
    /// The states of this type, as the world keeps them.
    fn states(states: Arena<Self>) -> Box<dyn Shelved<K>>;
    /// The events of this type, as the world keeps them.
    fn events(events: VecDeque<Self>) -> Box<dyn Shelved<K>>;
}

impl<T: Audit + 'static> Data<Opaque> for T {
    fn states(states: Arena<T>) -> Box<dyn Shelved<Opaque>> {
        Box::new(states)
    }

    fn events(events: VecDeque<T>) -> Box<dyn Shelved<Opaque>> {
        Box::new(events)
    }
}

impl<T: Audit + Fork + 'static> Data<Forks> for T {
    fn states(states: Arena<T>) -> Box<dyn Shelved<Forks>> {
        Box::new(states)
    }

    fn events(events: VecDeque<T>) -> Box<dyn Shelved<Forks>> {
        Box::new(events)
    }
}

/// The values of one type that a world of kind `K` holds, with the type
/// erased: an arena of states, or a queue of events. [`Data`] makes them.
pub trait Shelved<K: Kind>: Any {
    /// Adds what the values hold.
    fn audit(&self, held: &mut Held);
    /// A fork of the values, for a fork of their world.
    fn fork(&self, token: K::ForkToken) -> Box<dyn Shelved<K>>;
}

impl<C: Audit + 'static> Shelved<Opaque> for C {
    fn audit(&self, held: &mut Held) {
        Audit::audit(self, held);
    }

    fn fork(&self, token: Infallible) -> Box<dyn Shelved<Opaque>> {
        match token {}
    }
}

impl<C: Audit + Fork + 'static> Shelved<Forks> for C {
    fn audit(&self, held: &mut Held) {
        Audit::audit(self, held);
    }

    fn fork(&self, (): ()) -> Box<dyn Shelved<Forks>> {
        Box::new(Fork::fork(self))
    }
}

/// Every typed value a world holds outside its procs, one container for
/// each type, found by the container's type.
///
/// It is a map from type to container, ordered by type id, and nothing
/// in it depends on that order: a fork forks every container, and an
/// audit adds what each holds.
pub(super) struct Shelf<K: Kind> {
    containers: BTreeMap<TypeId, Box<dyn Shelved<K>>>,
}

impl<K: Kind> Shelf<K> {
    pub(super) fn new() -> Shelf<K> {
        Shelf {
            containers: BTreeMap::new(),
        }
    }

    /// The container of type `C`, if there is one.
    pub(super) fn get<C: 'static>(&self) -> Option<&C> {
        let container: &dyn Any = &**self.containers.get(&TypeId::of::<C>())?;
        container.downcast_ref()
    }

    /// The container of type `C`, if there is one, to change.
    pub(super) fn get_mut<C: 'static>(&mut self) -> Option<&mut C> {
        let container: &mut dyn Any = &mut **self.containers.get_mut(&TypeId::of::<C>())?;
        container.downcast_mut()
    }

    /// The container of type `C`, made by `make` if there is none yet.
    /// `make` must make a `C`.
    pub(super) fn get_or_make<C: 'static>(
        &mut self,
        make: impl FnOnce() -> Box<dyn Shelved<K>>,
    ) -> &mut C {
        let container: &mut dyn Any = &mut **self
            .containers
            .entry(TypeId::of::<C>())
            .or_insert_with(make);
        container
            .downcast_mut()
            .expect("a container is kept under its own type")
    }

    pub(super) fn fork(&self, token: K::ForkToken) -> Shelf<K> {
        Shelf {
            containers: self
                .containers
                .iter()
                .map(|(key, container)| (*key, container.fork(token)))
                .collect(),
        }
    }

    pub(super) fn audit(&self, held: &mut Held) {
        for container in self.containers.values() {
            container.audit(held);
        }
    }
}

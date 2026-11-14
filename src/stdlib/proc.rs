//! [`Proc`]: every kind of proc the stdlib runs, as one enum.
//!
//! A world has one proc type. A world that runs stdlib procs uses this
//! enum as that type. Each stdlib proc is an arm here, and a stdlib step
//! that spawns one asks only that the world's proc type converts from it:
//! it is written `impl<S: Network, P: From<ItsProc>> Step<S, P>`, where
//! [`Network`](super::network::Network) is how it finds the stdlib's part
//! of the world's state. [`Bind`](super::network::Bind) is one. So the
//! same step runs in [`run`](crate::run) and [`lab`](crate::lab), whose
//! world holds async tasks, and in a plain `World<S, P>` that forks.
//!
//! # One parameter
//!
//! The enum takes one parameter, `K`, which names its open types through
//! [`Procs`]: the world's own procs, and the stack above each TCP
//! connection. More come as the stdlib's procs do, such as the element
//! type of the network proc and the stack above a QUIC connection. With
//! positional parameters each new one would change every place the enum
//! is named, and a world that sets the last would write them all. With one
//! parameter the enum's name stays `Proc<K>`, and a world sets each type
//! once, by name, in its `impl Procs`. Arms of different types never
//! overlap in their `From`, however the types are named.
//!
//! The run's `K` makes its own procs [`Async`](crate::Async), its tasks,
//! and its stacks [`Boxed`](super::services::stack::Boxed): a run holds
//! connections with many different stacks, so `run` and `lab` take any
//! stack behind one type. A world that forks has no async tasks. It puts
//! its own enum of procs there, or [`Infallible`](std::convert::Infallible),
//! which has no values and so adds no arm. A world whose connections all
//! run one stack names that stack's type, and its connections step their
//! stack with no erasure.
//!
//! A world's own procs convert into the enum through a `From` it writes
//! beside them, or by spawning `Proc::Own(..)`. The stdlib writes no
//! `From` for them, so none of its own overlaps one.
//!
//! # Size
//!
//! A proc slot is as large as the largest arm. An async task is 56 bytes
//! and a TCP connection's socket alone is about 800, so an arm whose part
//! is large keeps it behind a [`Box`] of a concrete type, as
//! [`ConnectionProc`] does, and an async task's slot stays small. The world
//! benchmark prints the enum's size.
//!
//! # Adding an arm
//!
//! An arm is one line in the list at the end of this file: its name and
//! its type, which lives in the file of the lane that owns it. The macro
//! writes the variant, its part of `fork`, `step` and `cancel`, and its
//! `From`.

use std::task::Poll;

use fictionet::world::{Env, Step};
use fictionet_buf::Fork;

use super::layer::Layer;
use super::network::Lease;
use super::network::tcp::ConnectionProc;

/// The open types of a world's [`Proc`], by name.
pub trait Procs {
    /// The world's own procs: a run's async tasks, or a forking world's
    /// own enum.
    type Own;
    /// The stack above each TCP connection: a layer over its byte stream.
    /// A world that runs no connections names [`Infallible`](std::convert::Infallible).
    type Stack: Layer;
    /// The options a listener puts on each of its connections' segments,
    /// such as Multipath TCP's. A world whose listeners put none names
    /// [`NoSegments`](super::network::tcp::NoSegments).
    type Segments;
}

/// Writes [`Proc`] from its list of stdlib arms, with the world's own
/// procs as the first arm.
macro_rules! procs {
    ($($(#[$doc:meta])* $arm:ident($part:ty),)*) => {
        /// Every kind of proc the stdlib runs. See the [module](self).
        pub enum Proc<K: Procs> {
            /// One of the world's own procs: in a run, an async task.
            Own(K::Own),
            $($(#[$doc])* $arm($part),)*
        }

        impl<K: Procs> Fork for Proc<K>
        where
            K::Own: Fork,
            $($part: Fork,)*
        {
            fn fork(&self) -> Proc<K> {
                match self {
                    Proc::Own(part) => Proc::Own(part.fork()),
                    $(Proc::$arm(part) => Proc::$arm(part.fork()),)*
                }
            }
        }

        impl<S, K: Procs> Step<S, Proc<K>> for Proc<K>
        where
            K::Own: Step<S, Proc<K>, Output = ()>,
            $($part: Step<S, Proc<K>, Output = ()>,)*
        {
            type Output = ();

            fn step(&mut self, env: &mut Env<'_, S, Proc<K>>) -> Poll<()> {
                match self {
                    Proc::Own(part) => part.step(env),
                    $(Proc::$arm(part) => part.step(env),)*
                }
            }

            fn cancel(self, env: &mut Env<'_, S, Proc<K>>) {
                match self {
                    Proc::Own(part) => part.cancel(env),
                    $(Proc::$arm(part) => part.cancel(env),)*
                }
            }
        }

        $(
            impl<K: Procs> From<$part> for Proc<K> {
                fn from(part: $part) -> Proc<K> {
                    Proc::$arm(part)
                }
            }
        )*
    };
}

procs! {
    /// One TCP connection, with its stack above it.
    Connection(ConnectionProc<K::Stack, K::Segments>),
    /// A port held in the network's port table.
    Lease(Lease),
}

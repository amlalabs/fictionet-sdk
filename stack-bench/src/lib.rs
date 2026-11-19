//! The whole-stack benchmark: an application's message goes down through
//! the layers of one host, across the network, and up through the layers
//! of another, composed the way a world composes them: each host is a
//! core [`Stack`](fictionet_core::Stack) of layers, and the world steps
//! the hosts and the network until nothing moves.
//!
//! Two paths run today, on the engines in main:
//!
//! - [`stream`]: an HTTP/1 client and server over the owned byte stream.
//!   Each host is `Stack<StreamEnd, Http1>`; the two ends share core's
//!   byte-stream pipe, which stands where TCP, IP, the link and the network
//!   will be.
//! - [`datagram`]: UDP datagrams between two hosts across core's network
//!   medium, and between a host and a guest. Each host is
//!   `Stack<Ipv4, UdpLayer>`. `Ipv4` is this crate's stand-in for the IP
//!   engine, which is not in main: it writes and reads IPv4 headers with
//!   the IP codec and does nothing else (no routing, fragments, options or
//!   ICMP). A guest sits behind the network's gateway port, on the far side
//!   of an Ethernet link written and read with the link codec.
//!
//! # Adding a layer
//!
//! A layer is a state machine with the layer contract core's `Stack`
//! joins: `SM<Down<T>>` and `Room<Down<T>>` for what comes from above,
//! `SM<Up<T>>` and `Room<Up<T>>` for what comes from below,
//! `Source`/`Holds` of `Up<_>` and of `Down<_>` for what it gives each way,
//! and `Wake`. An engine that has them (HTTP/1 does) goes into a `Stack`
//! as it is; one that does not (UDP) gets a small wrapper here, such as
//! [`datagram::UdpLayer`], until it does.
//!
//! When the IP engine lands, it replaces [`datagram::Ipv4`]: the host
//! becomes `Stack<Ip, UdpLayer>`, with the same items between them
//! (`IpOutput` down, `IpInput` up) and IP packets to and from the network.
//! When TCP lands, the stream host becomes
//! `Stack<Stack<Ip, Tcp>, Http1>`, its byte stream items going to TCP in
//! place of [`stream::StreamEnd`], and the two hosts meet across the
//! network as the datagram hosts do. The benchmark functions stay: they
//! build a world, send messages, and check what arrives.
//!
//! [`Counted`] wraps any layer and counts the instructions it runs, so the
//! benchmark reports each layer's share of a message.

use fictionet_bench_support::Counter;
use std::cell::Cell;

use fictionet_core::{Holds, Room, SM, Source, Time, Wake};

pub mod datagram;
pub mod stream;

/// A layer whose own instructions are counted: the counter runs only
/// inside the layer's methods. With no counter it only passes calls on.
///
/// Starting and stopping the counter runs a few user-space instructions of
/// its own each time, counted with the layer's; [`Counted::instructions`]
/// takes them off, at the cost [`toggle_cost`] measures.
pub struct Counted<L> {
    /// The layer whose calls are passed on.
    pub layer: L,
    counter: Option<Counter>,
    calls: Cell<u64>,
    allocations: Cell<u64>,
}

impl<L> Counted<L> {
    /// Passes calls on and counts nothing.
    pub const fn plain(layer: L) -> Self {
        Self {
            layer,
            counter: None,
            calls: Cell::new(0),
            allocations: Cell::new(0),
        }
    }

    /// Counts the layer's instructions, where a counter can be had.
    pub fn counting(layer: L) -> Self {
        Self {
            layer,
            counter: Counter::open(),
            calls: Cell::new(0),
            allocations: Cell::new(0),
        }
    }

    /// The layer's own instructions so far, if counting: the count, less
    /// the counter's own start and stop on each call.
    #[allow(
        clippy::cast_precision_loss,
        reason = "instruction and call counts stay far below 2^53, where f64 stops being exact"
    )]
    pub fn instructions(&self, toggle: f64) -> Option<f64> {
        let counted = self.counter.as_ref()?.read().instructions as f64;
        Some(toggle.mul_add(-(self.calls.get() as f64), counted))
    }

    /// Runs `call` as this layer's work: work a world does by hand, such
    /// as the network's steps, is counted this way with `Counted<()>`.
    pub fn measure<R>(&self, call: impl FnOnce() -> R) -> R {
        Self::run(self.counter.as_ref(), &self.calls, &self.allocations, call)
    }

    /// The allocations the layer's calls made so far, if counting.
    pub fn allocations(&self) -> Option<u64> {
        self.counter.as_ref().map(|_| self.allocations.get())
    }

    fn run<R>(
        counter: Option<&Counter>,
        calls: &Cell<u64>,
        allocations: &Cell<u64>,
        call: impl FnOnce() -> R,
    ) -> R {
        match counter {
            Some(counter) => {
                calls.set(calls.get() + 1);
                let before = fictionet_bench_support::allocations_made();
                counter.enable();
                let result = call();
                counter.disable();
                let made = fictionet_bench_support::allocations_made() - before;
                allocations.set(allocations.get() + made);
                result
            }
            None => call(),
        }
    }
}

/// The user-space instructions one start and stop of a counter counts,
/// with nothing between them.
///
/// Only Linux's counter splits a message by layer: it counts this
/// thread's user space alone, so a start and stop costs the same few
/// instructions each time. On macOS each is a system call whose kernel
/// work is counted too and varies, so there it gives `None` and no split.
#[must_use]
#[allow(
    clippy::cast_precision_loss,
    reason = "the instruction count of 10,000 empty starts and stops stays far below 2^53, \
              where f64 stops being exact"
)]
pub fn toggle_cost() -> Option<f64> {
    if !cfg!(target_os = "linux") {
        return None;
    }
    let counter = Counter::open()?;
    let times: u32 = 10_000;
    for _ in 0..times {
        counter.enable();
        counter.disable();
    }
    Some(counter.read().instructions as f64 / f64::from(times))
}

impl<T, L: SM<T>> SM<T> for Counted<L> {
    fn step<I: Source<T>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let Self {
            layer,
            counter,
            calls,
            allocations,
        } = self;
        Self::run(counter.as_ref(), calls, allocations, || {
            layer.step(now, inputs)
        })
    }
}

impl<T, L: Source<T>> Source<T> for Counted<L> {
    fn next(&mut self) -> Option<T> {
        let Self {
            layer,
            counter,
            calls,
            allocations,
        } = self;
        Self::run(counter.as_ref(), calls, allocations, || layer.next())
    }
}

impl<T, L: Holds<T>> Holds<T> for Counted<L> {
    fn holds(&self) -> bool {
        Self::run(
            self.counter.as_ref(),
            &self.calls,
            &self.allocations,
            || self.layer.holds(),
        )
    }
}

impl<T, L: Room<T>> Room<T> for Counted<L> {
    fn room(&self) -> bool {
        Self::run(
            self.counter.as_ref(),
            &self.calls,
            &self.allocations,
            || self.layer.room(),
        )
    }
}

impl<L: Wake> Wake for Counted<L> {
    fn wake(&self) -> Option<Time> {
        Self::run(
            self.counter.as_ref(),
            &self.calls,
            &self.allocations,
            || self.layer.wake(),
        )
    }
}

/// A layer kept on the heap, for an engine too large to keep on the
/// stack: it passes every call on to the boxed layer.
pub struct Boxed<L>(pub Box<L>);

impl<L> core::ops::Deref for Boxed<L> {
    type Target = L;

    fn deref(&self) -> &L {
        &self.0
    }
}

impl<T, L: SM<T>> SM<T> for Boxed<L> {
    fn step<I: Source<T>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        self.0.step(now, inputs)
    }
}

impl<T, L: Source<T>> Source<T> for Boxed<L> {
    fn next(&mut self) -> Option<T> {
        self.0.next()
    }
}

impl<T, L: Holds<T>> Holds<T> for Boxed<L> {
    fn holds(&self) -> bool {
        self.0.holds()
    }
}

impl<T, L: Room<T>> Room<T> for Boxed<L> {
    fn room(&self) -> bool {
        self.0.room()
    }
}

impl<L: Wake> Wake for Boxed<L> {
    fn wake(&self) -> Option<Time> {
        self.0.wake()
    }
}

/// Items taken from a queue as a `Source`.
pub struct Queued<'a, T>(pub &'a mut std::collections::VecDeque<T>);

impl<T> Source<T> for Queued<'_, T> {
    fn next(&mut self) -> Option<T> {
        self.0.pop_front()
    }
}

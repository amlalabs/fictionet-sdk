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
    pub layer: L,
    counter: Option<Counter>,
    calls: Cell<u64>,
}

impl<L> Counted<L> {
    /// Passes calls on and counts nothing.
    pub fn plain(layer: L) -> Self {
        Counted {
            layer,
            counter: None,
            calls: Cell::new(0),
        }
    }

    /// Counts the layer's instructions, where a counter can be had.
    pub fn counting(layer: L) -> Self {
        Counted {
            layer,
            counter: Counter::open(),
            calls: Cell::new(0),
        }
    }

    /// The layer's own instructions so far, if counting: the count, less
    /// the counter's own start and stop on each call.
    pub fn instructions(&self, toggle: f64) -> Option<f64> {
        let counted = self.counter.as_ref()?.read() as f64;
        Some(counted - toggle * self.calls.get() as f64)
    }

    /// Runs `call` as this layer's work: work a world does by hand, such
    /// as the network's steps, is counted this way with `Counted<()>`.
    pub fn measure<R>(&self, call: impl FnOnce() -> R) -> R {
        Self::run(&self.counter, &self.calls, call)
    }

    fn run<R>(counter: &Option<Counter>, calls: &Cell<u64>, call: impl FnOnce() -> R) -> R {
        match counter {
            Some(counter) => {
                calls.set(calls.get() + 1);
                counter.enable();
                let result = call();
                counter.disable();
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
pub fn toggle_cost() -> Option<f64> {
    if !cfg!(target_os = "linux") {
        return None;
    }
    let counter = Counter::open()?;
    let times = 10_000;
    for _ in 0..times {
        counter.enable();
        counter.disable();
    }
    Some(counter.read() as f64 / times as f64)
}

impl<T, L: SM<T>> SM<T> for Counted<L> {
    fn step<I: Source<T>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let Counted {
            layer,
            counter,
            calls,
        } = self;
        Self::run(counter, calls, || layer.step(now, inputs))
    }
}

impl<T, L: Source<T>> Source<T> for Counted<L> {
    fn next(&mut self) -> Option<T> {
        let Counted {
            layer,
            counter,
            calls,
        } = self;
        Self::run(counter, calls, || layer.next())
    }
}

impl<T, L: Holds<T>> Holds<T> for Counted<L> {
    fn holds(&self) -> bool {
        Self::run(&self.counter, &self.calls, || self.layer.holds())
    }
}

impl<T, L: Room<T>> Room<T> for Counted<L> {
    fn room(&self) -> bool {
        Self::run(&self.counter, &self.calls, || self.layer.room())
    }
}

impl<L: Wake> Wake for Counted<L> {
    fn wake(&self) -> Option<Time> {
        Self::run(&self.counter, &self.calls, || self.layer.wake())
    }
}

/// Items taken from a queue as a `Source`.
pub struct Queued<'a, T>(pub &'a mut std::collections::VecDeque<T>);

impl<T> Source<T> for Queued<'_, T> {
    fn next(&mut self) -> Option<T> {
        self.0.pop_front()
    }
}

use alloc::{
    collections::{BTreeSet, VecDeque},
    vec::Vec,
};
use core::ops::Bound::{Excluded, Unbounded};

use crate::iface::Context;
use crate::socket::{
    PollAt,
    tcp::{NoSegments, SegmentOptions, Socket},
};
use crate::time::Instant;

/// Names a socket in a [`SocketSet`]. A slot freed by
/// [`SocketSet::remove`] is reused, so an old handle can name a later
/// socket.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Default, Hash)]
pub struct SocketHandle(usize);

impl SocketHandle {
    /// The socket's slot number in its set.
    #[must_use]
    pub const fn index(self) -> usize {
        self.0
    }
}

#[derive(Clone, Copy, Debug, Default)]
struct Pending {
    dirty: bool,
    changed: bool,
}

/// Sockets in reusable slots with explicit scheduling and observations.
#[derive(Clone, Debug)]
pub struct SocketSet<'a, O = NoSegments> {
    sockets: Vec<Option<Socket<'a, O>>>,
    dirty: VecDeque<SocketHandle>,
    changed: VecDeque<SocketHandle>,
    pending: Vec<Pending>,
    deadlines: BTreeSet<(Instant, SocketHandle)>,
    scheduled: Vec<Option<Instant>>,
    ready: BTreeSet<SocketHandle>,
    served: Option<SocketHandle>,
}

impl<O> Default for SocketSet<'_, O> {
    fn default() -> Self {
        Self {
            sockets: Vec::new(),
            dirty: VecDeque::new(),
            changed: VecDeque::new(),
            pending: Vec::new(),
            deadlines: BTreeSet::new(),
            scheduled: Vec::new(),
            ready: BTreeSet::new(),
            served: None,
        }
    }
}

impl<'a, O: SegmentOptions> SocketSet<'a, O> {
    /// Puts `socket` in the first free slot, or a new one, and returns its
    /// handle. The socket counts as changed and is scheduled again.
    pub fn add(&mut self, socket: Socket<'a, O>) -> SocketHandle {
        let handle = if let Some((index, slot)) = self
            .sockets
            .iter_mut()
            .enumerate()
            .find(|(_, slot)| slot.is_none())
        {
            *slot = Some(socket);
            SocketHandle(index)
        } else {
            let handle = SocketHandle(self.sockets.len());
            self.sockets.push(Some(socket));
            self.pending.push(Pending::default());
            self.scheduled.push(None);
            handle
        };
        self.mark(handle);
        handle
    }

    /// The socket in this slot, if there is one.
    #[must_use]
    pub fn get(&self, handle: SocketHandle) -> Option<&Socket<'a, O>> {
        self.sockets.get(handle.0)?.as_ref()
    }

    /// The socket in this slot, if there is one, for changing. The socket
    /// counts as changed and is scheduled again.
    pub fn get_mut(&mut self, handle: SocketHandle) -> Option<&mut Socket<'a, O>> {
        self.get(handle)?;
        self.mark(handle);
        self.sockets.get_mut(handle.0)?.as_mut()
    }

    /// Takes the socket out of its slot and forgets every pending change,
    /// readiness and deadline it had.
    pub fn remove(&mut self, handle: SocketHandle) -> Option<Socket<'a, O>> {
        let socket = self.sockets.get_mut(handle.0)?.take()?;
        self.dirty.retain(|&queued| queued != handle);
        self.acknowledge_changed(handle);
        if let Some(pending) = self.pending.get_mut(handle.0) {
            *pending = Pending::default();
        }
        self.ready.remove(&handle);
        if let Some(at) = self.scheduled.get_mut(handle.0).and_then(Option::take) {
            self.deadlines.remove(&(at, handle));
        }
        Some(socket)
    }

    /// Every socket with its handle, in slot order.
    pub fn iter(&self) -> impl Iterator<Item = (SocketHandle, &Socket<'a, O>)> {
        self.sockets
            .iter()
            .enumerate()
            .filter_map(|(i, slot)| slot.as_ref().map(|socket| (SocketHandle(i), socket)))
    }

    /// The sockets changed since their change was last acknowledged, in the
    /// order they changed or [`order_changed`](Self::order_changed) put them.
    pub fn changed(&self) -> impl ExactSizeIterator<Item = SocketHandle> + '_ {
        self.changed.iter().copied()
    }

    /// Sorts the changed sockets by `key`.
    pub fn order_changed<K: Ord>(&mut self, mut key: impl FnMut(SocketHandle) -> K) {
        self.changed
            .make_contiguous()
            .sort_unstable_by_key(|&handle| key(handle));
    }

    /// Adds the socket to the changed ones, at the end, unless it is already
    /// there or the slot is empty.
    pub fn mark_changed(&mut self, handle: SocketHandle) {
        if self.get(handle).is_none() {
            return;
        }
        if let Some(pending) = self.pending.get_mut(handle.0)
            && !pending.changed
        {
            pending.changed = true;
            self.changed.push_back(handle);
        }
    }

    /// Takes the socket off the changed ones.
    pub fn acknowledge_changed(&mut self, handle: SocketHandle) {
        if let Some(pending) = self.pending.get_mut(handle.0)
            && pending.changed
        {
            if let Some(index) = self.changed.iter().position(|&queued| queued == handle) {
                self.changed.remove(index);
            }
            pending.changed = false;
        }
    }

    fn mark(&mut self, handle: SocketHandle) {
        if let Some(pending) = self.pending.get_mut(handle.0)
            && !pending.dirty
        {
            pending.dirty = true;
            self.dirty.push_back(handle);
        }
        self.mark_changed(handle);
    }

    /// Asks every socket marked since the last call when it next needs a
    /// poll: now makes it ready, a time sets its deadline.
    pub fn schedule(&mut self, cx: &mut Context) {
        while let Some(handle) = self.dirty.pop_front() {
            if let Some(pending) = self.pending.get_mut(handle.0) {
                pending.dirty = false;
            }
            let Some(socket) = self.get(handle) else {
                continue;
            };
            let at = match socket.poll_at(cx) {
                PollAt::Ingress => {
                    self.ready.remove(&handle);
                    None
                }
                PollAt::Time(at) => {
                    self.ready.remove(&handle);
                    Some(at)
                }
                PollAt::Now => {
                    self.ready.insert(handle);
                    None
                }
            };
            if let Some(scheduled) = self.scheduled.get_mut(handle.0)
                && *scheduled != at
            {
                if let Some(old) = scheduled.take() {
                    self.deadlines.remove(&(old, handle));
                }
                *scheduled = at;
                if let Some(at) = at {
                    self.deadlines.insert((at, handle));
                }
            }
        }
    }

    /// Schedules the marked sockets, makes ready every socket whose deadline
    /// is at or before `now`, and returns how many are ready.
    pub fn prepare(&mut self, cx: &mut Context, now: Instant) -> usize {
        self.schedule(cx);
        while let Some(&(at, handle)) = self.deadlines.first() {
            if at > now {
                break;
            }
            self.deadlines.pop_first();
            if let Some(scheduled) = self.scheduled.get_mut(handle.0) {
                *scheduled = None;
            }
            self.ready.insert(handle);
        }
        self.ready.len()
    }

    /// The ready socket to serve next: the first after the one last
    /// dispatched, wrapping around, so every ready socket gets its turn.
    #[must_use]
    pub fn next_ready(&self) -> Option<SocketHandle> {
        self.served
            .and_then(|after| self.ready.range((Excluded(after), Unbounded)).next())
            .or_else(|| self.ready.first())
            .copied()
    }

    /// Records that `handle` was served, so the next ready socket is the one
    /// after it. If it was `blocked`, nothing changes: it comes next again while
    /// it stays ready.
    pub const fn dispatched(&mut self, handle: SocketHandle, blocked: bool) {
        if !blocked {
            self.served = Some(handle);
        }
    }

    /// Ends a round of dispatching: the next round starts from the first
    /// ready socket.
    pub const fn finish_egress(&mut self) {
        self.served = None;
    }

    /// When a socket next needs a poll: the earliest deadline, or
    /// the clock origin if a socket is ready now. `None` if neither.
    #[must_use]
    pub fn next_deadline(&self) -> Option<Instant> {
        if self.ready.is_empty() {
            self.deadlines.first().map(|&(at, _)| at)
        } else {
            Some(Instant::ZERO)
        }
    }
}

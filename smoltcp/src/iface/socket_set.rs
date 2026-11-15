use crate::iface::Context;
use crate::socket::PollAt;
use crate::socket::tcp::{DispatchMode, NoSegments, SegmentOptions, Socket};
use crate::time::Instant;
use fictionet_core::{AccountId, Backing, Fork, Mem, Table};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Default, Hash)]
pub struct SocketHandle(usize);

impl SocketHandle {
    pub fn index(self) -> usize {
        self.0
    }
}

#[derive(Debug, Fork)]
struct Slot<O> {
    #[fork]
    socket: Option<Socket<O>>,
    changed: bool,
    at: PollAt,
}

/// Accounted slots, with readiness read from each socket's current state.
#[derive(Debug, Fork)]
pub struct SocketSet<O = NoSegments> {
    #[fork]
    slots: Table<Slot<O>>,
    served: Option<SocketHandle>,
}

impl<O: SegmentOptions> SocketSet<O> {
    pub fn new(account: AccountId) -> Self {
        Self {
            slots: Table::new(account),
            served: None,
        }
    }
    #[expect(
        clippy::result_large_err,
        reason = "The caller retains ownership when the account is full"
    )]
    pub fn add<B: Backing>(
        &mut self,
        socket: Socket<O>,
        mem: &mut Mem<B>,
    ) -> Result<SocketHandle, Socket<O>> {
        if let Some((index, slot)) = self
            .slots
            .as_mut_slice()
            .iter_mut()
            .enumerate()
            .find(|(_, slot)| slot.socket.is_none())
        {
            slot.socket = Some(socket);
            slot.changed = true;
            slot.at = PollAt::Ingress;
            return Ok(SocketHandle(index));
        }
        let handle = SocketHandle(self.slots.len());
        let slot = Slot {
            socket: None,
            changed: true,
            at: PollAt::Ingress,
        };
        if self.slots.push(mem, slot).is_err() {
            return Err(socket);
        }
        let Some(slot) = self.slots.as_mut_slice().get_mut(handle.0) else {
            return Err(socket);
        };
        slot.socket = Some(socket);
        Ok(handle)
    }
    pub fn get(&self, handle: SocketHandle) -> Option<&Socket<O>> {
        self.slots.as_slice().get(handle.0)?.socket.as_ref()
    }
    pub fn get_mut(&mut self, handle: SocketHandle) -> Option<&mut Socket<O>> {
        let slot = self.slots.as_mut_slice().get_mut(handle.0)?;
        slot.changed = true;
        slot.socket.as_mut()
    }
    pub fn remove(&mut self, handle: SocketHandle) -> Option<Socket<O>> {
        let slot = self.slots.as_mut_slice().get_mut(handle.0)?;
        slot.changed = false;
        slot.at = PollAt::Ingress;
        slot.socket.take()
    }
    pub fn iter(&self) -> impl Iterator<Item = (SocketHandle, &Socket<O>)> {
        self.slots
            .as_slice()
            .iter()
            .enumerate()
            .filter_map(|(index, slot)| {
                slot.socket
                    .as_ref()
                    .map(|socket| (SocketHandle(index), socket))
            })
    }
    pub fn changed(&self) -> impl Iterator<Item = SocketHandle> + '_ {
        self.slots
            .as_slice()
            .iter()
            .enumerate()
            .filter_map(|(index, slot)| {
                (slot.changed && slot.socket.is_some()).then_some(SocketHandle(index))
            })
    }
    pub fn mark_changed(&mut self, handle: SocketHandle) {
        if let Some(slot) = self.slots.as_mut_slice().get_mut(handle.0) {
            slot.changed = true;
        }
    }
    pub fn acknowledge_changed(&mut self, handle: SocketHandle) {
        if let Some(slot) = self.slots.as_mut_slice().get_mut(handle.0) {
            slot.changed = false;
        }
    }
    pub fn schedule<I>(&mut self, cx: &mut Context<I>) {
        for slot in self.slots.as_mut_slice() {
            slot.at = slot.socket.as_ref().map_or(PollAt::Ingress, |socket| {
                socket.poll_at(cx, DispatchMode::All)
            });
        }
    }
    pub fn prepare<I>(&mut self, cx: &mut Context<I>, now: Instant) -> usize {
        cx.set_now(now);
        self.schedule(cx);
        for slot in self.slots.as_mut_slice() {
            if matches!(slot.at, PollAt::Time(at) if at <= now) {
                slot.at = PollAt::Now;
            }
        }
        self.slots
            .as_slice()
            .iter()
            .filter(|slot| slot.at == PollAt::Now)
            .count()
    }
    pub fn next_ready(&self) -> Option<SocketHandle> {
        let mut ready = self
            .slots
            .as_slice()
            .iter()
            .enumerate()
            .filter_map(|(index, slot)| (slot.at == PollAt::Now).then_some(SocketHandle(index)));
        self.served
            .and_then(|after| ready.clone().find(|handle| *handle > after))
            .or_else(|| ready.next())
    }
    pub fn dispatched(&mut self, handle: SocketHandle, blocked: bool) {
        if !blocked {
            self.served = Some(handle);
        }
    }
    pub fn finish_egress(&mut self) {
        self.served = None;
    }
    pub fn next_deadline(&self) -> Option<Instant> {
        self.slots
            .as_slice()
            .iter()
            .filter_map(|slot| match slot.at {
                PollAt::Ingress => None,
                PollAt::Time(at) => Some(at),
                PollAt::Now => Some(Instant::ZERO),
            })
            .min()
    }
    pub fn dispose<B: Backing>(mut self, mem: &mut Mem<B>) {
        while let Some(mut slot) = self.slots.pop() {
            if let Some(socket) = slot.socket.take() {
                socket.dispose(mem);
            }
        }
        self.slots.free(mem);
    }
}

//! Received buffers, retained until the application takes them.

use fictionet_core::{AccountId, Backing, Buffer, Fork, Mem, Packet, Table};

pub(crate) const SMALL: usize = 128;

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Full;

#[derive(Debug, Fork)]
pub(crate) struct RxStore {
    capacity: usize,
    unread: usize,
    account: AccountId,
    #[fork]
    ready: Table<Option<Buffer>>,
    #[fork]
    waiting: Table<(usize, Buffer)>,
}

/// Shares a range, releasing the spans outside it. No payload is copied.
pub(crate) fn part<B: Backing>(
    mem: &mut Mem<B>,
    source: &Buffer,
    start: usize,
    len: usize,
    account: AccountId,
) -> Option<Buffer> {
    if start.checked_add(len)? > source.len() {
        return None;
    }
    let mut kept = mem.share(source, account)?;
    if start != 0 {
        let Some(rest) = mem.split(&mut kept, start) else {
            mem.free(kept);
            return None;
        };
        mem.free(kept);
        kept = rest;
    }
    if len < kept.len() {
        let Some(rest) = mem.split(&mut kept, len) else {
            mem.free(kept);
            return None;
        };
        mem.free(rest);
    }
    Some(kept)
}

impl RxStore {
    pub(crate) fn new(capacity: usize, account: AccountId) -> Self {
        Self {
            capacity,
            unread: 0,
            account,
            ready: Table::new(account),
            waiting: Table::new(account),
        }
    }
    pub(crate) fn capacity(&self) -> usize {
        self.capacity
    }
    pub(crate) fn len(&self) -> usize {
        self.unread
    }
    pub(crate) fn is_empty(&self) -> bool {
        self.unread == 0
    }
    pub(crate) fn window(&self) -> usize {
        self.capacity.saturating_sub(self.unread)
    }
    pub(crate) fn chunks(&self) -> impl Iterator<Item = &Buffer> {
        self.unread()
            .chain(self.waiting.as_slice().iter().map(|(_, buffer)| buffer))
    }
    pub(crate) fn unread(&self) -> impl Iterator<Item = &Buffer> {
        self.ready.as_slice().iter().flatten()
    }
    pub(crate) fn held<B: Backing>(&self, mem: &Mem<B>) -> usize {
        self.chunks().fold(
            self.ready.charged().saturating_add(self.waiting.charged()),
            |sum, buffer| sum.saturating_add(mem.charged(buffer)),
        )
    }
    pub(crate) fn clear<B: Backing>(&mut self, mem: &mut Mem<B>) {
        while let Some(entry) = self.ready.pop() {
            if let Some(buffer) = entry {
                mem.free(buffer);
            }
        }
        while let Some((_, buffer)) = self.waiting.pop() {
            mem.free(buffer);
        }
        core::mem::replace(&mut self.ready, Table::new(self.account)).free(mem);
        core::mem::replace(&mut self.waiting, Table::new(self.account)).free(mem);
        self.unread = 0;
    }
    pub(crate) fn end_at<B: Backing>(&mut self, end: usize, mem: &mut Mem<B>) {
        let mut index = self.waiting.len();
        while let Some(previous) = index.checked_sub(1) {
            index = previous;
            if let Some((at, buffer)) = self.waiting.as_mut_slice().get_mut(index) {
                if *at >= end {
                    if let Some((_, buffer)) = self.waiting.swap_remove(index) {
                        mem.free(buffer);
                    }
                } else {
                    buffer.chop(buffer.len().saturating_sub(end.saturating_sub(*at)));
                }
            }
        }
    }
    pub(crate) fn insert<B: Backing>(
        &mut self,
        offset: usize,
        payload: &Packet<()>,
        start: usize,
        len: usize,
        mem: &mut Mem<B>,
    ) -> Result<(), Full> {
        let end = offset.checked_add(len).ok_or(Full)?;
        if end > self.window() || start.checked_add(len).ok_or(Full)? > payload.len() {
            return Err(Full);
        }
        let before = self.waiting.len();
        let mut at = offset;
        let mut sources = payload.parts().peekable();
        let mut source_start = 0usize;
        let result = (|| {
            while at < end {
                while let Some(stop) = self.waiting.as_slice().iter().find_map(|(held, buffer)| {
                    let stop = held.saturating_add(buffer.len());
                    (*held <= at && at < stop).then_some(stop)
                }) {
                    at = stop;
                }
                if at >= end {
                    break;
                }
                let stop = self
                    .waiting
                    .as_slice()
                    .iter()
                    .filter_map(|(held, _)| (*held > at).then_some(*held))
                    .min()
                    .unwrap_or(end)
                    .min(end);
                let wanted = start.checked_add(at.saturating_sub(offset)).ok_or(Full)?;
                let source = loop {
                    let source = *sources.peek().ok_or(Full)?;
                    let source_end = source_start.checked_add(source.len()).ok_or(Full)?;
                    if wanted < source_end {
                        break source;
                    }
                    source_start = source_end;
                    sources.next();
                };
                let skip = wanted.checked_sub(source_start).ok_or(Full)?;
                let stop = stop.min(
                    at.checked_add(source.len().saturating_sub(skip))
                        .ok_or(Full)?,
                );
                let buffer =
                    part(mem, source, skip, stop.saturating_sub(at), self.account).ok_or(Full)?;
                if let Err((_, buffer)) = self.waiting.push(mem, (at, buffer)) {
                    mem.free(buffer);
                    return Err(Full);
                }
                at = stop;
            }
            Ok(())
        })();
        if result.is_err() {
            while self.waiting.len() > before {
                if let Some((_, buffer)) = self.waiting.pop() {
                    mem.free(buffer);
                }
            }
        }
        result
    }
    pub(crate) fn take_contiguous(&mut self) -> Option<Buffer> {
        let index = self
            .waiting
            .as_slice()
            .iter()
            .position(|(at, _)| *at == 0)?;
        let (_, buffer) = self.waiting.swap_remove(index)?;
        for (at, _) in self.waiting.as_mut_slice() {
            *at = at.saturating_sub(buffer.len());
        }
        Some(buffer)
    }
    pub(crate) fn commit<B: Backing>(
        &mut self,
        buffer: Buffer,
        mem: &mut Mem<B>,
    ) -> Result<(), Buffer> {
        if buffer.is_empty() {
            mem.free(buffer);
            return Ok(());
        }
        if buffer.len() > self.window() || !mem.adopt(&buffer, self.account) {
            return Err(buffer);
        }
        let len = buffer.len();
        if self.ready.push(mem, None).is_err() {
            return Err(buffer);
        }
        let Some(place) = self.ready.as_mut_slice().last_mut() else {
            return Err(buffer);
        };
        *place = Some(buffer);
        self.unread = self.unread.saturating_add(len);
        Ok(())
    }
    pub(crate) fn pop<B: Backing>(&mut self, most: usize, mem: &mut Mem<B>) -> Option<Buffer> {
        if most == 0 {
            return None;
        }
        let entry = self.ready.as_mut_slice().first_mut()?;
        let front = entry.as_mut()?;
        let whole = front.len() <= most;
        let buffer = if whole {
            entry.take()?
        } else {
            let tail = mem.split(front, most)?;
            entry.replace(tail)?
        };
        self.unread = self.unread.saturating_sub(buffer.len());
        if whole {
            self.ready.as_mut_slice().rotate_left(1);
            self.ready.pop();
        }
        Some(buffer)
    }
    pub(crate) fn rewrite<B: Backing>(
        &mut self,
        mem: &mut Mem<B>,
        mut f: impl FnMut(Buffer, usize, &mut Mem<B>) -> Option<Buffer>,
    ) {
        for index in 0..self.ready.len() {
            let Some(chunk) = self
                .ready
                .as_mut_slice()
                .get_mut(index)
                .and_then(Option::take)
            else {
                continue;
            };
            self.unread = self.unread.saturating_sub(chunk.len());
            if let Some(chunk) = f(chunk, self.window(), mem) {
                if chunk.len() <= self.window() && mem.adopt(&chunk, self.account) {
                    self.unread = self.unread.saturating_add(chunk.len());
                    if let Some(place) = self.ready.as_mut_slice().get_mut(index) {
                        *place = Some(chunk);
                    }
                } else {
                    mem.free(chunk);
                }
            }
        }
        // Keep stream order after a hook drops a piece.
        let mut next = 0usize;
        for index in 0..self.ready.len() {
            if self
                .ready
                .as_slice()
                .get(index)
                .is_some_and(Option::is_some)
            {
                if let Some(tail) = self.ready.as_mut_slice().get_mut(next..)
                    && let Some(entry) = tail.get_mut(index.saturating_sub(next))
                {
                    let buffer = entry.take();
                    if let Some(place) = tail.first_mut() {
                        *place = buffer;
                    }
                }
                next = next.saturating_add(1);
            }
        }
        while self.ready.len() > next {
            self.ready.pop();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec::Vec;
    use fictionet_core::Size;

    #[test]
    fn fragmented_overlaps_keep_first_arrivals_without_copying() -> Result<(), &'static str> {
        for width in [1, 17, 128, 512] {
            let mut mem = Mem::heap(1 << 20);
            let account = mem.open(mem.root(), 1 << 19).ok_or("account")?;
            let input: Vec<_> = (0..1025).map(|index| (index % 251) as u8).collect();
            let mut conflict = input.clone();
            for byte in conflict.get_mut(128..512).ok_or("overlap")? {
                *byte = byte.wrapping_add(1);
            }
            let mut packets = [Packet::new((), mem.root()), Packet::new((), mem.root())];
            for (packet, bytes) in packets.iter_mut().zip([&input, &conflict]) {
                for bytes in bytes.chunks(width) {
                    let size = Size::fitting(bytes.len()).ok_or("size")?;
                    let mut buffer = mem.grant(mem.root(), size).ok_or("buffer")?;
                    assert_eq!(mem.append(&mut buffer, bytes), bytes.len());
                    packet.push_back(&mut mem, buffer).map_err(|_| "chain")?;
                }
            }
            let [original, conflict] = packets;
            let mut store = RxStore::new(input.len(), account);
            store
                .insert(128, &original, 128, 768, &mut mem)
                .map_err(|_| "middle")?;
            store
                .insert(0, &conflict, 0, 512, &mut mem)
                .map_err(|_| "overlap")?;
            store
                .insert(896, &original, 896, 129, &mut mem)
                .map_err(|_| "tail")?;
            assert_eq!(store.held(&mem), mem.used(account));
            assert!(store.chunks().all(|buffer| mem.bytes_mut(buffer).is_none()));
            original.free(&mut mem);
            conflict.free(&mut mem);
            while let Some(buffer) = store.take_contiguous() {
                store.commit(buffer, &mut mem).map_err(|_| "commit")?;
            }
            let mut received = Vec::new();
            while let Some(buffer) = store.pop(37, &mut mem) {
                received.extend_from_slice(mem.bytes(&buffer));
                mem.free(buffer);
            }
            assert_eq!(received, input);
            store.clear(&mut mem);
            assert_eq!(mem.used(mem.root()), 0);
            assert!(mem.audit().is_ok());
        }
        Ok(())
    }

    #[test]
    fn a_chain_refused_partway_keeps_no_partial_payload() -> Result<(), &'static str> {
        let mut mem = Mem::heap(1 << 20);
        let account = mem.open(mem.root(), 512).ok_or("account")?;
        let mut packet = Packet::new((), mem.root());
        for byte in 0..64 {
            let mut buffer = mem.grant(mem.root(), Size::Small).ok_or("buffer")?;
            assert_eq!(mem.append(&mut buffer, &[byte]), 1);
            packet.push_back(&mut mem, buffer).map_err(|_| "chain")?;
        }
        let mut store = RxStore::new(packet.len(), account);
        assert!(store.insert(0, &packet, 0, packet.len(), &mut mem).is_err());
        assert!(store.chunks().next().is_none());
        assert!(store.take_contiguous().is_none());
        assert!(packet.parts().all(|buffer| mem.bytes_mut(buffer).is_some()));
        store
            .insert(0, &packet, 0, 1, &mut mem)
            .map_err(|_| "retry")?;
        let buffer = store.take_contiguous().ok_or("first byte")?;
        assert_eq!(
            mem.bytes(&buffer),
            packet
                .parts()
                .next()
                .map(|part| mem.bytes(part))
                .ok_or("source")?
        );
        mem.free(buffer);
        store.clear(&mut mem);
        packet.free(&mut mem);
        assert_eq!(mem.used(mem.root()), 0);
        assert!(mem.audit().is_ok());
        Ok(())
    }

    #[test]
    fn out_of_order_overlaps_preserve_the_first_bytes_and_release_charges()
    -> Result<(), &'static str> {
        let mut mem = Mem::heap(1 << 20);
        let account = mem.open(mem.root(), 1 << 19).ok_or("account")?;
        let input = [31; 512];
        let mut payload = mem.grant(mem.root(), Size::Large).ok_or("payload")?;
        assert_eq!(mem.append(&mut payload, &input), input.len());
        let mut packet = Packet::new((), mem.root());
        packet.push_back(&mut mem, payload).map_err(|_| "chain")?;
        let payload = packet;
        let mut store = RxStore::new(input.len(), account);
        store
            .insert(256, &payload, 256, 256, &mut mem)
            .map_err(|_| "tail")?;
        store
            .insert(128, &payload, 128, 256, &mut mem)
            .map_err(|_| "overlap")?;
        store
            .insert(0, &payload, 0, 256, &mut mem)
            .map_err(|_| "head")?;
        let held = store.held(&mem);
        assert_eq!(held, mem.used(account));
        store
            .insert(0, &payload, 0, input.len(), &mut mem)
            .map_err(|_| "duplicate")?;
        assert_eq!(store.held(&mem), held);
        payload.free(&mut mem);
        while let Some(contiguous) = store.take_contiguous() {
            store.commit(contiguous, &mut mem).map_err(|_| "commit")?;
        }
        let mut received = Vec::new();
        while let Some(buffer) = store.pop(37, &mut mem) {
            received.extend_from_slice(mem.bytes(&buffer));
            mem.free(buffer);
        }
        assert_eq!(received.as_slice(), input.as_slice());
        store.clear(&mut mem);
        assert_eq!(mem.used(account), 0);
        assert!(mem.audit().is_ok());
        Ok(())
    }

    #[test]
    fn an_exhausted_account_rejects_without_changing_its_buffers() -> Result<(), &'static str> {
        let mut mem = Mem::heap(1 << 20);
        let account = mem.open(mem.root(), 512).ok_or("account")?;
        let mut payload = mem.grant(mem.root(), Size::Small).ok_or("payload")?;
        mem.append(&mut payload, &[1]);
        let mut packet = Packet::new((), mem.root());
        packet.push_back(&mut mem, payload).map_err(|_| "chain")?;
        let payload = packet;
        let mut store = RxStore::new(1 << 18, account);
        let mut at = 1usize;
        while store.insert(at, &payload, 0, 1, &mut mem).is_ok() {
            at = at.checked_add(2).ok_or("offset")?;
        }
        let used = mem.used(account);
        let held = store.chunks().count();
        assert!(held > 0);
        assert!(store.insert(0, &payload, 0, 1, &mut mem).is_err());
        assert_eq!(mem.used(account), used);
        assert_eq!(store.chunks().count(), held);
        assert!(store.take_contiguous().is_none());
        store.clear(&mut mem);
        payload.free(&mut mem);
        assert_eq!(mem.used(account), 0);
        assert!(mem.audit().is_ok());
        Ok(())
    }
}

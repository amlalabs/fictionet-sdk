//! Received buffers, retained until the application takes them.

use fictionet_core::{AccountId, Backing, Buffer, Fork, Mem};

pub const SEGMENTS: usize = 64;
pub(crate) const SLOT: usize = 2048;
pub(crate) const SMALL: usize = 128;

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Full;

#[derive(Debug, Fork)]
pub(crate) struct RxStore {
    capacity: usize,
    unread: usize,
    account: AccountId,
    #[fork]
    ready: [Option<Buffer>; SEGMENTS],
    #[fork]
    waiting: [Option<(usize, Buffer)>; SEGMENTS],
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
            ready: [const { None }; SEGMENTS],
            waiting: [const { None }; SEGMENTS],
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
        self.ready
            .iter()
            .flatten()
            .chain(self.waiting.iter().flatten().map(|(_, buffer)| buffer))
    }
    pub(crate) fn unread(&self) -> impl Iterator<Item = &Buffer> {
        self.ready.iter().flatten()
    }
    pub(crate) fn held<B: Backing>(&self, mem: &Mem<B>) -> usize {
        self.chunks().fold(0usize, |sum, buffer| {
            sum.saturating_add(mem.charged(buffer))
        })
    }
    pub(crate) fn clear<B: Backing>(&mut self, mem: &mut Mem<B>) {
        for entry in &mut self.ready {
            if let Some(buffer) = entry.take() {
                mem.free(buffer);
            }
        }
        for entry in &mut self.waiting {
            if let Some((_, buffer)) = entry.take() {
                mem.free(buffer);
            }
        }
        self.unread = 0;
    }
    pub(crate) fn end_at<B: Backing>(&mut self, end: usize, mem: &mut Mem<B>) {
        for entry in &mut self.waiting {
            if let Some((at, buffer)) = entry {
                if *at >= end {
                    if let Some((_, buffer)) = entry.take() {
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
        payload: &Buffer,
        start: usize,
        len: usize,
        mem: &mut Mem<B>,
    ) -> Result<(), Full> {
        let end = offset.checked_add(len).ok_or(Full)?;
        if end > self.window() || start.checked_add(len).ok_or(Full)? > payload.len() {
            return Err(Full);
        }
        let mut pending: [Option<(usize, Buffer)>; SEGMENTS] = [const { None }; SEGMENTS];
        let mut at = offset;
        let result = (|| {
            for place in &mut pending {
                while let Some(stop) = self.waiting.iter().flatten().find_map(|(held, buffer)| {
                    let stop = held.saturating_add(buffer.len());
                    (*held <= at && at < stop).then_some(stop)
                }) {
                    at = stop;
                }
                if at >= end {
                    return Ok(());
                }
                let stop = self
                    .waiting
                    .iter()
                    .flatten()
                    .filter_map(|(held, _)| (*held > at).then_some(*held))
                    .min()
                    .unwrap_or(end)
                    .min(end);
                let buffer = part(
                    mem,
                    payload,
                    start.checked_add(at.saturating_sub(offset)).ok_or(Full)?,
                    stop.saturating_sub(at),
                    self.account,
                )
                .ok_or(Full)?;
                *place = Some((at, buffer));
                at = stop;
            }
            if at < end { Err(Full) } else { Ok(()) }
        })();
        let needed = pending.iter().flatten().count();
        let held = self.chunks().count();
        if result.is_err() || held.saturating_add(needed) > SEGMENTS {
            for (_, buffer) in pending.into_iter().flatten() {
                mem.free(buffer);
            }
            return Err(Full);
        }
        let mut free = self.waiting.iter_mut().filter(|entry| entry.is_none());
        for prepared in pending.into_iter().flatten() {
            if let Some(place) = free.next() {
                *place = Some(prepared);
            } else {
                mem.free(prepared.1);
                return Err(Full);
            }
        }
        Ok(())
    }
    pub(crate) fn take_contiguous(&mut self) -> Option<Buffer> {
        let place = self
            .waiting
            .iter_mut()
            .find(|entry| entry.as_ref().is_some_and(|(at, _)| *at == 0))?;
        let (_, buffer) = place.take()?;
        for (at, _) in self.waiting.iter_mut().flatten() {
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
        if buffer.len() > self.window() {
            return Err(buffer);
        }
        let Some(place) = self.ready.iter_mut().find(|entry| entry.is_none()) else {
            return Err(buffer);
        };
        if !mem.adopt(&buffer, self.account) {
            return Err(buffer);
        }
        self.unread = self.unread.saturating_add(buffer.len());
        *place = Some(buffer);
        Ok(())
    }
    pub(crate) fn pop<B: Backing>(&mut self, most: usize, mem: &mut Mem<B>) -> Option<Buffer> {
        if most == 0 {
            return None;
        }
        let entry = self.ready.iter_mut().find(|entry| entry.is_some())?;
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
            self.ready.rotate_left(1);
        }
        Some(buffer)
    }
    pub(crate) fn rewrite<B: Backing>(
        &mut self,
        mem: &mut Mem<B>,
        mut f: impl FnMut(Buffer, usize, &mut Mem<B>) -> Option<Buffer>,
    ) {
        for index in 0..SEGMENTS {
            let Some(chunk) = self.ready.get_mut(index).and_then(Option::take) else {
                continue;
            };
            self.unread = self.unread.saturating_sub(chunk.len());
            if let Some(chunk) = f(chunk, self.window(), mem) {
                if chunk.len() <= self.window() && mem.adopt(&chunk, self.account) {
                    self.unread = self.unread.saturating_add(chunk.len());
                    if let Some(place) = self.ready.get_mut(index) {
                        *place = Some(chunk);
                    }
                } else {
                    mem.free(chunk);
                }
            }
        }
        // Keep the readable sequence at the beginning after a hook drops a piece.
        let mut next = 0;
        for index in 0..SEGMENTS {
            if self.ready.get(index).is_some_and(Option::is_some) {
                self.ready.swap(next, index);
                next = next.saturating_add(1);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fictionet_core::Size;

    #[test]
    fn out_of_order_overlaps_preserve_the_first_bytes_and_release_charges()
    -> Result<(), &'static str> {
        let mut mem = Mem::heap(1 << 20);
        let account = mem.open(mem.root(), 1 << 19).ok_or("account")?;
        let input = [31; 512];
        let mut payload = mem.grant(mem.root(), Size::Large).ok_or("payload")?;
        assert_eq!(mem.append(&mut payload, &input), input.len());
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
        mem.free(payload);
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
    fn full_store_rejects_without_changing_its_buffers() -> Result<(), &'static str> {
        let mut mem = Mem::heap(1 << 20);
        let account = mem.open(mem.root(), 1 << 19).ok_or("account")?;
        let mut payload = mem.grant(mem.root(), Size::Small).ok_or("payload")?;
        mem.append(&mut payload, &[1]);
        let mut store = RxStore::new(SEGMENTS * 4, account);
        for at in (1..).step_by(2).take(SEGMENTS) {
            store
                .insert(at, &payload, 0, 1, &mut mem)
                .map_err(|_| "insert")?;
        }
        let used = mem.used(account);
        assert!(store.insert(0, &payload, 0, 1, &mut mem).is_err());
        assert_eq!(mem.used(account), used);
        assert_eq!(store.chunks().count(), SEGMENTS);
        assert!(store.take_contiguous().is_none());
        store.clear(&mut mem);
        mem.free(payload);
        assert_eq!(mem.used(account), 0);
        assert!(mem.audit().is_ok());
        Ok(())
    }
}

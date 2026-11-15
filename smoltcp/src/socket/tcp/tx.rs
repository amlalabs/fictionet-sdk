//! Application buffers retained until acknowledged.

use super::rx::{SEGMENTS, SLOT, SMALL, part};
use fictionet_core::{AccountId, Backing, Buffer, Fork, Mem, Size};
use std::ops::Range;

pub const HEADROOM: usize = 120;

#[derive(Debug, Fork)]
pub(crate) struct TxStore {
    capacity: usize,
    queued: usize,
    account: AccountId,
    #[fork]
    chunks: [Option<Buffer>; SEGMENTS],
}

impl TxStore {
    pub(crate) fn new(capacity: usize, account: AccountId) -> Self {
        Self {
            capacity,
            queued: 0,
            account,
            chunks: [const { None }; SEGMENTS],
        }
    }
    pub(crate) fn capacity(&self) -> usize {
        self.capacity
    }
    pub(crate) fn len(&self) -> usize {
        self.queued
    }
    pub(crate) fn is_empty(&self) -> bool {
        self.queued == 0
    }
    pub(crate) fn window(&self) -> usize {
        self.capacity.saturating_sub(self.queued)
    }
    pub(crate) fn chunks(&self) -> impl Iterator<Item = &Buffer> {
        self.chunks.iter().flatten()
    }
    pub(crate) fn held<B: Backing>(&self, mem: &Mem<B>) -> usize {
        self.chunks().fold(0usize, |sum, buffer| {
            sum.saturating_add(mem.charged(buffer))
        })
    }
    pub(crate) fn clear<B: Backing>(&mut self, mem: &mut Mem<B>) {
        for entry in &mut self.chunks {
            if let Some(buffer) = entry.take() {
                mem.free(buffer);
            }
        }
        self.queued = 0;
    }
    pub(crate) fn push<B: Backing>(
        &mut self,
        buffer: Buffer,
        mem: &mut Mem<B>,
    ) -> Result<(), Buffer> {
        if buffer.len() > self.window() || mem.holder(&buffer).is_none() {
            return Err(buffer);
        }
        if buffer.is_empty() {
            mem.free(buffer);
            return Ok(());
        }
        let len = buffer.len();
        if len < SMALL
            && let Some(last) = self.chunks.iter_mut().flatten().last()
            && mem.tailroom(last) >= len
            && mem.append_view(last, buffer.view()) == len
        {
            mem.free(buffer);
            self.queued = self.queued.saturating_add(len);
            return Ok(());
        }
        if self.chunks.iter().all(Option::is_some) && self.join(mem).is_err() {
            return Err(buffer);
        }
        let Some(place) = self.chunks.iter_mut().find(|entry| entry.is_none()) else {
            return Err(buffer);
        };
        if !mem.adopt(&buffer, self.account) {
            return Err(buffer);
        }
        self.queued = self.queued.saturating_add(len);
        *place = Some(buffer);
        Ok(())
    }
    fn join<B: Backing>(&mut self, mem: &mut Mem<B>) -> Result<(), ()> {
        let pair = self
            .chunks
            .windows(2)
            .enumerate()
            .filter_map(|(index, pair)| {
                let first = pair.first()?.as_ref()?;
                let second = pair.get(1)?.as_ref()?;
                let len = first.len().checked_add(second.len())?;
                (len <= SLOT).then_some((index, len))
            })
            .min_by_key(|(_, len)| *len);
        let (index, len) = pair.ok_or(())?;
        let size = Size::fitting(len).ok_or(())?;
        let mut joined = mem.grant(self.account, size).ok_or(())?;
        let Some(pair) = self.chunks.get_mut(index..index.saturating_add(2)) else {
            mem.free(joined);
            return Err(());
        };
        for buffer in pair.iter().flatten() {
            if mem.append_view(&mut joined, buffer.view()) != buffer.len() {
                mem.free(joined);
                return Err(());
            }
        }
        for entry in pair.iter_mut() {
            if let Some(buffer) = entry.take() {
                mem.free(buffer);
            }
        }
        if let Some(place) = pair.first_mut() {
            *place = Some(joined);
        }
        // Close the vacant second slot while preserving stream order.
        if let Some(tail) = self.chunks.get_mut(index.saturating_add(1)..) {
            tail.rotate_left(1);
        }
        Ok(())
    }
    fn locate(&self, mut offset: usize) -> Option<(usize, usize)> {
        for (index, buffer) in self
            .chunks
            .iter()
            .enumerate()
            .filter_map(|(index, entry)| entry.as_ref().map(|buffer| (index, buffer)))
        {
            if offset < buffer.len() {
                return Some((index, offset));
            }
            offset = offset.saturating_sub(buffer.len());
        }
        None
    }
    pub(crate) fn bytes<'a, B: Backing>(
        &self,
        offset: usize,
        len: usize,
        mem: &'a Mem<B>,
    ) -> &'a [u8] {
        let Some((index, at)) = self.locate(offset) else {
            return &[];
        };
        let Some(buffer) = self.chunks.get(index).and_then(Option::as_ref) else {
            return &[];
        };
        mem.bytes(buffer)
            .get(at..buffer.len().min(at.saturating_add(len)))
            .unwrap_or(&[])
    }
    pub(crate) fn piece(&mut self, offset: usize, len: usize) -> Option<Piece<'_>> {
        let (index, at) = self.locate(offset)?;
        let buffer = self.chunks.get_mut(index)?.as_mut()?;
        let end = buffer.len().min(at.saturating_add(len));
        if at == end {
            return None;
        }
        Some(Piece {
            buffer,
            range: at..end,
            probe: false,
        })
    }
    pub(crate) fn ack<B: Backing>(&mut self, mut bytes: usize, mem: &mut Mem<B>) {
        bytes = bytes.min(self.queued);
        self.queued = self.queued.saturating_sub(bytes);
        while bytes != 0 {
            let Some(entry) = self.chunks.first_mut() else {
                break;
            };
            let Some(front) = entry.as_mut() else {
                break;
            };
            let consumed = bytes.min(front.len());
            bytes = bytes.saturating_sub(consumed);
            if consumed == front.len() {
                if let Some(buffer) = entry.take() {
                    mem.free(buffer);
                }
                self.chunks.rotate_left(1);
            } else {
                front.skip(consumed);
            }
        }
    }
}

/// One retained buffer's payload range, lent for an emission.
#[derive(Debug)]
pub struct Piece<'a> {
    buffer: &'a mut Buffer,
    range: Range<usize>,
    pub(super) probe: bool,
}

impl Piece<'_> {
    pub fn is_probe(&self) -> bool {
        self.probe
    }
    pub fn len(&self) -> usize {
        self.range.len()
    }
    pub fn is_empty(&self) -> bool {
        self.range.is_empty()
    }
    pub fn bytes<'a, B: Backing>(&self, mem: &'a Mem<B>) -> &'a [u8] {
        mem.bytes(self.buffer)
            .get(self.range.clone())
            .unwrap_or(&[])
    }
    /// Shares just this payload range with its output account.
    pub fn share<B: Backing>(&self, mem: &mut Mem<B>, account: AccountId) -> Option<Buffer> {
        part(
            mem,
            self.buffer,
            self.range.start,
            self.range.len(),
            account,
        )
    }
    /// Writes a header in unique headroom, then shares the complete packet.
    /// Shared storage is refused before the writer is called.
    pub fn in_place<B: Backing>(
        &mut self,
        mem: &mut Mem<B>,
        account: AccountId,
        header: usize,
        write: impl FnOnce(&mut [u8]),
    ) -> Option<Buffer> {
        if self.range != (0..self.buffer.len())
            || header > HEADROOM
            || mem.headroom(self.buffer) < header
        {
            return None;
        }
        mem.bytes_mut(self.buffer)?;
        let zeros = [0; HEADROOM];
        if !mem.prepend(self.buffer, zeros.get(..header)?) {
            return None;
        }
        if let Some(bytes) = mem.bytes_mut(self.buffer) {
            write(bytes);
        }
        let packet = mem.share(self.buffer, account);
        self.buffer.skip(header);
        packet
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fictionet_core::Heap;

    fn payload(mem: &mut Mem<Heap>, bytes: &[u8]) -> Result<Buffer, &'static str> {
        let mut buffer = mem.grant(mem.root(), Size::Large).ok_or("payload")?;
        if !mem.leave_front(&mut buffer, HEADROOM) || mem.append(&mut buffer, bytes) != bytes.len()
        {
            mem.free(buffer);
            return Err("payload space");
        }
        Ok(buffer)
    }

    #[test]
    fn merging_and_acknowledging_preserve_stream_order() -> Result<(), &'static str> {
        let mut mem = Mem::heap(1 << 20);
        let account = mem.open(mem.root(), 1 << 19).ok_or("account")?;
        let input = [73; 256];
        let mut store = TxStore::new(1 << 18, account);
        for _ in 0..SEGMENTS {
            let buffer = payload(&mut mem, &input)?;
            store.push(buffer, &mut mem).map_err(|_| "push")?;
        }
        let short = [84; 32];
        let buffer = payload(&mut mem, &short)?;
        store.push(buffer, &mut mem).map_err(|_| "coalesce")?;
        let buffer = payload(&mut mem, &input)?;
        store.push(buffer, &mut mem).map_err(|_| "join")?;
        let expected = input
            .into_iter()
            .cycle()
            .take(SEGMENTS * input.len())
            .chain(short)
            .chain(input);
        assert!(
            store
                .chunks()
                .flat_map(|buffer| mem.bytes(buffer))
                .copied()
                .eq(expected)
        );
        assert_eq!(store.held(&mem), mem.used(account));
        let before = store.len();
        store.ack(37, &mut mem);
        assert_eq!(store.len().checked_add(37), Some(before));
        assert!(
            store
                .bytes(0, usize::MAX, &mem)
                .iter()
                .all(|byte| input.contains(byte))
        );
        store.ack(usize::MAX, &mut mem);
        assert!(store.is_empty());
        assert_eq!(mem.used(account), 0);
        assert!(mem.audit().is_ok());
        Ok(())
    }

    #[test]
    fn in_place_headers_preserve_payload_and_refuse_shared_storage() -> Result<(), &'static str> {
        let mut mem = Mem::heap(16384);
        let root = mem.root();
        let input = [28; 256];
        let mut store = TxStore::new(4096, root);
        let buffer = payload(&mut mem, &input)?;
        store.push(buffer, &mut mem).map_err(|_| "push")?;
        let mut piece = store.piece(0, input.len()).ok_or("piece")?;
        let packet = piece
            .in_place(&mut mem, root, 8, |bytes| {
                if let Some(header) = bytes.get_mut(..8) {
                    header.fill(0xff);
                }
            })
            .ok_or("header")?;
        assert_eq!(mem.bytes(&packet).get(8..), Some(input.as_slice()));
        assert_eq!(piece.bytes(&mem), input.as_slice());
        let mut called = false;
        assert!(
            piece
                .in_place(&mut mem, root, 8, |_| {
                    called = true;
                })
                .is_none()
        );
        assert!(!called);
        mem.free(packet);
        store.clear(&mut mem);
        assert!(mem.audit().is_ok());
        Ok(())
    }
}

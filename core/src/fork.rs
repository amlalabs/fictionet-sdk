//! Copying a world: the memory, and every machine that lives in it.
//!
//! A [`Buffer`](crate::Buffer) is not `Clone`: two handles to one buffer
//! would give it back twice. The one copy of a handle that is right is
//! the one made together with a copy of the memory, where the same id
//! names the copied bytes. [`Fork`] is that copy, and only the allocator
//! starts one, in [`Mem::fork`](crate::Mem::fork) and
//! [`Mem::fork_onto`](crate::Mem::fork_onto).

use std::collections::VecDeque;

/// A world being copied. Only the allocator makes one, while it copies
/// itself, so [`Fork::fork`] runs nowhere else.
pub struct Forking {
    _allocator_only: (),
}

impl Forking {
    pub(crate) fn new() -> Self {
        Forking {
            _allocator_only: (),
        }
    }
}

/// A machine, or a value that holds buffers, that is copied with its
/// world. The copy keeps every buffer id, and in the copy of the memory
/// each id names the copy of its bytes. From then on the two worlds share
/// nothing.
///
/// `#[derive(Fork)]` writes it: a field marked `#[fork]` is forked, and
/// every other field is cloned. A machine marks the fields that hold
/// buffers and the machines inside it. Plain values are only `Clone`.
///
/// A second buffer inside one world is made with
/// [`Buffer::copy`](crate::Buffer::copy), not with this.
pub trait Fork: Sized {
    /// The copy of this value that the copy of its world holds.
    fn fork(&self, forking: &Forking) -> Self;
}

impl<T: Fork> Fork for Option<T> {
    fn fork(&self, forking: &Forking) -> Option<T> {
        self.as_ref().map(|value| value.fork(forking))
    }
}

impl<T: Fork, const N: usize> Fork for [T; N] {
    fn fork(&self, forking: &Forking) -> [T; N] {
        self.each_ref().map(|value| value.fork(forking))
    }
}

/// The copy has the same room, so it grows at the calls its original does.
impl<T: Fork> Fork for Vec<T> {
    fn fork(&self, forking: &Forking) -> Vec<T> {
        let mut copy = Vec::with_capacity(self.capacity());
        copy.extend(self.iter().map(|value| value.fork(forking)));
        copy
    }
}

/// The copy has the same room, so it grows at the calls its original does.
impl<T: Fork> Fork for VecDeque<T> {
    fn fork(&self, forking: &Forking) -> VecDeque<T> {
        let mut copy = VecDeque::with_capacity(self.capacity());
        copy.extend(self.iter().map(|value| value.fork(forking)));
        copy
    }
}

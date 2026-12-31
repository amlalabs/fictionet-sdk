//! A branch changes only the blocks of comments it writes to. Lookups and
//! iteration use the blocks. Only the caller asking for all comments as one
//! slice needs a contiguous copy.

use alloc::boxed::Box;
use alloc::vec::Vec;
use core::ops::{Index, IndexMut};

use crate::Comment;
use crate::shared::{Ref, Shared};

const BLOCK: usize = 128;

#[cfg(target_has_atomic = "ptr")]
type Snapshot = once_cell::race::OnceBox<Vec<Comment>>;
#[cfg(not(target_has_atomic = "ptr"))]
type Snapshot = core::cell::OnceCell<Box<Vec<Comment>>>;

#[derive(Clone, Debug, Default)]
pub(crate) struct Comments {
    blocks: Shared<Vec<Shared<Vec<Comment>>>>,
    snapshot: Ref<Snapshot>,
}

impl PartialEq for Comments {
    fn eq(&self, other: &Self) -> bool {
        self.blocks == other.blocks
    }
}

impl Eq for Comments {}

impl Comments {
    pub fn len(&self) -> usize {
        self.blocks
            .last()
            .map_or(0, |last| (self.blocks.len() - 1) * BLOCK + last.len())
    }

    pub fn as_slice(&self) -> &[Comment] {
        match self.blocks.as_slice() {
            [] => &[],
            [block] => block,
            _ => self
                .snapshot
                .get_or_init(|| Box::new(self.iter().cloned().collect())),
        }
    }

    pub fn iter(&self) -> impl DoubleEndedIterator<Item = &Comment> {
        self.blocks.iter().flat_map(|block| block.iter())
    }

    pub fn iter_mut(&mut self) -> impl Iterator<Item = &mut Comment> {
        self.writable()
            .iter_mut()
            .flat_map(|block| block.iter_mut())
    }

    pub fn get(&self, i: usize) -> Option<&Comment> {
        self.blocks.get(i / BLOCK)?.get(i % BLOCK)
    }

    pub fn get_mut(&mut self, i: usize) -> Option<&mut Comment> {
        self.writable().get_mut(i / BLOCK)?.get_mut(i % BLOCK)
    }

    pub fn push(&mut self, comment: Comment) {
        let blocks = self.writable();
        if let Some(last) = blocks.last_mut()
            && last.len() < BLOCK
        {
            last.push(comment);
        } else {
            let mut block = Vec::with_capacity(BLOCK);
            block.push(comment);
            blocks.push(block.into());
        }
    }

    fn writable(&mut self) -> &mut Vec<Shared<Vec<Comment>>> {
        if Ref::strong_count(&self.snapshot) > 1 || self.snapshot.get().is_some() {
            self.snapshot = Ref::default();
        }
        &mut self.blocks
    }
}

impl Index<usize> for Comments {
    type Output = Comment;

    fn index(&self, i: usize) -> &Comment {
        &self.blocks[i / BLOCK][i % BLOCK]
    }
}

impl IndexMut<usize> for Comments {
    fn index_mut(&mut self, i: usize) -> &mut Comment {
        &mut self.writable()[i / BLOCK][i % BLOCK]
    }
}

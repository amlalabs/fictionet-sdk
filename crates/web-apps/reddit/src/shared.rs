//! Sites that branch share their collections until one writes to them.

use core::ops::{Deref, DerefMut};

#[cfg(not(target_has_atomic = "ptr"))]
pub(crate) use alloc::rc::Rc as Ref;
#[cfg(target_has_atomic = "ptr")]
pub(crate) use alloc::sync::Arc as Ref;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Shared<T>(Ref<T>);

impl<T> From<T> for Shared<T> {
    fn from(value: T) -> Self {
        Self(Ref::new(value))
    }
}

impl<T> Deref for Shared<T> {
    type Target = T;

    fn deref(&self) -> &T {
        &self.0
    }
}

impl<T: Clone> DerefMut for Shared<T> {
    fn deref_mut(&mut self) -> &mut T {
        Ref::make_mut(&mut self.0)
    }
}

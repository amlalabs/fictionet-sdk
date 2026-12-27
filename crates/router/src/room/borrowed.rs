//! A borrowed slice as a container. It is alone here since Aeneas takes no
//! borrow of a borrow to change.

use super::{Room, sealed};

impl<T> sealed::Sealed for &mut [T] {}
impl<T> Room for &mut [T] {
    type Item = T;
    fn all(&self) -> &[T] {
        self
    }
    fn all_mut(&mut self) -> &mut [T] {
        self
    }
}

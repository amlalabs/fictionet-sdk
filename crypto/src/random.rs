/// A source of random bytes. The caller supplies it, so this crate holds no
/// random state of its own; any `FnMut(&mut [u8])` is one.
pub trait Random {
    /// Fills `out` with random bytes.
    fn fill(&mut self, out: &mut [u8]);
}

impl<F: FnMut(&mut [u8])> Random for F {
    fn fill(&mut self, out: &mut [u8]) {
        self(out);
    }
}

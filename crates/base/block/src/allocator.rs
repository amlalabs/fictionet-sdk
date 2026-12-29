/// The allocator of memory that a program names none for: the global one.
#[cfg(feature = "alloc")]
pub type DefaultAllocator = alloc::alloc::Global;
/// The one value of [`DefaultAllocator`].
#[cfg(feature = "alloc")]
pub const DEFAULT_ALLOCATOR: DefaultAllocator = alloc::alloc::Global;

/// In place of the global allocator, which only the feature `alloc` has. It
/// is no allocator: a program has to name its own.
#[cfg(not(feature = "alloc"))]
#[derive(Clone, Copy, Debug)]
pub struct DefaultAllocator(());
/// The one value of [`DefaultAllocator`].
#[cfg(not(feature = "alloc"))]
pub const DEFAULT_ALLOCATOR: DefaultAllocator = DefaultAllocator(());

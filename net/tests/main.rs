#![allow(missing_docs)]

#[global_allocator]
static ALLOCATOR: tikv_jemallocator::Jemalloc = tikv_jemallocator::Jemalloc;

/// The octets this thread has allocated so far, reallocations included.
///
/// The count is jemalloc's own for the thread. Two readings are equal
/// exactly when the thread allocated nothing between them.
#[allow(
    unsafe_code,
    reason = "jemalloc gives its count as a pointer to the thread's counter"
)]
pub(crate) fn allocated_bytes() -> u64 {
    let counter = tikv_jemalloc_ctl::thread::allocatedp::read()
        .expect("jemalloc counts each thread's octets");
    // SAFETY: called on a live thread, outside any thread-local destructor,
    // so jemalloc's data for the thread is live.
    unsafe { counter.get() }
}

mod suite;

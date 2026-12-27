//! Octets that repeat one block, every repeat in the same memory: 4 GiB of
//! them take the memory of the block and of the pages written after.

use std::fs::{OpenOptions, remove_file};
use std::io::Write;
use std::ops::{Deref, DerefMut};
use std::os::fd::{AsRawFd, RawFd};
use std::ptr::null_mut;

/// A block's octets again and again. A write changes the octets written
/// alone, not the other repeats.
pub struct Repeated {
    start: *mut u8,
    len: usize,
    mapped: usize,
}

impl Repeated {
    /// `len` octets that repeat `block`, a whole number of pages.
    pub fn new(block: &[u8], len: usize) -> Self {
        let name = format!("fictionet-repeated-{}", std::process::id());
        let path = std::env::temp_dir().join(name);
        let mut file = OpenOptions::new()
            .read(true)
            .write(true)
            .create_new(true)
            .open(&path)
            .unwrap();
        remove_file(&path).unwrap();
        file.write_all(block).unwrap();
        let mapped = len.next_multiple_of(block.len());
        let start = map(null_mut(), mapped, libc::MAP_ANONYMOUS, -1);
        let all = Self { start, len, mapped };
        for at in (0..mapped).step_by(block.len()) {
            let repeat = start.wrapping_add(at);
            map(repeat, block.len(), libc::MAP_FIXED, file.as_raw_fd());
        }
        all
    }
}

/// `len` octets of private memory at `at`, or where the system puts them,
/// that start as those of `file`.
#[allow(unsafe_code, reason = "mmap is a libc call")]
fn map(at: *mut u8, len: usize, how: libc::c_int, file: RawFd) -> *mut u8 {
    // SAFETY: with `MAP_FIXED`, `at..at + len` lies in the memory
    // `Repeated::new` mapped before, which nothing has borrowed yet; without,
    // the memory is new.
    let start = unsafe {
        libc::mmap(
            at.cast(),
            len,
            libc::PROT_READ | libc::PROT_WRITE,
            libc::MAP_PRIVATE | libc::MAP_NORESERVE | how,
            file,
            0,
        )
    };
    assert_ne!(
        start,
        libc::MAP_FAILED,
        "{}",
        std::io::Error::last_os_error()
    );
    start.cast()
}

impl Deref for Repeated {
    type Target = [u8];

    #[allow(unsafe_code, reason = "the memory mapped, read as octets")]
    fn deref(&self) -> &[u8] {
        // SAFETY: `len` octets are mapped at `start` until the drop, and only
        // `self` leads to them.
        unsafe { std::slice::from_raw_parts(self.start, self.len) }
    }
}

impl DerefMut for Repeated {
    #[allow(unsafe_code, reason = "the memory mapped, written as octets")]
    fn deref_mut(&mut self) -> &mut [u8] {
        // SAFETY: as in `deref`, and `self` is borrowed alone.
        unsafe { std::slice::from_raw_parts_mut(self.start, self.len) }
    }
}

impl Drop for Repeated {
    #[allow(unsafe_code, reason = "munmap is a libc call")]
    fn drop(&mut self) {
        // SAFETY: the memory is this value's, and no borrow of it is left.
        unsafe { libc::munmap(self.start.cast(), self.mapped) };
    }
}

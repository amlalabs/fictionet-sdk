//! A C stack as a shared library, loaded afresh for each host.
//!
//! The stack keeps its own state in globals, so a fresh copy of the library
//! (`build.rs` makes it) is a fresh stack, whatever hosts ran before it in
//! the process.

#![allow(
    unsafe_code,
    reason = "loads a shared library and looks up its symbols"
)]

use std::alloc::{Layout, alloc_zeroed, dealloc, handle_alloc_error};
use std::ffi::{CStr, CString, c_void};
use std::ptr::NonNull;

use libc::{RTLD_NOLOAD, RTLD_NOW, dlclose, dlerror, dlopen, dlsym};

fn loader_error() -> String {
    // SAFETY: dlerror gives null or a NUL-terminated message.
    let text = unsafe { dlerror() };
    if text.is_null() {
        String::from("unknown")
    } else {
        // SAFETY: non-null, NUL-terminated, alive until the next dl call.
        unsafe { CStr::from_ptr(text) }
            .to_string_lossy()
            .into_owned()
    }
}

/// A shared library, loaded for one host and unloaded when dropped.
pub struct Library {
    handle: *mut c_void,
    path: &'static str,
}

impl Library {
    /// Loads the library at `path`.
    ///
    /// # Panics
    ///
    /// When it is still loaded (its globals would carry the last host's
    /// state) or cannot be loaded.
    #[must_use]
    pub fn load(path: &'static str) -> Self {
        let name = CString::new(path).expect("the library path has no NUL");
        // SAFETY: a NUL-terminated path. RTLD_NOLOAD only asks whether the
        // library is loaded: it must not be, or its globals would carry the
        // last host's state.
        let stale = unsafe { dlopen(name.as_ptr(), RTLD_NOW | RTLD_NOLOAD) };
        if !stale.is_null() {
            // SAFETY: the handle the RTLD_NOLOAD call gave, which took a
            // reference of its own; nothing from it is used.
            unsafe { dlclose(stale) };
            panic!("{path} is still loaded from the last host");
        }
        // SAFETY: as above; the library's initialisers are the C library's.
        let handle = unsafe { dlopen(name.as_ptr(), RTLD_NOW) };
        assert!(!handle.is_null(), "loading {path}: {}", loader_error());
        Self { handle, path }
    }

    /// The function `name` in the library, as `F`.
    ///
    /// # Safety
    ///
    /// `F` is the function pointer type of the C function `name`, and the
    /// pointer is not called after the library is dropped.
    ///
    /// # Panics
    ///
    /// When the library has no `name`.
    #[must_use]
    pub unsafe fn function<F: Copy>(&self, name: &CStr) -> F {
        const {
            assert!(size_of::<F>() == size_of::<*mut c_void>());
        }
        // SAFETY: a live handle and a NUL-terminated name.
        let found = unsafe { dlsym(self.handle, name.as_ptr()) };
        assert!(!found.is_null(), "{} has no {name:?}", self.path);
        // SAFETY: the caller names `F` as the function's type; the sizes
        // match.
        unsafe { std::mem::transmute_copy::<*mut c_void, F>(&found) }
    }
}

impl Drop for Library {
    fn drop(&mut self) {
        // SAFETY: the handle dlopen gave; nothing from the library is used
        // after this.
        unsafe { dlclose(self.handle) };
    }
}

/// The memory of one C host's state, zeroed at the start.
///
/// It is `struct lwip_host` in `lwip/shim.c` or `struct ft_host` in
/// `freertos/shim.c`, of the size and alignment the shim gives. The Rust
/// host owns it and passes it to every shim call.
pub struct Context {
    memory: NonNull<u8>,
    layout: Layout,
}

impl Context {
    /// Zeroed memory of `size` octets aligned to `align`.
    ///
    /// # Panics
    ///
    /// If `size` is 0 or `align` is no power of two.
    #[must_use]
    pub fn new(size: usize, align: usize) -> Self {
        let layout = Layout::from_size_align(size, align)
            .expect("the shim's host size and alignment make a layout");
        assert!(layout.size() > 0, "the shim's host has a size");
        // SAFETY: the layout's size is not zero.
        let memory = unsafe { alloc_zeroed(layout) };
        let memory = NonNull::new(memory).unwrap_or_else(|| handle_alloc_error(layout));
        Self { memory, layout }
    }

    /// The pointer to the host's state every shim call takes.
    #[must_use]
    pub const fn host(&self) -> *mut c_void {
        self.memory.as_ptr().cast()
    }
}

impl Drop for Context {
    fn drop(&mut self) {
        // SAFETY: allocated with this layout in `new`; nothing runs in the
        // library once its host is dropped.
        unsafe { dealloc(self.memory.as_ptr(), self.layout) };
    }
}

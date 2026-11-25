//! A C stack as a shared library, loaded afresh for each host.
//!
//! The stack keeps its state in globals, so a fresh copy of the library
//! (`build.rs` makes it) is a fresh stack, whatever hosts ran before it in
//! the process.

#![allow(
    unsafe_code,
    reason = "loads a shared library and looks up its symbols"
)]

use std::ffi::{CStr, CString, c_char, c_int, c_void};

unsafe extern "C" {
    fn dlopen(file: *const c_char, mode: c_int) -> *mut c_void;
    fn dlsym(handle: *mut c_void, name: *const c_char) -> *mut c_void;
    fn dlclose(handle: *mut c_void) -> c_int;
    fn dlerror() -> *const c_char;
}

const RTLD_NOW: c_int = 2;
const RTLD_NOLOAD: c_int = 4;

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
        assert!(stale.is_null(), "{path} is still loaded from the last host");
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

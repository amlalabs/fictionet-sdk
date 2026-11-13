//! The program's `main`, for the builds of `cargo xtask fv`. OSS Verify
//! links its own driver in place of this one, and this one reads the same
//! input files and gives the same exit statuses for the cases it handles
//! (theorem-labs/oss-verify, docs/build-contract.md, "The driver"):
//!
//! ```text
//! [u16 config word][config bytes][u32 allocation mask][payload]
//! ```
//!
//! Both integers are little-endian. The low 15 bits of the config word give
//! the number of config bytes. The fuzz target runs on the payload
//! `(config[0] & 3) + 1` times, or once with no config bytes. The mask is
//! read and ignored. An OSS-Fuzz test case needs six zero bytes in front.
//!
//! Exit statuses: 0 when every call returned 0 or -1, 2 when the input is
//! refused before the fuzz target runs (a wrong argument count, a file that
//! cannot be read, a file shorter than its header or of 64 MiB or more), 78
//! when a call returned anything else. A panic aborts.

use std::ffi::{CStr, c_char, c_int};

unsafe extern "C" {
    fn LLVMFuzzerTestOneInput(data: *const u8, size: usize) -> c_int;
}

const REFUSED: c_int = 2;
const BAD_RETURN: c_int = 78;
const LIMIT: usize = 64 << 20;

#[unsafe(no_mangle)]
extern "C" fn main(argc: c_int, argv: *const *const c_char) -> c_int {
    if argc != 2 {
        return REFUSED;
    }
    // SAFETY: the C runtime passes argc strings in argv.
    let path = unsafe { CStr::from_ptr(*argv.add(1)) };
    let Ok(path) = path.to_str() else {
        return REFUSED;
    };
    let Ok(file) = std::fs::read(path) else {
        return REFUSED;
    };
    if file.len() >= LIMIT || file.len() < 6 {
        return REFUSED;
    }
    let word = u16::from_le_bytes([file[0], file[1]]);
    let config_len = usize::from(word & 0x7fff);
    let Some(payload_at) = (2 + config_len).checked_add(4) else {
        return REFUSED;
    };
    if file.len() < payload_at {
        return REFUSED;
    }
    let config = &file[2..2 + config_len];
    let runs = config.first().map_or(1, |c| usize::from(c & 3) + 1);
    let payload = &file[payload_at..];
    for _ in 0..runs {
        // SAFETY: `payload` is valid for its length for the whole call.
        let status = unsafe { LLVMFuzzerTestOneInput(payload.as_ptr(), payload.len()) };
        println!("{status}");
        if status != 0 && status != -1 {
            return BAD_RETURN;
        }
    }
    0
}

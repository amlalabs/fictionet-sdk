//! Start-up, output and the depth of the call stack, on a Cortex-M and on
//! Linux.

#[cfg(target_os = "none")]
mod on {
    use core::arch::{asm, global_asm};

    global_asm!(
        ".section .text.reset,\"ax\"",
        ".global reset",
        ".thumb_func",
        "reset:",
        "bl start",
        "1: b 1b"
    );

    unsafe extern "C" {
        static mut _data: u32;
        static _edata: u32;
        static _data_load: u32;
        static mut _bss: u32;
        static _ebss: u32;
        fn app();
    }

    /// Turns the floating point unit on, fills the static memory and runs the
    /// program.
    #[unsafe(no_mangle)]
    unsafe extern "C" fn start() {
        // SAFETY: nothing else runs yet, and the linker script gives the ends.
        unsafe {
            (0xE000_ED88 as *mut u32).write_volatile(0xF << 20);
            let (mut to, mut from) = (&raw mut _data, &raw const _data_load);
            while to.cast_const() < &raw const _edata {
                to.write_volatile(from.read_volatile());
                (to, from) = (to.add(1), from.add(1));
            }
            let mut to = &raw mut _bss;
            while to.cast_const() < &raw const _ebss {
                to.write_volatile(0);
                to = to.add(1);
            }
            app();
        }
    }

    unsafe fn semihost(op: usize, arg: usize) {
        // SAFETY: QEMU's semihosting calls, with what the caller passes.
        unsafe { asm!("bkpt #0xAB", inlateout("r0") op => _, in("r1") arg) };
    }

    pub fn print(text: &str) {
        for byte in text.bytes() {
            // SAFETY: SYS_WRITEC reads one octet.
            unsafe { semihost(3, (&raw const byte) as usize) };
        }
    }

    pub fn exit(ok: bool) -> ! {
        // SAFETY: SYS_EXIT with ADP_Stopped_ApplicationExit, or an error.
        unsafe { semihost(0x18, if ok { 0x20026 } else { 0x20023 }) };
        loop {}
    }
}

#[cfg(not(target_os = "none"))]
mod on {
    #[link(name = "c")]
    unsafe extern "C" {
        fn write(fd: i32, from: *const u8, len: usize) -> isize;
        #[link_name = "exit"]
        fn leave(code: i32) -> !;
        fn app();
    }

    #[unsafe(no_mangle)]
    extern "C" fn main() -> i32 {
        // SAFETY: the program's own function.
        unsafe { app() };
        0
    }

    pub fn print(text: &str) {
        // SAFETY: `text` is that long.
        unsafe { write(1, text.as_ptr(), text.len()) };
    }

    pub fn exit(ok: bool) -> ! {
        // SAFETY: ends the process.
        unsafe { leave(i32::from(!ok)) }
    }
}

pub use on::{exit, print};

/// Standard output, or the console of QEMU.
pub struct Out;

impl core::fmt::Write for Out {
    fn write_str(&mut self, text: &str) -> core::fmt::Result {
        print(text);
        Ok(())
    }
}

const PAINT: u32 = 0xA5A5_5A5A;

/// Runs `f`, and gives the bytes of stack it used below its caller: of the
/// `below` bytes painted before, those from the lowest one that changed.
#[inline(never)]
pub fn stack_of<T>(below: usize, f: impl FnOnce() -> T) -> (T, usize) {
    #[inline(never)]
    fn paint(from: usize, to: usize) {
        let mut at = from;
        while at < to {
            // SAFETY: free stack, below every frame in use.
            unsafe { (at as *mut u32).write_volatile(PAINT) };
            at += 4;
        }
    }
    /// Keeps `f`'s frame out of this function's, above the painted stack.
    #[inline(never)]
    fn call<T>(f: impl FnOnce() -> T) -> T {
        f()
    }
    let mark = 0u32;
    let top = (&raw const mark) as usize & !3;
    let floor = top - below;
    // The frame of `paint` itself is in the last 256 bytes.
    paint(floor, top - 256);
    let out = call(f);
    let mut at = floor;
    // SAFETY: the stack painted above.
    while at < top - 256 && unsafe { (at as *const u32).read_volatile() } == PAINT {
        at += 4;
    }
    assert!(at > floor, "more stack was used than painted");
    (out, top - at)
}

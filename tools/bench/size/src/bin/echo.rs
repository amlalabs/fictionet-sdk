//! The firmware whose size is measured. Its network card is a pretend one: four
//! registers and two frame buffers. It is only built, not run.
#![no_std]
#![no_main]

use fictionet_size_bench::{Card, Echo, Memory, Peaks, Receive, Run, Transmit};

#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    loop {}
}

/// The registers: the time in milliseconds, the length of the frame received,
/// the length to send, and random octets.
const REGISTERS: *mut u32 = 0x4000_0000 as *mut u32;

fn read(n: usize) -> u32 {
    // SAFETY: a register of the pretend card.
    unsafe { REGISTERS.add(n).read_volatile() }
}

fn write(n: usize, value: u32) {
    // SAFETY: as in `read`.
    unsafe { REGISTERS.add(n).write_volatile(value) };
}

struct Rx([u8; 1514]);
struct Tx([u8; 1514], usize);

impl Receive for Rx {
    fn first(&self) -> Option<&[u8]> {
        let len = read(1) as usize;
        if len == 0 { None } else { self.0.get(..len) }
    }
    fn release(&mut self) {
        write(1, 0);
    }
}

impl Transmit for Tx {
    fn room(&mut self, len: usize) -> Option<&mut [u8]> {
        self.1 = len;
        if read(2) == 0 {
            self.0.get_mut(..len)
        } else {
            None
        }
    }
    fn send(&mut self) {
        write(2, self.1 as u32);
    }
}

struct AsIs;

impl Run for AsIs {
    fn run<T>(&self, _: &mut usize, f: impl FnOnce() -> T) -> T {
        f()
    }
}

#[unsafe(no_mangle)]
extern "C" fn app() {
    let (mut rx, mut tx) = (Rx([0; 1514]), Tx([0; 1514], 0));
    let mut card = Card {
        rx: &mut rx,
        tx: &mut tx,
    };
    let mut memory = Memory::NEW;
    let mut peaks = Peaks::default();
    let random = || {
        let mut octets = [0; 32];
        for octet in &mut octets {
            *octet = read(3) as u8;
        }
        octets
    };
    let now = || i64::from(read(0));
    let Some(mut echo) = Echo::new(&mut memory, &AsIs, &mut peaks, random, now(), &mut card) else {
        return;
    };
    loop {
        echo.turn(&AsIs, &mut peaks, now(), &mut card);
    }
}

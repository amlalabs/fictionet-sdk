//! The echo program on lwIP 2.1.3, which `lwip/echo.c` writes with lwIP's raw
//! API. The echoes run in lwIP's callbacks, so inside the poll.

use core::ffi::c_void;
use core::marker::PhantomData;

use crate::{Card, MAC, Peaks, Receive, Run, Transmit};

type Send = extern "C" fn(*mut c_void, u16) -> *mut u8;

unsafe extern "C" {
    fn lwip_echo_new(mac: *const u8, seed: u32, ms: u32, card: *mut c_void, send: Send);
    fn lwip_echo_input(ms: u32, frame: *const u8, len: u16, card: *mut c_void, send: Send);
    fn lwip_echo_poll(ms: u32, card: *mut c_void, send: Send);
}

/// Room for a frame of `len` octets, or null; with `len` 0, sends what was
/// written there.
extern "C" fn send<T: Transmit>(card: *mut c_void, len: u16) -> *mut u8 {
    // SAFETY: `turn` lends lwIP this card for the call.
    let tx = unsafe { &mut *card.cast::<T>() };
    if len == 0 {
        tx.send();
        return core::ptr::null_mut();
    }
    tx.room(len.into())
        .map_or(core::ptr::null_mut(), <[u8]>::as_mut_ptr)
}

/// Nothing: lwIP keeps its state in static memory of its own.
pub struct Memory<'a>(PhantomData<&'a ()>);

impl Memory<'_> {
    pub const NEW: Self = Self(PhantomData);
}

pub struct Echo<'a>(PhantomData<&'a ()>);

impl<'a> Echo<'a> {
    /// Port 7 of TCP and UDP on 10.0.0.1 and fe80::1. Called once.
    pub fn new<R: Receive, T: Transmit>(
        _: &'a mut Memory<'a>,
        run: &impl Run,
        peaks: &mut Peaks,
        random: impl Fn() -> [u8; 32],
        ms: i64,
        card: &mut Card<'_, R, T>,
    ) -> Option<Self> {
        let seed = u32::from_le_bytes(*random().first_chunk().unwrap_or(&[0; 4]));
        let tx = core::ptr::from_mut(card.tx).cast();
        // SAFETY: `new` runs once, MAC has the six octets read, and lwIP calls
        // `send` with `tx` only during the call.
        run.run(&mut peaks.new, || unsafe {
            lwip_echo_new(MAC.as_ptr(), seed, ms as u32, tx, send::<T>);
        });
        Some(Self(PhantomData))
    }

    pub fn turn<R: Receive, T: Transmit>(
        &mut self,
        run: &impl Run,
        peaks: &mut Peaks,
        ms: i64,
        card: &mut Card<'_, R, T>,
    ) {
        run.run(&mut peaks.poll, || {
            let (ms, tx) = (ms as u32, core::ptr::from_mut(card.tx).cast());
            while let Some(frame) = card.rx.first() {
                // SAFETY: lwIP copies the frame and calls `send` with `tx` only
                // during the call.
                unsafe { lwip_echo_input(ms, frame.as_ptr(), frame.len() as u16, tx, send::<T>) };
                card.rx.release();
            }
            // SAFETY: as above.
            unsafe { lwip_echo_poll(ms, tx, send::<T>) };
        });
    }
}

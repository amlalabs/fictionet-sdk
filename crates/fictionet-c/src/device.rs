//! `fnet_device_t` as the stack's [`Device`]: each call of the trait is
//! one callback.

use fictionet_net::phy::{Device as RustDevice, DeviceCapabilities, Medium};
use fictionet_net::time::Instant;

use crate::error::Code;
use crate::types::{DoneFn, MEDIUM_ETHERNET, MEDIUM_IP, ReceiveFn, TransmitFn};

/// A C device, checked: every callback present and a known medium.
pub struct Device {
    user: *mut core::ffi::c_void,
    capabilities: DeviceCapabilities,
    receive: ReceiveFn,
    release: DoneFn,
    transmit: TransmitFn,
    send: DoneFn,
}

impl Device {
    /// The device `d` describes.
    ///
    /// # Safety
    ///
    /// Until this value is dropped, each callback of `d` keeps the contract
    /// `fictionet.h` states for it: `receive` gives null or a frame valid
    /// for reads of the length it writes, until `release`; `transmit`
    /// gives null or storage valid for writes of `len` octets, until
    /// `send`; neither storage is touched by anything else meanwhile.
    pub unsafe fn new(d: &crate::types::Device) -> Result<Self, Code> {
        let medium = match d.medium {
            MEDIUM_IP => Medium::Ip,
            MEDIUM_ETHERNET => Medium::Ethernet,
            _ => return Err(Code::Argument),
        };
        let (Some(receive), Some(release), Some(transmit), Some(send)) =
            (d.receive, d.release, d.transmit, d.send)
        else {
            return Err(Code::Argument);
        };
        Ok(Self {
            user: d.user,
            capabilities: DeviceCapabilities {
                medium,
                max_transmission_unit: d.mtu,
                loopback: d.loopback != 0,
            },
            receive,
            release,
            transmit,
            send,
        })
    }
}

impl Device {
    /// Whether the medium is Ethernet.
    pub fn ethernet(&self) -> bool {
        self.capabilities.medium == Medium::Ethernet
    }
}

impl RustDevice for Device {
    fn capabilities(&self) -> DeviceCapabilities {
        self.capabilities
    }

    fn receive(&mut self, timestamp: Instant) -> Option<&[u8]> {
        let mut len = 0;
        // SAFETY: the callback is the C program's, called with its own
        // `user` and a place for the length, as `new`'s contract says.
        let frame = unsafe { (self.receive)(self.user, timestamp.total_micros(), &raw mut len) };
        if frame.is_null() {
            return None;
        }
        if !crate::args::fits::<u8>(len) {
            self.release();
            return None;
        }
        // SAFETY: by `new`'s contract the frame is valid for reads of `len`
        // octets until `release`, which only a later call of `self`
        // (borrowed mutably for as long as the slice lives) makes.
        Some(unsafe { core::slice::from_raw_parts(frame, len) })
    }

    fn release(&mut self) {
        // SAFETY: the C program's callback with its own `user`.
        unsafe { (self.release)(self.user) }
    }

    fn transmit(&mut self, timestamp: Instant, len: usize) -> Option<&mut [u8]> {
        if !crate::args::fits::<u8>(len) {
            return None;
        }
        // SAFETY: the C program's callback with its own `user`.
        let room = unsafe { (self.transmit)(self.user, timestamp.total_micros(), len) };
        if room.is_null() {
            return None;
        }
        // SAFETY: by `new`'s contract the storage is valid for writes of
        // `len` octets until `send`, which only a later call of `self`
        // makes, and nothing else touches it. It is zeroed first, so every
        // octet the slice holds is initialized.
        unsafe {
            room.write_bytes(0, len);
            Some(core::slice::from_raw_parts_mut(room, len))
        }
    }

    fn send(&mut self) {
        // SAFETY: the C program's callback with its own `user`.
        unsafe { (self.send)(self.user) }
    }
}

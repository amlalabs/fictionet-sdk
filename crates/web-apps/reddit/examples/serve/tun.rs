//! A TUN device of Linux as the network card of a [`Net`](fictionet_net::Net).

use std::io;
use std::os::fd::AsFd;
use std::path::Path;

use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::time::{Duration, Instant};
use nix::errno::Errno;
use nix::poll::{PollFd, PollFlags, PollTimeout, poll};
use tappers::Interface;

/// The longest packet, as Linux has it for a new device.
const MTU: usize = 1500;

pub struct Tun {
    device: tappers::Tun,
    /// The packet that is being received, and its length.
    received: [u8; MTU],
    length: Option<usize>,
    /// The packet that is being sent, and its length.
    sent: [u8; MTU],
    sent_length: usize,
}

impl Tun {
    /// The device `name`, which is there already.
    pub fn open(name: &str) -> io::Result<Self> {
        // Opening one that is not there would make it, or ask for the right to.
        if !Path::new("/sys/class/net").join(name).exists() {
            return Err(io::Error::new(io::ErrorKind::NotFound, "no such device"));
        }
        let mut device = tappers::Tun::new_named(Interface::new(name)?)?;
        device.set_nonblocking(true)?;
        Ok(Self {
            device,
            received: [0; MTU],
            length: None,
            sent: [0; MTU],
            sent_length: 0,
        })
    }

    /// Waits until a packet arrives, at most `delay`.
    pub fn wait(&self, delay: Option<Duration>) -> io::Result<()> {
        let timeout = delay.map_or(PollTimeout::NONE, |delay| {
            let millis = delay.total_micros().div_ceil(1000);
            PollTimeout::try_from(millis).unwrap_or(PollTimeout::MAX)
        });
        match poll(
            &mut [PollFd::new(self.device.as_fd(), PollFlags::POLLIN)],
            timeout,
        ) {
            Ok(_) | Err(Errno::EINTR) => Ok(()),
            Err(error) => Err(error.into()),
        }
    }
}

impl Device for Tun {
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ip,
            max_transmission_unit: MTU,
            loopback: false,
        }
    }

    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        if self.length.is_none() {
            self.length = self.device.recv(&mut self.received).ok();
        }
        self.received.get(..self.length?)
    }

    fn release(&mut self) {
        self.length = None;
    }

    fn transmit(&mut self, _: Instant, length: usize) -> Option<&mut [u8]> {
        self.sent_length = length;
        self.sent.get_mut(..length)
    }

    fn send(&mut self) {
        // One that Linux does not take is lost, as on any network.
        let _ = self.device.send(&self.sent[..self.sent_length]);
    }
}

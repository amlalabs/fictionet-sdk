//! The device under an interface.

use fictionet_core::Time;

/// What kind of packets a device carries.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Medium {
    /// Ethernet packets, as a network card or a TAP interface has them.
    #[default]
    Ethernet,
    /// Bare IP packets, as a TUN interface has them.
    Ip,
}

/// What a device carries: the answer of [`Device::capabilities`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct DeviceCapabilities {
    /// The kind of its packets.
    pub medium: Medium,
    /// The longest packet it takes, in bytes. For Ethernet its header of 14
    /// bytes counts, so an ordinary card has 1514.
    pub max_transmission_unit: usize,
    /// Whether it hands the network's own packets back to it. `false` for
    /// anything that leads to other machines.
    pub loopback: bool,
}

impl DeviceCapabilities {
    /// The longest IP packet the device takes: without the Ethernet header.
    #[must_use]
    pub const fn ip_mtu(&self) -> usize {
        match self.medium {
            Medium::Ethernet => self.max_transmission_unit.saturating_sub(14),
            Medium::Ip => self.max_transmission_unit,
        }
    }
}

/// Carries packets between a network and the outside. Write one for your network
/// card, a TUN or TAP interface, or a queue.
///
/// The network calls it during a poll. The device keeps the packets and lends
/// them out, so nothing is copied on the way:
///
/// - **Receiving.** [`receive`](Self::receive) lends the oldest packet that has
///   arrived. The network reads it and calls [`release`](Self::release), and the
///   device forgets it.
/// - **Sending.** [`transmit`](Self::transmit) lends an empty buffer. The network
///   writes a packet into it and calls [`send`](Self::send), and the device sends
///   it.
///
/// An Ethernet packet starts with its header and has no checksum at the end. Short
/// ones need no filling up: the network does that.
///
/// No call may wait. With nothing to give, `receive` and `transmit` answer `None`.
///
/// # Example
///
/// A TUN interface of Linux: a file from which each read gives one packet, and to
/// which each write sends one. Open it so that a read does not wait.
///
/// ```
/// use std::io::{Read, Write};
///
/// # use fictionet_stack::device::{Device, DeviceCapabilities, Medium};
/// # use fictionet_core::Time;
/// // `Device`, `DeviceCapabilities` and `Medium` are in `phy`, `Time` is in `time`.
///
/// const MTU: usize = 1500;
///
/// struct Tun<F> {
///     file: F,
///     /// The packet that `receive` lends, and its length. 0: none.
///     arrived: [u8; MTU],
///     arrived_len: usize,
///     /// The buffer that `transmit` lends, and its length.
///     leaving: [u8; MTU],
///     leaving_len: usize,
/// }
///
/// impl<F: Read + Write> Device for Tun<F> {
///     fn capabilities(&self) -> DeviceCapabilities {
///         DeviceCapabilities {
///             medium: Medium::Ip,
///             max_transmission_unit: MTU,
///             loopback: false,
///         }
///     }
///
///     fn receive(&mut self, _: Time) -> Option<&[u8]> {
///         if self.arrived_len == 0 {
///             self.arrived_len = self.file.read(&mut self.arrived).unwrap_or(0);
///         }
///         match self.arrived_len {
///             0 => None,
///             n => Some(&self.arrived[..n]),
///         }
///     }
///
///     fn release(&mut self) {
///         self.arrived_len = 0;
///     }
///
///     fn transmit(&mut self, _: Time, len: usize) -> Option<&mut [u8]> {
///         self.leaving_len = len;
///         self.leaving.get_mut(..len)
///     }
///
///     fn send(&mut self) {
///         // A packet that can't be sent is lost, as on any network.
///         let _ = self.file.write(&self.leaving[..self.leaving_len]);
///     }
/// }
/// # let packets = std::io::Cursor::new(vec![7; 20]);
/// # let mut tun = Tun { file: packets, arrived: [0; MTU], arrived_len: 0, leaving: [0; MTU], leaving_len: 0 };
/// # assert_eq!(tun.receive(Time::ZERO), Some(&[7; 20][..]));
/// # tun.release();
/// # assert_eq!(tun.receive(Time::ZERO), None);
/// # tun.transmit(Time::ZERO, 3).unwrap().fill(1);
/// # tun.send();
/// # assert_eq!(tun.file.get_ref()[20..], [1; 3]);
/// ```
pub trait Device {
    /// What the device carries. The network asks once, when it is made, and the
    /// answer has to stay true.
    fn capabilities(&self) -> DeviceCapabilities;

    /// Lends the oldest packet that has arrived, or answers `None`. It gives the
    /// same packet until [`release`](Self::release).
    fn receive(&mut self, timestamp: Time) -> Option<&[u8]>;

    /// Forgets the packet that the last [`receive`](Self::receive) lent.
    fn release(&mut self);

    /// Lends exactly `len` bytes to write a packet into. They may hold anything.
    ///
    /// Answer `None` when the device can't take a packet now: the network tries
    /// again at a later poll. After `Some`, the device has to be able to send
    /// the packet. If [`send`](Self::send) does not follow, nothing is sent.
    ///
    /// Every packet of at most
    /// [`max_transmission_unit`](DeviceCapabilities::max_transmission_unit)
    /// bytes must get `Some` at some time. While a device refuses a packet, the
    /// packets behind it wait too, short ones included, so a device that refuses
    /// long packets for ever stops the network.
    fn transmit(&mut self, timestamp: Time, len: usize) -> Option<&mut [u8]>;

    /// Sends the packet written into the buffer that the last
    /// [`transmit`](Self::transmit) lent.
    fn send(&mut self);
}

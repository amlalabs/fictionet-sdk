#![no_std]
#![allow(
    clippy::expl_impl_clone_on_copy,
    reason = "A derived clone of a type with an Option field calls Option's clone, which Aeneas leaves as an axiom."
)]

//! Frames: one Ethernet frame, as it crosses between the link and whatever is
//! under it, a wire to another host's link or the user's device code.
//!
//! A [`Frame`] has the destination, the source, the 802.1Q tag when there is
//! one, and what follows them, with no FCS. A field's value is the octets of
//! its frame field read big-endian.
//!
//! IEEE 802.3 clause 3.1.1 fixes the fields; RFC 894 and RFC 2464 section 3
//! fix the frames that carry IP, and RFC 826 the frames that carry ARP.

// Each type is the one of its name in `Link.Eth` (`rfc/link/Link/Spec/Wire.lean`,
// `Mac` in `Interface.lean` beside it), field for field; the RFC text for each
// field is there.

/// A frame as the device hands it to the link: its octets on the medium.
///
/// IEEE 802.3 clause 3.1.1: a frame is its octets on the medium, from the
/// destination address to the end of the data, with no FCS. The link reads
/// them in place.
#[derive(Clone, Copy, Debug)]
pub struct Wire<B> {
    /// `bytes`: the frame's octets.
    pub bytes: B,
}

/// What the link asks of the device under it with a frame it sends, and
/// answers it for a frame it takes: nothing.
///
/// The link writes a frame's octets into the device's buffer, and the
/// device has nothing to hear back about a frame it handed up.
#[derive(Clone, Copy, Debug)]
pub struct Device;

/// A MAC address, 48 bits (IEEE 802.3 clause 3.2.3): six octets in the order
/// they are sent.
pub type Mac = [u8; 6];

/// Tag control information, the 802.1Q tag's priority and VLAN (IEEE 802.1Q
/// clause 9.6).
#[derive(Clone, Copy, Debug)]
pub struct Tci {
    /// `pcp`: Priority Code Point, 3 bits, so below 8.
    pub pcp: u8,
    /// `dei`: Drop Eligible Indicator, 1 bit.
    pub dei: bool,
    /// `vid`: VLAN identifier, 12 bits, so below 4096. VID 0 carries
    /// priority information with no VLAN identifier (IEEE 802.1Q table 9-2).
    pub vid: u16,
}

/// What follows the address and tag fields.
///
/// The Length/Type field says which: values from 1536 (0x0600) up are a type,
/// values up to 1500 a length (IEEE 802.3 clause 3.2.6).
#[derive(Clone, Copy, Debug)]
pub enum Payload<B> {
    /// `typed`: Length/Type is a type, at least 1536.
    ///
    /// `data` is the MAC client data with whatever pad the sender added: "This
    /// padding is not part of the IP packet and is not included in the total
    /// length field of the IP header" (RFC 894), so only the client can tell it
    /// apart.
    Typed {
        /// `etherType`: 0x0800 for IPv4 (RFC 894), 0x0806 for ARP (RFC
        /// 826), 0x86DD for IPv6 (RFC 2464 section 3).
        ether_type: u16,
        /// `data`: the MAC client data.
        data: B,
    },
    /// `llc`: Length/Type is a length, at most 1500.
    ///
    /// `data` is exactly the indicated octets of MAC client data, the pad
    /// removed (IEEE 802.3 clauses 3.2.6 and 3.2.8).
    Llc {
        /// `data`: the LLC data.
        data: B,
    },
}

/// One Ethernet frame.
#[derive(Copy, Debug)]
pub struct Frame<B> {
    /// `dst`: the Destination Address field (IEEE 802.3 clause 3.2.3).
    pub dst: Mac,
    /// `src`: the Source Address field (IEEE 802.3 clause 3.2.3).
    pub src: Mac,
    /// `tag`: the C-tag's control information, when the outer Length/Type
    /// was 0x8100 (IEEE 802.1Q clause 9.3).
    pub tag: Option<Tci>,
    /// `payload`: what follows.
    pub payload: Payload<B>,
}

// Clones written out as copies: a derived clone would call `Option`'s clone,
// which Aeneas's library leaves as an axiom.

impl<B: Copy> Clone for Frame<B> {
    fn clone(&self) -> Self {
        *self
    }
}

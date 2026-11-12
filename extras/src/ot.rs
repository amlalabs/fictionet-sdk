//! Vendor profiles of the PLCs and other OT devices most exposed on the
//! internet: what each model says it is, how its memory is laid out, which
//! ports it serves, and how its TCP/IP stack answers.
//!
//! Core's [`devices`](fictionet::stdlib::devices) module simulates a
//! controller, an RTU, a relay or an HMI with no vendor in it. A profile
//! fills core's typed slots for one real model: an
//! [`Identity`](fictionet::stdlib::devices::identity::Identity), a memory
//! [`Layout`](fictionet::stdlib::devices::memory::Layout), a
//! [`plc::Config`](fictionet::stdlib::devices::plc::Config), a Modbus
//! [`MemoryMap`](fictionet::stdlib::devices::modbus::MemoryMap), a
//! [`CipIdentity`](fictionet::stdlib::devices::enip::CipIdentity), and the
//! [`Look`](fictionet::stdlib::devices::station::Look) of its stack. Its
//! `station` puts the device's views on the device's ports with that look.
//! The world keeps the program, the field wiring and the process; a
//! profile only says what the device is.
//!
//! ```
//! use std::sync::Arc;
//! use fictionet::stdlib::devices::{plc::{Plc, Scan}, process::{shared, Tank}};
//! use fictionet::stdlib::world::net::Host;
//! use fictionet_extras::ot::{Unit, schneider::M221};
//!
//! # fictionet::block_on(fictionet::lab(fictionet::Seed::from_u64(1), |fcx| async move {
//! let unit = Unit { serial: "8B21C4".into(), nic: [0x21, 0xc4, 0x07], ..Unit::default() };
//! let model = M221::Ce16T;
//! // The world's program and wiring; the profile's identity and memory.
//! let plc = shared(Plc::<Tank>::new(model.config(&unit), |_: &mut Scan<'_>| {}, ()));
//! let host = model.station(&fcx, &unit, plc).host(Host::new("pump-plc"));
//! # drop(host);
//! # fcx.cancel();
//! # Ok(()) }))?;
//! # Ok::<(), fictionet::Error>(())
//! ```
//!
//! Every value cites its source in a comment. Where the research found no
//! source, the comment says the value is not confirmed, or the value is
//! left out. Several devices speak a protocol core has no view for yet
//! (S7comm, FINS, SLMP, Fox, PCOM, CODESYS, Logix tag services, PCCC). Their
//! profiles keep what that view will need as typed records now, and serve
//! what core has.
//!
//! The sources are the research note on these devices
//! (`crm/research_notes/ot-device-profiles-20261112.md`), nmap's
//! `nmap-os-db` and `nmap-service-probes` (nmap 7.99), and the documents
//! each comment names.
//!
//! | Module | Devices |
//! | --- | --- |
//! | [`siemens`] | S7-1200, S7-1500, S7-300, SIMATIC HMI Comfort Panel |
//! | [`rockwell`] | ControlLogix 5570/5580, CompactLogix 5370/5380, MicroLogix 1400 and 1100 |
//! | [`schneider`] | Modicon M340, Modicon M221 |
//! | [`mitsubishi`] | MELSEC iQ-R and Q |
//! | [`omron`] | CJ2M, CP1L-E |
//! | [`wago`] | 750-881, PFC200 750-8202 |
//! | [`unitronics`] | Vision V570, V1210 |
//! | [`abb`] | AC500 PM554 |
//! | [`tridium`] | Niagara JACE-8000 |
//! | [`hitachi`] | RTU560 |
//! | [`sel`] | SEL-751, SEL-787, SEL-451, SEL-487 relays |
//! | [`moxa`] | NPort 5110, 5210 |
//! | [`automationdirect`] | C-more EA9 |
//! | [`redlion`] | Crimson 3 devices |

pub mod abb;
pub mod automationdirect;
pub mod hitachi;
pub mod mitsubishi;
pub mod moxa;
pub mod omron;
pub mod redlion;
pub mod rockwell;
pub mod schneider;
pub mod sel;
pub mod serve;
pub mod siemens;
pub mod stack;
pub mod tridium;
pub mod unitronics;
pub mod wago;

use fictionet::stdlib::devices::identity::Version;

/// What differs between two units of one model: the serial number on its
/// label, the half of its MAC address the vendor assigns per unit, and the
/// names its owner gave it. Profiles fill the rest. A world gives each
/// unit its own, as real units have, since one configuration reused across
/// hosts is a known honeypot tell.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Unit {
    /// The serial number, in the vendor's format.
    pub serial: String,
    /// The last three bytes of the MAC address, after the vendor's prefix.
    pub nic: [u8; 3],
    /// The station or system name the owner configured.
    pub station: String,
    /// Where the owner says the device is.
    pub location: String,
    /// The firmware the unit runs, where it differs from the version the
    /// profile names. A profile whose sources name no version uses this,
    /// or reports version 0.0 without it.
    pub firmware: Option<Version>,
}

impl Unit {
    /// The MAC address: the vendor's prefix, then this unit's three bytes.
    pub fn mac(&self, prefix: [u8; 3]) -> [u8; 6] {
        let [a, b, c] = prefix;
        let [d, e, f] = self.nic;
        [a, b, c, d, e, f]
    }
}

/// An SNMP system group, for the SNMP agent a profile's device runs. Core
/// has the SNMP codec and no device agent yet, so profiles keep this for
/// one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Snmp {
    /// sysDescr.
    pub descr: String,
    /// sysObjectID, as its arcs.
    pub object_id: Vec<u32>,
    /// sysServices.
    pub services: u8,
    /// ifDescr of each interface, in order.
    pub interfaces: Vec<String>,
    /// ipDefaultTTL.
    pub default_ttl: u8,
}

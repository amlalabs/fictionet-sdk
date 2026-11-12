//! AutomationDirect C-more EA9 HMI panels, the most exposed HMI (Censys
//! 2024: 2,823).
//!
//! A C-more is core's [`Hmi`](fictionet::stdlib::devices::hmi::Hmi) polling
//! PLCs through their views. On its own ports it serves project transfer
//! on TCP 9999, a web server with a read-only view of each screen on 80,
//! FTP on 21, remote access on 11102, pass-through on 11110, and an
//! EtherNet/IP server on TCP 44818 and UDP 2222 (AutomationDirect's port
//! reference). Censys found the programming protocol on by default with
//! weak or no authentication. Its responses, web pages, FTP greeting and
//! stack are in no source, so the station has no views and core's stack.
//!
//! Sources, besides the research note: AutomationDirect's C-more EA9 port
//! reference (help file 144) and Censys's 2024 State of the Internet
//! report.

use fictionet::stdlib::devices::identity::Identity;
use fictionet::stdlib::devices::station::Station;

use super::Unit;

/// The ports a C-more serves (port reference).
pub const PORTS: [u16; 6] = [21, 80, 9999, 11102, 11110, 44818];

/// The ports a C-more's drivers reach PLCs on: Modbus 502, Siemens 102,
/// Mitsubishi 2050, EtherNet/IP 44818 (TCP); DirectLOGIC 28784 and Omron
/// 9600 (UDP).
pub const CLIENT_PORTS: [u16; 6] = [502, 102, 2050, 44818, 28784, 9600];

/// A C-more panel.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CMore {
    /// An EA9 series panel.
    Ea9,
}

impl CMore {
    /// What `unit` says it is.
    pub fn identity(self, unit: &Unit) -> Identity {
        Identity {
            vendor: "AutomationDirect".into(),
            product: "C-more EA9".into(),
            model: "EA9".into(),
            serial: unit.serial.clone(),
            firmware: unit.firmware.unwrap_or_default(),
            station: unit.station.clone(),
            location: unit.location.clone(),
            ..Identity::default()
        }
    }

    /// The device's station: no views, core's stack (see the module docs).
    pub fn station(self) -> Station {
        Station::new()
    }
}

//! Hitachi Energy RTU560, the RTU behind the December 2025 attacks on
//! Polish energy sites (CERT Polska).
//!
//! An RTU560 is core's [`Rtu`](fictionet::stdlib::devices::rtu::Rtu) with
//! this identity. Its master protocol is IEC 60870-5-104 on TCP 2404, the
//! protocol's standard port; core has the IEC 104 codec and no RTU view
//! for it yet, and the port is not confirmed from a Hitachi document. The
//! web server on 80 and 443 has no confirmed title or Server field, and
//! the stack is in no source, so the station has no views and core's
//! stack.
//!
//! Sources, besides the research note: CERT Polska, "Energy Sector
//! Incident Report – 29 December", and CISA ICSA-25-023-02.

use fictionet::stdlib::devices::identity::{Identity, Version};
use fictionet::stdlib::devices::station::Station;

use super::Unit;

/// IEC 60870-5-104's port.
pub const IEC104_PORT: u16 = 2404;

/// The default web account the December 2025 attacker logged in with,
/// named "Default", which can change firmware (CERT Polska). Its password
/// is not in the report.
pub const DEFAULT_ACCOUNT: &str = "Default";

/// An RTU560.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Rtu560 {
    /// An RTU560 with a CMU at firmware 13.5.2.0, the newest version CERT
    /// Polska saw in the field (others: 12.6.6.0, 12.7.3.0, 13.1.1.0).
    /// Secure update arrived in 13.2.1 but must be switched on, and
    /// CVE-2024-2617 bypasses it before 13.7.7.
    Cmu,
}

impl Rtu560 {
    /// What `unit` says it is, for the RTU's configuration.
    pub fn identity(self, unit: &Unit) -> Identity {
        Identity {
            vendor: "Hitachi Energy".into(),
            product: "RTU560".into(),
            model: "RTU560".into(),
            serial: unit.serial.clone(),
            firmware: unit.firmware.unwrap_or(Version {
                major: 13,
                minor: 5,
                patch: 2,
            }),
            station: unit.station.clone(),
            location: unit.location.clone(),
            ..Identity::default()
        }
    }

    /// The device's station: IEC 104 waits for core's RTU view of it, and
    /// nothing else is confirmed.
    pub fn station(self) -> Station {
        Station::new()
    }
}

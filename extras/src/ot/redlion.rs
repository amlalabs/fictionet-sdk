//! Red Lion devices running Crimson 3: G3 and Graphite HMIs, FlexEdge, and
//! the Data Station Plus.
//!
//! The Crimson 3 protocol on TCP 789 carries configuration and database
//! transfer; before build 3119.001, Crimson 3.1's default configuration
//! let anyone read and change the database (CVE-2020-27285). Only its two
//! identity requests are public: `cr3-fingerprint.nse` asks for the
//! manufacturer with `00 04 01 2B 1B 00` and for the model with
//! `00 04 01 2A 1A 00`, each on a new connection, and prints each reply
//! after its first six bytes, without the trailing NUL. The strings a real
//! device returns, its web pages on TCP 80 and its stack are in no source,
//! so the station has no views and core's stack.
//!
//! Sources, besides the research note: `cr3-fingerprint.nse`
//! (github.com/internetofallthethings/cr3-nmap), CISA ICSA-21-005-04 and
//! Censys.

use fictionet::stdlib::devices::identity::Identity;
use fictionet::stdlib::devices::station::Station;

use super::Unit;

/// The Crimson 3 protocol's port.
pub const CRIMSON_PORT: u16 = 789;

/// The request for the manufacturer's name.
pub const MANUFACTURER_REQUEST: [u8; 6] = [0x00, 0x04, 0x01, 0x2b, 0x1b, 0x00];

/// The request for the model's name.
pub const MODEL_REQUEST: [u8; 6] = [0x00, 0x04, 0x01, 0x2a, 0x1a, 0x00];

/// A Crimson 3 device.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Crimson {
    /// A Graphite HMI.
    Graphite,
    /// A G3 HMI.
    G3,
    /// A Data Station Plus.
    DataStationPlus,
}

impl Crimson {
    /// What `unit` says it is; the firmware is the unit's Crimson build.
    pub fn identity(self, unit: &Unit) -> Identity {
        let product = match self {
            Crimson::Graphite => "Graphite",
            Crimson::G3 => "G3",
            Crimson::DataStationPlus => "Data Station Plus",
        };
        Identity {
            vendor: "Red Lion Controls".into(),
            product: product.into(),
            model: product.into(),
            serial: unit.serial.clone(),
            firmware: unit.firmware.unwrap_or_default(),
            station: unit.station.clone(),
            location: unit.location.clone(),
            application: "Crimson 3".into(),
            ..Identity::default()
        }
    }

    /// The device's station: no views, core's stack (see the module docs).
    pub fn station(self) -> Station {
        Station::new()
    }
}

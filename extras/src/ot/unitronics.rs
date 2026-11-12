//! Unitronics Vision PLCs with built-in HMIs, the targets of the 2023
//! water-sector attacks (CISA AA23-335A).
//!
//! Their protocol is PCOM on TCP 20256, which core has no view for yet.
//! [`Pcom`] keeps what its identification answer carries. The web page on
//! TCP 80 that nmap matches holds the OS, boot and factory boot versions,
//! which the sources do not give for a real unit, so it is left out, as is
//! the stack, which is in no source.
//!
//! Sources, besides the research note: CISA AA23-335A and the November
//! 2023 alert, Wireshark `packet-pcomtcp.c`, Praetorian Nerva's
//! `pcom.go` (v1.6.1, third-party), and Claroty Team82.

use fictionet::stdlib::devices::identity::Identity;
use fictionet::stdlib::devices::memory::Layout;
use fictionet::stdlib::devices::plc;
use fictionet::stdlib::devices::station::Station;

use super::Unit;

/// The PCOM port. The 2023 attackers moved it to 20257 (CISA AA23-335A).
pub const PCOM_PORT: u16 = 20256;

/// The default password, "1111", which CISA's alert says to make sure is
/// not in use (CVE-2023-6448).
pub const DEFAULT_PASSWORD: &str = "1111";

/// PCOM over TCP frame modes, the third header byte (Wireshark
/// `packet-pcomtcp.c`).
pub mod mode {
    /// ASCII.
    pub const ASCII: u8 = 0x65;
    /// Binary, whose frames start `/_OPLC`.
    pub const BINARY: u8 = 0x66;
}

/// What a Vision PLC's PCOM view needs for the ASCII identification
/// request `/00IDED\r`, whose answer is `/A`, the unit id, `ID`, then the
/// model code (6 hex characters), hardware version (1), OS major (3), OS
/// minor (3) and OS build (2) (Nerva `pcom.go`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Pcom {
    /// The model code, from Nerva's third-party table.
    pub model_code: &'static str,
}

/// A Vision PLC.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Vision {
    /// V570-57-T20B.
    V570_57T20B,
    /// V1210-T40.
    V1210T40,
}

impl Vision {
    fn name(self) -> &'static str {
        match self {
            Vision::V570_57T20B => "V570-57-T20B",
            Vision::V1210T40 => "V1210-T40",
        }
    }

    /// What `unit` says it is; the OS version is the unit's firmware.
    pub fn identity(self, unit: &Unit) -> Identity {
        Identity {
            vendor: "Unitronics".into(),
            product: self.name().into(),
            model: self.name().into(),
            order_number: self.name().into(),
            serial: unit.serial.clone(),
            firmware: unit.firmware.unwrap_or_default(),
            station: unit.station.clone(),
            location: unit.location.clone(),
            ..Identity::default()
        }
    }

    /// What PCOM identification reports: model code `530901` for the
    /// V570-57-T20 and `620401` for the V1210-T40 (Nerva's table).
    pub fn pcom(self) -> Pcom {
        Pcom {
            model_code: match self {
                Vision::V570_57T20B => "530901",
                Vision::V1210T40 => "620401",
            },
        }
    }

    /// The controller configuration for `unit`. Vision operands (MB, MI,
    /// ML, MF, XB, XI, XL, SB, SI, I, O) have no confirmed counts, so the
    /// layout is empty and the world sizes it.
    pub fn config(self, unit: &Unit) -> plc::Config {
        plc::Config {
            identity: self.identity(unit),
            layout: Layout::default(),
            ..plc::Config::default()
        }
    }

    /// The device's station: PCOM on 20256 waits for its view, and the
    /// web page and stack are not confirmed, so it has no views and core's
    /// stack.
    pub fn station(self) -> Station {
        Station::new()
    }
}

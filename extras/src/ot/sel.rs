//! Schweitzer Engineering Laboratories (SEL) protection relays: the SEL-787
//! transformer relay, with the SEL-751, SEL-451 and SEL-487 sharing its
//! command set.
//!
//! A relay is core's [`Relay`](fictionet::stdlib::devices::relay::Relay)
//! with this identity. Its operators reach it through the ASCII command
//! line over Telnet (TCP 23); the `ID` command answers at any access level
//! with quoted lines, each with a checksum, which [`IdReport`] writes. The
//! command line itself is world code on a Telnet server. IEC 61850 MMS on
//! TCP 102 (no codec in core yet) and SEL Fast Message wait for views;
//! DNP3 on 20000 and Modbus/TCP on 502 run when configured, and core's
//! relay serves Modbus.
//!
//! Sources, besides the research note: SEL's PIXIT for the SEL-787-2/-3/-4
//! (April 19, 2018) and for the SEL-451-6 and SEL-487B-2 (July 14, 2023),
//! and Nozomi Networks on the SEL-451.

use std::sync::Arc;

use fictionet::stdlib::devices::identity::Identity;
use fictionet::stdlib::devices::modbus::{Answer, ModbusView};
use fictionet::stdlib::devices::station::Station;

use super::Unit;

/// The Telnet port of the ASCII command line.
pub const TELNET_PORT: u16 = 23;

/// The MMS port, on relays with the IEC 61850 option.
pub const MMS_PORT: u16 = 102;

/// What an SEL-4xx Edition 2 MMS server checks (SEL PIXIT, 2023): up to 7
/// client associations at once, no authentication, and the called
/// selectors, which must match: TSEL 0001, SSEL 0001, PSEL 00000001 in the
/// PIXIT's example.
pub mod mms {
    /// Simultaneous client associations.
    pub const ASSOCIATIONS: usize = 7;
    /// The transport selector.
    pub const TSEL: [u8; 2] = [0x00, 0x01];
    /// The session selector.
    pub const SSEL: [u8; 2] = [0x00, 0x01];
    /// The presentation selector.
    pub const PSEL: [u8; 4] = [0x00, 0x00, 0x00, 0x01];
}

/// One line of the `ID` report: a field and its value.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct IdField {
    /// The field's name, such as `FID`.
    pub name: &'static str,
    /// Its value.
    pub value: String,
}

/// The `ID` command's report.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct IdReport {
    /// The fields, in the order the relay sends them.
    pub fields: Vec<IdField>,
}

impl IdReport {
    /// The report's lines as the relay writes them, without line ends:
    /// each field quoted as `"NAME=value"`, a comma, then its checksum
    /// quoted, four uppercase hex digits. The checksum is the sum of the
    /// bytes of the quoted field and the comma that follows it; that rule
    /// gives every checksum in the PIXIT's SEL-787-4 example.
    pub fn lines(&self) -> Vec<String> {
        self.fields
            .iter()
            .map(|field| {
                let quoted = format!("\"{}={}\",", field.name, field.value);
                let sum = quoted.bytes().map(u32::from).sum::<u32>() & 0xffff;
                format!("{quoted}\"{sum:04X}\"")
            })
            .collect()
    }
}

/// An SEL relay.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Sel {
    /// SEL-787-4, as the SEL-787 PIXIT's `ID` example reports it.
    Sel787_4,
}

impl Sel {
    /// What `unit` says it is. The relay's firmware is the `FID`'s
    /// revision (X347), which is no dotted version, so the identity's
    /// firmware is the unit's.
    pub fn identity(self, unit: &Unit) -> Identity {
        Identity {
            vendor: "Schweitzer Engineering Laboratories".into(),
            product: "SEL-787".into(),
            model: "SEL-787-4".into(),
            serial: unit.serial.clone(),
            firmware: unit.firmware.unwrap_or_default(),
            station: unit.station.clone(),
            location: unit.location.clone(),
            ..Identity::default()
        }
    }

    /// The `ID` report of the PIXIT's example (prompt `=>>`), with the
    /// device id `DEVID` the owner set, from `unit.station`. The FID reads
    /// product, firmware revision, V, Z-number and D with the build date.
    pub fn id(self, unit: &Unit) -> IdReport {
        let field = |name, value: &str| IdField {
            name,
            value: value.into(),
        };
        IdReport {
            fields: vec![
                field("FID", "SEL-787-4-X347-V0-Z003002-D20180405"),
                field("BFID", "BOOTLDR-R501-V0-Z000000-D20140224"),
                field("CID", "7FFD"),
                field("DEVID", &unit.station),
                field("DEVCODE", "79"),
                field("PARTNO", "07872EE1A0X1D79850670"),
                field("CONFIG", "111112010"),
                field("iedName", "SEL_7XX"),
                field("type", "SEL_787d4"),
                field("configVersion", "ICD-787-4-X203-V0-Z200006-D20180403"),
                field("LIB61850ID", "3DB89FD6"),
            ],
        }
    }

    /// The device's views: Modbus/TCP on 502 when `modbus` gives the
    /// relay's tables. The Telnet command line, MMS and DNP3 wait for
    /// views, and the web application (off by default) and FTP are not
    /// confirmed. The SEL-2701 entry in nmap-os-db was taken with no open
    /// port, so the relay's stack is not confirmed and the station keeps
    /// core's.
    pub fn station(self, modbus: Option<Arc<dyn Answer>>) -> Station {
        match modbus {
            Some(tables) => Station::new().view(ModbusView::new(tables)),
            None => Station::new(),
        }
    }
}

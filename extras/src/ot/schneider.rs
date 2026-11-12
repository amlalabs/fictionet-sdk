//! Schneider Electric Modicon: the M340 and the M221.
//!
//! Both answer Modbus/TCP on port 502, which core's [`ModbusView`] serves
//! from the controller's memory through the profile's [`MemoryMap`], with
//! device identification (function 43/14) from its [`Identity`]'s Modbus objects. The M221
//! also answers EtherNet/IP on TCP 44818 ([`EnipView`]); Schneider is ODVA
//! vendor 243.
//!
//! Modicon memory is word (%MW) and bit (%M) areas that Modbus holding
//! registers and coils map onto. A profile keeps %MW in the markers area
//! and %M in data block [`M_BITS`], one byte per eight bits.
//!
//! What waits on other branches: UMAS (Modbus function 0x5A) on the M340,
//! for which [`Umas`] keeps the CPU and memory card names, and the M221's
//! programming protocol and UDP discovery, which have no public
//! specification.
//!
//! Sources, besides the research note: Digital Bond's Redpoint
//! `modicon-info.nse`, Kaspersky ICS CERT's UMAS paper (September 29,
//! 2022), the M340 for Ethernet manual 31007131, the Unity Pro manual
//! 35012676, the M221 Programming Guide EIO0000003297, CISA
//! ICSA-25-035-06 and nmap-os-db.

use std::sync::Arc;

use fictionet::Cx;
use fictionet::stdlib::devices::enip::{CipIdentity, EnipView};
use fictionet::stdlib::devices::identity::{Identity, Version};
use fictionet::stdlib::devices::memory::{Area, Layout};
use fictionet::stdlib::devices::modbus::{Bits, Mapped, MemoryMap, ModbusView, Words};
use fictionet::stdlib::devices::plc::{self, Controller};
use fictionet::stdlib::devices::process::Shared;
use fictionet::stdlib::devices::station::Station;
use fictionet::stdlib::network::tcp;
use fictionet::stdlib::protocols::modbus::Identification;

use super::Unit;
use super::stack::Stack;

/// Schneider's ODVA vendor id, "Schneider Automation" (M221 Programming
/// Guide; `enip-info.nse` vendor table).
pub const VENDOR_ID: u16 = 243;

/// Schneider's IANA enterprise number, 3833, "groupeschneider" in the M340
/// Ethernet manual.
pub const ENTERPRISE: u32 = 3833;

/// The data block that holds a Modicon's %M bits.
pub const M_BITS: u16 = 1;

/// The vendor name device identification reports (`modicon-info.nse`).
const VENDOR: &str = "Schneider Electric";

/// UMAS function codes after Modbus function 0x5A and the session byte
/// (Kaspersky ICS CERT, 2022). Replies start 0xFE for success, 0xFD for
/// an error.
pub mod umas {
    /// The Modbus function that carries UMAS.
    pub const FUNCTION: u8 = 0x5a;
    /// Read communication information.
    pub const GET_COM_INFO: u8 = 0x01;
    /// Read the PLC's identification.
    pub const GET_PLC_INFO: u8 = 0x02;
    /// Read the PLC's status.
    pub const GET_PLC_STATUS: u8 = 0x04;
    /// Read the memory card's information.
    pub const GET_CARD_INFO: u8 = 0x06;
    /// Take the reservation.
    pub const TAKE_RESERVATION: u8 = 0x10;
    /// Release the reservation.
    pub const RELEASE_RESERVATION: u8 = 0x11;
    /// Keep the reservation alive.
    pub const KEEP_ALIVE: u8 = 0x12;
    /// Read a memory block.
    pub const READ_BLOCK: u8 = 0x20;
    /// Write a memory block.
    pub const WRITE_BLOCK: u8 = 0x21;
    /// Start the PLC; works without a reservation when no application
    /// password is set.
    pub const START: u8 = 0x40;
    /// Stop the PLC, likewise.
    pub const STOP: u8 = 0x41;
}

/// What an M340's UMAS view reports beyond its identity.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Umas {
    /// The CPU, from GetPlcInfo (UMAS 0x02).
    pub cpu: &'static str,
    /// The memory card, from UMAS 0x06.
    pub memory_card: &'static str,
}

/// The nearest stack nmap-os-db has to an M340: "Schneider Electric TSX
/// ETY programmable logic controller" (line 104423), the Premium Ethernet
/// module. nmap-os-db has no M340 entry, so this is not confirmed for the
/// M340, which runs VxWorks.
pub const TSX_ETY_STACK: Stack = Stack {
    // TG=40, DF=N throughout.
    segments: tcp::Ipv4 {
        ttl: 64,
        dont_fragment: false,
    },
    resets: tcp::Ipv4 {
        ttl: 64,
        dont_fragment: false,
    },
    icmp_ttl: 64,
    // IE DFI=S copies the request's DF; set it off.
    icmp_dont_fragment: false,
    window: 0x2000,
    // O1 to O5 = M200NW0: MSS 512, NOP, window scale 0.
    mss: tcp::Mss::Fixed(512),
    window_scale: Some(0),
    sack: false,
    timestamps: false,
    options: tcp::OptionLayout {
        order: tcp::OptionOrder::WindowBeforeSack,
        align: true,
    },
    closed_port: tcp::ClosedPort::Reset,
    udp_unreachable: true,
    ping: true,
    // IE CD=S.
    echo_nonzero_code: true,
};

/// A Modicon M340.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum M340 {
    /// A BMX P34 2000 CPU with a BMX NOE 0100 Ethernet module at firmware
    /// V2.60: the device in `modicon-info.nse`'s sample, whose device
    /// identification names the module and whose UMAS names the CPU. The
    /// BMX P34 2020's own strings are not confirmed.
    P342000Noe0100,
}

impl M340 {
    /// What `unit` says it is: device identification's vendor, product
    /// code ("BMX NOE 0100") and revision ("V2.60"), from
    /// `modicon-info.nse`'s sample.
    pub fn identity(self, unit: &Unit) -> Identity {
        Identity {
            vendor: VENDOR.into(),
            order_number: "BMX NOE 0100".into(),
            serial: unit.serial.clone(),
            firmware: unit.firmware.unwrap_or(Version {
                major: 2,
                minor: 60,
                patch: 0,
            }),
            station: unit.station.clone(),
            location: unit.location.clone(),
            modbus: Some(
                Identification::new(VENDOR, "BMX NOE 0100", "V2.60")
                    .expect("the objects fit one response"),
            ),
            ..Identity::default()
        }
    }

    /// What UMAS reports: CPU "BMX P34 2000", card "BMXRMS008MP"
    /// (`modicon-info.nse` sample).
    pub fn umas(self) -> Umas {
        Umas {
            cpu: "BMX P34 2000",
            memory_card: "BMXRMS008MP",
        }
    }

    /// The memory areas at the BMX P34 20x0 defaults (Unity Pro manual
    /// 35012676): 1024 %MW words in the markers, and 512 %M bits in data
    /// block [`M_BITS`]. The maximums are 32464 %MW and 32634 %M.
    pub fn layout(self) -> Layout {
        Layout {
            markers: 1024 * 2,
            data_blocks: vec![(M_BITS, 512 / 8)],
            ..Layout::default()
        }
    }

    /// Modbus holding registers are %MW and coils are %M (Unity Pro
    /// manual).
    pub fn memory_map(self) -> MemoryMap {
        MemoryMap {
            coils: Some(Bits {
                area: Area::DataBlock(M_BITS),
                byte: 0,
                bit: 0,
                count: 512,
            }),
            holding_registers: Some(Words {
                area: Area::Markers,
                byte: 0,
                count: 1024,
            }),
            ..MemoryMap::default()
        }
    }

    /// The controller configuration for `unit`.
    pub fn config(self, unit: &Unit) -> plc::Config {
        plc::Config {
            identity: self.identity(unit),
            layout: self.layout(),
            ..plc::Config::default()
        }
    }

    /// The device's views: Modbus/TCP on 502. FTP, TFTP and the web server
    /// are off by default in a new application (CISA ICSA-25-035-06);
    /// SNMP on UDP 161 cannot be disabled on the NOE 0100 (Schneider FAQ
    /// FA296051) and waits for an SNMP agent. UMAS, on 502 as Modbus
    /// function 0x5A, waits for its view: core's view answers it as an
    /// unknown function.
    pub fn station(self, fcx: &Cx, plc: Shared<dyn Controller>) -> Station {
        Station::new()
            .look(TSX_ETY_STACK.look(fcx))
            .view(ModbusView::new(Arc::new(Mapped::new(
                plc,
                self.memory_map(),
            ))))
    }
}

/// Default logins in the M340 Ethernet manual 31007131: FTP `USER`/`USER`,
/// the web index page `USER`/`USER`, and `ntpupdate`/`ntpupdate` for the
/// NTP rules file. The NOE home page needs none. For world code that plays
/// the FTP and web sessions.
pub const M340_LOGINS: [(&str, &str); 2] = [("USER", "USER"), ("ntpupdate", "ntpupdate")];

/// A Modicon M221.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum M221 {
    /// TM221CE16T: 9 digital inputs.
    Ce16T,
    /// TM221CE24T: 14 digital inputs.
    Ce24T,
}

impl M221 {
    fn name(self) -> &'static str {
        match self {
            M221::Ce16T => "TM221CE16T",
            M221::Ce24T => "TM221CE24T",
        }
    }

    /// What `unit` says it is. The CIP product name is up to 32
    /// characters, such as "TM221CE16T" (Programming Guide). The sources
    /// name no firmware version, so the unit's is used; the device
    /// identification objects (function 43/14) are not confirmed.
    pub fn identity(self, unit: &Unit) -> Identity {
        let firmware = unit.firmware.unwrap_or_default();
        Identity {
            vendor: VENDOR.into(),
            product: self.name().into(),
            model: self.name().into(),
            order_number: self.name().into(),
            serial: unit.serial.clone(),
            firmware,
            station: unit.station.clone(),
            location: unit.location.clone(),
            // The guide lists function 43/14 (p. 191); these objects
            // follow the M340's form and are not confirmed.
            modbus: Some(
                Identification::new(
                    VENDOR,
                    self.name(),
                    format!("V{}.{:02}", firmware.major, firmware.minor),
                )
                .expect("the objects fit one response"),
            ),
            ..Identity::default()
        }
    }

    /// The registry numbers (Programming Guide): vendor 243, device type
    /// 0x0E, product code 0x1003. The serial is "XX" and the three low
    /// bytes of the MAC; what "XX" holds is not confirmed and reads 0.
    /// The status word is not confirmed and reads 0.
    pub fn cip(self, unit: &Unit) -> CipIdentity {
        let [a, b, c] = unit.nic;
        CipIdentity {
            vendor_id: VENDOR_ID,
            device_type: 0x0e,
            product_code: 0x1003,
            serial_number: u32::from_be_bytes([0, a, b, c]),
            status: 0,
        }
    }

    /// The memory areas (Programming Guide): 8000 %MW words in the
    /// markers, 1024 %M bits in data block [`M_BITS`] (512 before software
    /// v1.3), and an input image of 9 or 14 inputs. The output counts are
    /// not in the sources, so the output image is empty.
    pub fn layout(self) -> Layout {
        let inputs = match self {
            M221::Ce16T => 9,
            M221::Ce24T => 14,
        };
        Layout {
            inputs: usize::div_ceil(inputs, 8),
            markers: 8000 * 2,
            data_blocks: vec![(M_BITS, 1024 / 8)],
            ..Layout::default()
        }
    }

    /// Holding registers are %MW, coils %M.
    pub fn memory_map(self) -> MemoryMap {
        MemoryMap {
            coils: Some(Bits {
                area: Area::DataBlock(M_BITS),
                byte: 0,
                bit: 0,
                count: 1024,
            }),
            holding_registers: Some(Words {
                area: Area::Markers,
                byte: 0,
                count: 8000,
            }),
            ..MemoryMap::default()
        }
    }

    /// The controller configuration for `unit`.
    pub fn config(self, unit: &Unit) -> plc::Config {
        plc::Config {
            identity: self.identity(unit),
            layout: self.layout(),
            ..plc::Config::default()
        }
    }

    /// The device's views: Modbus/TCP on 502 and EtherNet/IP on TCP 44818,
    /// both on by default (Programming Guide). Implicit I/O on UDP 2222,
    /// discovery on UDP 27126 and 27127 and the programming protocol wait
    /// for views. No web, FTP or SNMP server. The M221's stack is not in
    /// nmap-os-db or the other sources, so the station keeps core's.
    pub fn station<C: Controller + 'static>(
        self,
        _fcx: &Cx,
        unit: &Unit,
        plc: Shared<C>,
    ) -> Station {
        let device: Shared<C> = plc.clone();
        Station::new()
            .view(ModbusView::new(Arc::new(Mapped::new(
                plc,
                self.memory_map(),
            ))))
            .view(EnipView::new(device, self.cip(unit)))
    }
}

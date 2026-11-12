//! WAGO: the 750-881 controller (CODESYS 2) and the PFC200 750-8202.
//!
//! Both answer Modbus/TCP on port 502 with WAGO's register map: the
//! process images, the retain markers and the information registers at
//! fixed addresses, which [`Registers`] serves from the controller's
//! memory and the profile's values. The CODESYS 2 runtime on TCP 2455
//! needs no authentication (CVE-2012-6068) and waits for a CODESYS view;
//! the PFC200's e!COCKPIT (CODESYS 3, TCP 11740) and WAGO I/O-CHECK (TCP
//! 6626) have no public specification.
//!
//! Sources, besides the research note: the 750-830, 750-880, 750-8207 and
//! 750-8215 manuals on manualslib, the 750-881 datasheet, Digital Bond's
//! Redpoint `codesys-v2-discover.nse`, and nmap-os-db.

use std::sync::Arc;

use fictionet::Cx;
use fictionet::stdlib::devices::identity::Identity;
use fictionet::stdlib::devices::memory::{Area, Layout};
use fictionet::stdlib::devices::modbus::{Answer, ModbusView, Tables, answer};
use fictionet::stdlib::devices::plc::{self, Controller};
use fictionet::stdlib::devices::process::Shared;
use fictionet::stdlib::devices::station::Station;
use fictionet::stdlib::network::tcp;
use fictionet::stdlib::protocols::modbus::Exception;

use super::Unit;
use super::stack::Stack;

/// The CODESYS 2 runtime's port (750-8207 manual p. 208); `nmap-services`
/// names it "wago-io-system".
pub const CODESYS2_PORT: u16 = 2455;

/// WAGO's SNMP sysObjectID for the 750-881 (docs.bmc.com, WAGO discovery
/// pattern).
pub const OBJECT_ID: [u32; 7] = [1, 3, 6, 1, 4, 1, 13576];

/// WAGO's ODVA vendor id (`enip-info.nse` vendor table).
pub const VENDOR_ID: u16 = 40;

/// The default web logins, `admin`/`wago` and `user`/`user` (750-880 and
/// 750-8207 manuals).
pub const WEB_LOGINS: [(&str, &str); 2] = [("admin", "wago"), ("user", "user")];

/// The nearest stack nmap-os-db has to a 750-881: "WAGO 750-831 BACnet/IP
/// controller", firmware 01.04.16 (line 112910). Not confirmed for the
/// 750-881.
pub const WAGO_750_STACK: Stack = Stack {
    // T1 to T7 DF=Y TG=40.
    segments: tcp::Ipv4 {
        ttl: 64,
        dont_fragment: true,
    },
    resets: tcp::Ipv4 {
        ttl: 64,
        dont_fragment: true,
    },
    // U1 and IE TG=40, IE DFI=N.
    icmp_ttl: 64,
    icmp_dont_fragment: false,
    window: 0x3e80,
    // O1 to O6 = M550: MSS 1360 only.
    mss: tcp::Mss::Fixed(0x550),
    window_scale: None,
    sack: false,
    timestamps: false,
    options: tcp::OptionLayout {
        order: tcp::OptionOrder::WindowBeforeSack,
        align: false,
    },
    closed_port: tcp::ClosedPort::Reset,
    udp_unreachable: true,
    ping: true,
    // IE CD=S.
    echo_nonzero_code: true,
};

/// A WAGO controller.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Wago {
    /// 750-881, a CODESYS 2 controller.
    Controller750_881,
    /// PFC200 750-8202.
    Pfc200_750_8202,
}

impl Wago {
    /// The item number, as register 0x2012 holds it.
    fn item(self) -> u16 {
        match self {
            Wago::Controller750_881 => 881,
            Wago::Pfc200_750_8202 => 8202,
        }
    }

    /// What `unit` says it is. SNMP sysDescr contains "WAGO 750-881" (a
    /// Checkmk forum post); the full string is not confirmed. The sources
    /// name no firmware version, so the unit's is used.
    pub fn identity(self, unit: &Unit) -> Identity {
        let name = format!("750-{}", self.item());
        Identity {
            vendor: "WAGO".into(),
            product: name.clone(),
            model: name.clone(),
            order_number: name,
            serial: unit.serial.clone(),
            firmware: unit.firmware.unwrap_or_default(),
            station: unit.station.clone(),
            location: unit.location.clone(),
            ..Identity::default()
        }
    }

    /// The memory areas the register map reaches (750-880 manual p. 239):
    /// 256 input words (%IW0 to %IW255), 256 output words (%QW0 to
    /// %QW255), and 12288 retain words (%MW0 to %MW12287).
    pub fn layout(self) -> Layout {
        Layout {
            inputs: 256 * 2,
            outputs: 256 * 2,
            markers: 12288 * 2,
            ..Layout::default()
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

    /// The Modbus tables of `controller`, by WAGO's register map.
    pub fn registers(self, controller: Shared<dyn Controller>) -> Registers {
        Registers {
            controller,
            item: self.item(),
        }
    }

    /// The device's views: Modbus/TCP on 502 with WAGO's register map.
    /// CODESYS on 2455 waits for its view. HTTP, FTP and SNMP are listed
    /// in the 750-881 datasheet, but their pages and strings are not
    /// confirmed. The 750-881 gets the 750-831's stack; the PFC200's is
    /// not confirmed and keeps core's.
    pub fn station(self, fcx: &Cx, controller: Shared<dyn Controller>) -> Station {
        let station = Station::new().view(ModbusView::new(Arc::new(self.registers(controller))));
        match self {
            Wago::Controller750_881 => station.look(WAGO_750_STACK.look(fcx)),
            Wago::Pfc200_750_8202 => station,
        }
    }
}

/// A WAGO controller's Modbus registers (750-880 manual p. 239, 750-830
/// manual p. 242):
///
/// | Registers | Content |
/// | --- | --- |
/// | 0x0000 to 0x00FF | %IW0 to %IW255, read |
/// | 0x0200 to 0x02FF | %QW0 to %QW255, read and written |
/// | 0x2000 to 0x2008 | the constants 0x0000, 0xFFFF, 0x1234, 0xAAAA, 0x5555, 0x7FFF, 0x8000, 0x3FFF, 0x4000 |
/// | 0x2012 | the item number |
/// | 0x2013, 0x2014 | the firmware's major and minor version |
/// | 0x3000 to 0x5FFF | %MW0 to %MW12287, read and written |
///
/// Reads with function 3 or 4 see the same map. Every other address gets
/// illegal data address, the manual's answer from 0x62FD on; the series
/// register 0x2011 (whether it holds 750 or BCD 0x0750 is not confirmed),
/// the firmware index, description, time, date and loader registers, and
/// the coils are not confirmed and answer the same. So is the MAC address
/// at 0x1031: WAGO's MAC prefix is not in the sources.
pub struct Registers {
    controller: Shared<dyn Controller>,
    item: u16,
}

impl Answer for Registers {
    fn answer(&self, _unit: u8, pdu: &[u8]) -> Vec<u8> {
        let mut controller = self.controller.lock();
        answer(
            &mut Map {
                controller: &mut *controller,
                item: self.item,
            },
            pdu,
        )
    }
}

/// One request's view of a WAGO controller's registers.
struct Map<'a> {
    controller: &'a mut dyn Controller,
    item: u16,
}

/// The constants at 0x2000 to 0x2008.
const CONSTANTS: [u16; 9] = [
    0x0000, 0xffff, 0x1234, 0xaaaa, 0x5555, 0x7fff, 0x8000, 0x3fff, 0x4000,
];

/// Where a memory register lies: its area and its first byte.
fn memory(address: u16, writing: bool) -> Option<(Area, u32)> {
    match address {
        0x0000..=0x00ff if !writing => Some((Area::Inputs, u32::from(address) * 2)),
        0x0200..=0x02ff => Some((Area::Outputs, u32::from(address - 0x0200) * 2)),
        0x3000..=0x5fff => Some((Area::Markers, u32::from(address - 0x3000) * 2)),
        _ => None,
    }
}

impl Map<'_> {
    fn register(&self, address: u16) -> Result<u16, Exception> {
        if let Some((area, byte)) = memory(address, false) {
            return self
                .controller
                .memory()
                .area(area)
                .and_then(|image| image.word(byte).ok())
                .ok_or(Exception::IllegalDataAddress);
        }
        let firmware = self.controller.identity().firmware;
        Ok(match address {
            0x2000..=0x2008 => CONSTANTS[usize::from(address - 0x2000)],
            0x2012 => self.item,
            0x2013 => u16::from(firmware.major),
            0x2014 => u16::from(firmware.minor),
            _ => return Err(Exception::IllegalDataAddress),
        })
    }

    fn registers(&self, address: u16, quantity: u16) -> Result<Vec<u16>, Exception> {
        (0..quantity)
            .map(|i| {
                let at = address
                    .checked_add(i)
                    .ok_or(Exception::IllegalDataAddress)?;
                self.register(at)
            })
            .collect()
    }
}

impl Tables for Map<'_> {
    fn identity(&self) -> &Identity {
        self.controller.identity()
    }

    fn read_coils(&mut self, _: u16, _: u16) -> Result<Vec<bool>, Exception> {
        Err(Exception::IllegalDataAddress)
    }

    fn read_discrete_inputs(&mut self, _: u16, _: u16) -> Result<Vec<bool>, Exception> {
        Err(Exception::IllegalDataAddress)
    }

    fn read_input_registers(&mut self, address: u16, quantity: u16) -> Result<Vec<u16>, Exception> {
        self.registers(address, quantity)
    }

    fn read_holding_registers(
        &mut self,
        address: u16,
        quantity: u16,
    ) -> Result<Vec<u16>, Exception> {
        self.registers(address, quantity)
    }

    fn write_coils(&mut self, _: u16, _: &[bool]) -> Result<(), Exception> {
        Err(Exception::IllegalDataAddress)
    }

    fn write_registers(&mut self, address: u16, values: &[u16]) -> Result<(), Exception> {
        let mut places = Vec::with_capacity(values.len());
        for i in 0..values.len() {
            let at = u16::try_from(i)
                .ok()
                .and_then(|i| address.checked_add(i))
                .and_then(|at| memory(at, true))
                .ok_or(Exception::IllegalDataAddress)?;
            places.push(at);
        }
        let memory = self.controller.memory_mut();
        if places.iter().any(|&(area, byte)| {
            memory
                .area(area)
                .is_none_or(|image| image.word(byte).is_err())
        }) {
            return Err(Exception::IllegalDataAddress);
        }
        for (&(area, byte), &value) in places.iter().zip(values) {
            memory
                .area_mut(area)
                .and_then(|image| image.put(byte, &value.to_be_bytes()).ok())
                .ok_or(Exception::ServerDeviceFailure)?;
        }
        Ok(())
    }
}

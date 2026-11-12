//! ABB AC500: the PM554-TP-ETH (AC500-eCo, V2 firmware, CODESYS 2.3).
//!
//! Its programming port is CODESYS 2.3 on TCP 1201 ("Tcp/Ip" driver,
//! Motorola byte order), with ABB's level 2 driver on TCP 1200. Core has no
//! CODESYS view yet. `nmap-services` names 1201 "nucleus-sand", which is
//! only nmap's port table. Modbus/TCP is "available by default" on V2
//! firmware, but HoneyPLC's scan of a real PM554 found only TCP 1201 open,
//! so the profile serves it only when asked.
//!
//! Sources, besides the research note: ABB System Description
//! 2CDC125036M0202, ABB advisory 3ADR011162, and HoneyPLC's nmap scan of a
//! real PM554.

use std::sync::Arc;

use fictionet::Cx;
use fictionet::stdlib::devices::identity::Identity;
use fictionet::stdlib::devices::memory::{Area, Layout};
use fictionet::stdlib::devices::modbus::{Bits, Mapped, MemoryMap, ModbusView, Words};
use fictionet::stdlib::devices::plc::{self, Controller};
use fictionet::stdlib::devices::process::Shared;
use fictionet::stdlib::devices::station::Station;
use fictionet::stdlib::network::tcp;

use super::Unit;
use super::stack::Stack;

/// The CODESYS 2.3 programming port.
pub const CODESYS_PORT: u16 = 1201;

/// ABB's level 2 programming port, block size 1430.
pub const LEVEL2_PORT: u16 = 1200;

/// The PM554's stack, from HoneyPLC's raw nmap scan of a real unit (not in
/// nmap-os-db). Its initial sequence number is constant (SP=0) and its
/// RST to an ACK carries window 0x1770 and ACK|RST, neither of which
/// core's stack reproduces.
pub const PM554_STACK: Stack = Stack {
    // T=FF everywhere, DF=N.
    segments: tcp::Ipv4 {
        ttl: 255,
        dont_fragment: false,
    },
    resets: tcp::Ipv4 {
        ttl: 255,
        dont_fragment: false,
    },
    // IE DFI=S copies the request's DF; set it off.
    icmp_ttl: 255,
    icmp_dont_fragment: false,
    window: 0x1770,
    // O1 to O6 = M5B4: MSS 1460 only.
    mss: tcp::Mss::Fixed(1460),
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

/// An AC500 CPU.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Ac500 {
    /// PM554-TP-ETH.
    Pm554TpEth,
}

impl Ac500 {
    /// The MAC prefix 00:24:59, "ABB Automation products GmbH" (HoneyPLC
    /// scan).
    pub const MAC_PREFIX: [u8; 3] = [0x00, 0x24, 0x59];

    /// What `unit` says it is. No CODESYS identity strings for an AC500
    /// were found, and the sources name no firmware version; the unit's is
    /// used.
    pub fn identity(self, unit: &Unit) -> Identity {
        Identity {
            vendor: "ABB".into(),
            product: "PM554-TP-ETH".into(),
            model: "PM554-TP-ETH".into(),
            order_number: "PM554-TP-ETH".into(),
            serial: unit.serial.clone(),
            firmware: unit.firmware.unwrap_or_default(),
            station: unit.station.clone(),
            location: unit.location.clone(),
            ..Identity::default()
        }
    }

    /// The memory Modbus reaches (System Description pp. 167 and 168):
    /// the %M area's first two 64 KB segments, %MW0.x and %MW1.x, in the
    /// markers. %M has up to eight segments; inputs and outputs are not
    /// reachable over Modbus, and their sizes on the PM554 are not
    /// confirmed.
    pub fn layout(self) -> Layout {
        Layout {
            markers: 2 * 64 * 1024,
            ..Layout::default()
        }
    }

    /// Registers 0x0000 to 0x7FFF are %MW0.0 to %MW0.32767 and 0x8000 on
    /// are %MW1.x; coil 0 is %MX0.0.0, bit 0 of the first byte. A register
    /// table counts 65535 registers at most, so the last word of %MW1 is
    /// out of reach.
    pub fn memory_map(self) -> MemoryMap {
        MemoryMap {
            coils: Some(Bits {
                area: Area::Markers,
                byte: 0,
                bit: 0,
                count: u16::MAX,
            }),
            holding_registers: Some(Words {
                area: Area::Markers,
                byte: 0,
                count: u16::MAX,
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

    /// The device's views: Modbus/TCP on 502 when `modbus`. CODESYS on
    /// 1201 and 1200 waits for its view. The PM554 has no web server and
    /// no SNMP (HoneyPLC paper).
    pub fn station(self, fcx: &Cx, plc: Shared<dyn Controller>, modbus: bool) -> Station {
        let station = Station::new().look(PM554_STACK.look(fcx));
        if modbus {
            station.view(ModbusView::new(Arc::new(Mapped::new(
                plc,
                self.memory_map(),
            ))))
        } else {
            station
        }
    }
}

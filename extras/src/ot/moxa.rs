//! Moxa NPort serial device servers: the NPort 5110 and 5210, firmware
//! 2.10 and 2.12.
//!
//! An NPort bridges TCP to serial ports; behind it sits a serial device,
//! often a Modbus RTU or DNP3 outstation, which the world plays. On
//! current firmware its HTTPS console (443), SNMP agent (UDP 161), Moxa
//! Command utilities (TCP 4900 and 14900, UDP 4800) and Real COM ports
//! (TCP 950 and 966 plus the port number less one) are on, and HTTP and
//! Telnet are off (Moxa hardening guide, January 3, 2022). None of those
//! has a view in core: HTTPS needs a TLS identity, SNMP an agent, and the
//! Moxa Command and Real COM protocols have no public specification. The
//! station carries the NPort's stack, which drops pings.
//!
//! Sources, besides the research note: Moxa's "Configuration Management
//! and Hardening Guide of Moxa's NPort 5000 Series", nmap's Moxa matches,
//! nmap-os-db, and CERT Polska's December 2025 report.

use fictionet::Cx;
use fictionet::stdlib::devices::identity::{Identity, Version};
use fictionet::stdlib::devices::station::Station;
use fictionet::stdlib::network::tcp;

use super::Unit;
use super::stack::Stack;

/// The default login, `admin`/`moxa`, with password protection on (Moxa
/// hardening guide p. 5).
pub const LOGIN: (&str, &str) = ("admin", "moxa");

/// Moxa's MAC prefix, 00:90:E8, as nmap's Telnet match shows it.
pub const MAC_PREFIX: [u8; 3] = [0x00, 0x90, 0xe8];

/// The TCP ports of serial port `n` (1-based) in Real COM mode, on by
/// default: data on 950 + (n − 1), commands on 966 + (n − 1).
pub fn real_com(n: u16) -> (u16, u16) {
    (950 + n - 1, 966 + n - 1)
}

/// The TCP port of serial port `n` in TCP Server mode, off by default:
/// 4000 + n.
pub fn tcp_server(n: u16) -> u16 {
    4000 + n
}

/// The stack of an NPort 5110, from nmap-os-db's "MOXA NPort 5110 serial
/// device server" (line 93824). It does not answer an ACK to an open port
/// with a reset (T4 R=N), which core's stack does.
pub const NPORT_STACK: Stack = Stack {
    // TG=40, DF=N.
    segments: tcp::Ipv4 {
        ttl: 64,
        dont_fragment: false,
    },
    resets: tcp::Ipv4 {
        ttl: 64,
        dont_fragment: false,
    },
    icmp_ttl: 64,
    icmp_dont_fragment: false,
    window: 0x1000,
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
    // IE(R=N): every Moxa entry drops ICMP echo.
    ping: false,
    echo_nonzero_code: false,
};

/// An NPort serial device server.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NPort {
    /// NPort 5110, one serial port, firmware 2.10.
    N5110,
    /// NPort 5210, two serial ports, firmware 2.12 (the hardening guide's
    /// 5200 Series version).
    N5210,
}

impl NPort {
    /// What `unit` says it is.
    pub fn identity(self, unit: &Unit) -> Identity {
        let (name, minor) = match self {
            NPort::N5110 => ("NPort 5110", 10),
            NPort::N5210 => ("NPort 5210", 12),
        };
        Identity {
            vendor: "Moxa".into(),
            product: name.into(),
            model: name.into(),
            serial: unit.serial.clone(),
            firmware: unit.firmware.unwrap_or(Version {
                major: 2,
                minor,
                patch: 0,
            }),
            station: unit.station.clone(),
            location: unit.location.clone(),
            ..Identity::default()
        }
    }

    /// The number of serial ports.
    pub fn serial_ports(self) -> u16 {
        match self {
            NPort::N5110 => 1,
            NPort::N5210 => 2,
        }
    }

    /// The device's station: the NPort's stack, and no views (see the
    /// module docs). The 5210 gets the 5110's stack; nmap-os-db's 5210
    /// entry (line 93841) is a close relative.
    pub fn station(self, fcx: &Cx) -> Station {
        Station::new().look(NPORT_STACK.look(fcx))
    }
}

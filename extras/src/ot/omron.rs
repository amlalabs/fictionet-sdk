//! Omron: the CJ2M CPU with built-in EtherNet/IP.
//!
//! Its data protocol is FINS on UDP and TCP 9600, which core has no view
//! for yet. [`Fins`] keeps what Controller Data Read (command 0x0501)
//! returns, which nmap's `omron-info.nse` reads, laid out as that script
//! reads it. `nmap-services` names port 9600 "micromuse-ncpw", so a plain
//! scan mislabels it.
//!
//! Sources, besides the research note: `omron-info.nse` and its sample
//! output, Omron's W342 commands reference and W465 manual (search
//! summaries), the CS/CJ1W-ETN21 manual, and nmap-os-db.

use fictionet::Cx;
use fictionet::stdlib::devices::identity::{Identity, Version};
use fictionet::stdlib::devices::memory::Layout;
use fictionet::stdlib::devices::plc;
use fictionet::stdlib::devices::station::Station;
use fictionet::stdlib::network::tcp;

use super::Unit;
use super::stack::Stack;

/// The FINS port, UDP and TCP.
pub const FINS_PORT: u16 = 9600;

/// Omron's ODVA vendor id (`enip-info.nse` vendor table).
pub const VENDOR_ID: u16 = 47;

/// FINS end codes `omron-info.nse` names.
pub mod end_code {
    /// The data cannot be changed.
    pub const READ_ONLY: u16 = 0x2108;
    /// Wrong mode: the CPU is running.
    pub const RUNNING: u16 = 0x2201;
}

/// FINS/TCP node address exchange errors (CS/CJ1W-ETN21 manual p. 202).
pub mod tcp_error {
    /// The header is not "FINS".
    pub const NOT_FINS: u32 = 0x01;
    /// The data is too long.
    pub const TOO_LONG: u32 = 0x02;
    /// The command is not supported; the connection closes.
    pub const UNSUPPORTED: u32 = 0x03;
    /// Every connection is in use.
    pub const ALL_IN_USE: u32 = 0x20;
    /// The node is already connected.
    pub const CONNECTED: u32 = 0x21;
    /// A protected node, from an address not on the list.
    pub const PROTECTED: u32 = 0x22;
    /// The client's node is out of range.
    pub const OUT_OF_RANGE: u32 = 0x23;
    /// The client's and the server's node are the same.
    pub const SAME_NODE: u32 = 0x24;
    /// No node addresses are left.
    pub const NONE_LEFT: u32 = 0x25;
}

/// What FINS Controller Data Read (0x0501) returns, in the order
/// `omron-info.nse` reads the reply: model at offset 15, version at 35,
/// then from offset 95 the area sizes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Fins {
    /// The controller model, 20 bytes padded with spaces, not NULs: the
    /// script runs the version into the model when there is no NUL, and a
    /// device padded with NULs looks different in nmap.
    pub model: &'static str,
    /// The controller version, 20 bytes, padded the same way.
    pub version: &'static str,
    /// The program area size.
    pub program_area: u16,
    /// The IOM size.
    pub iom: u8,
    /// The number of DM words.
    pub dm_words: u16,
    /// The timer/counter size.
    pub timer_counter: u8,
    /// The number of EM banks.
    pub em_banks: u8,
}

/// The stack of a CJ2M, from nmap-os-db's "Omron CJ2M PLC" (lines 97600
/// and 97618). TCP replies have initial TTL 32; ICMP and UDP unreachables
/// 255.
pub const CJ2M_STACK: Stack = Stack {
    // T1 to T7 TG=20, DF=N.
    segments: tcp::Ipv4 {
        ttl: 32,
        dont_fragment: false,
    },
    resets: tcp::Ipv4 {
        ttl: 32,
        dont_fragment: false,
    },
    // U1 and IE TG=FF. IE DFI=S copies the request's DF; set it off.
    icmp_ttl: 255,
    icmp_dont_fragment: false,
    window: 0x1000,
    // O1 to O6 = M400: MSS 1024, the only option.
    mss: tcp::Mss::Fixed(0x400),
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

/// A CJ2M CPU.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Cj2m {
    /// CJ2M-CPU32 at version 02.01, as `omron-info.nse`'s sample shows it.
    Cpu32,
}

impl Cj2m {
    /// What `unit` says it is.
    pub fn identity(self, unit: &Unit) -> Identity {
        Identity {
            vendor: "Omron".into(),
            product: "CJ2M-CPU32".into(),
            model: "CJ2M-CPU32".into(),
            order_number: "CJ2M-CPU32".into(),
            serial: unit.serial.clone(),
            firmware: unit.firmware.unwrap_or(Version {
                major: 2,
                minor: 1,
                patch: 0,
            }),
            station: unit.station.clone(),
            location: unit.location.clone(),
            ..Identity::default()
        }
    }

    /// What Controller Data Read returns: `omron-info.nse`'s sample,
    /// program area 20, IOM 23, 32768 DM words, timer/counter 8, one EM
    /// bank. The memory card fields are not in the sample.
    pub fn fins(self) -> Fins {
        Fins {
            model: "CJ2M-CPU32",
            version: "02.01",
            program_area: 20,
            iom: 23,
            dm_words: 32768,
            timer_counter: 8,
            em_banks: 1,
        }
    }

    /// The memory areas: 32K DM words in data block [`DM`] and the
    /// holding area H000 to H511 in [`H`] (Omron datasheet excerpts). The
    /// EM bank's size and the CIO and W sizes are not confirmed and are
    /// left out.
    pub fn layout(self) -> Layout {
        Layout {
            data_blocks: vec![(DM, 32768 * 2), (H, 512 * 2)],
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

    /// The device's station. FINS on 9600 waits for its view. The built-in
    /// port's CIP on TCP 44818 waits for confirmed registry numbers: the
    /// CJ2M's device type and product code are not in the sources. Its FTP
    /// server's greeting carries a version nmap's match leaves open, and
    /// its default state is not confirmed, so it is left out.
    pub fn station(self, fcx: &Cx) -> Station {
        Station::new().look(CJ2M_STACK.look(fcx))
    }
}

/// The data block of the DM area.
pub const DM: u16 = 1;

/// The data block of the holding area.
pub const H: u16 = 2;

/// The default FTP login of an Omron Ethernet unit: `CONFIDENTIAL` with
/// no password (CJ1W-ETN21 manual p. 93).
pub const FTP_LOGIN: (&str, &str) = ("CONFIDENTIAL", "");

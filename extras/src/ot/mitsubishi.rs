//! Mitsubishi Electric MELSEC: iQ-R and Q-series CPUs.
//!
//! Their data protocol is SLMP (the MC protocol), which core has no view
//! for yet. The CPU opens it on a port the owner chooses, one client per
//! connection; Mitsubishi suggests 1024 to 4999 or 5010 to 61439, and no
//! common default is confirmed. [`Slmp`] keeps what that view needs: the
//! CPU model name and code that "Read CPU model name" (command 0x0101)
//! returns, and the remote password rules. MELSOFT, the engineering
//! protocol on UDP 5006 and TCP 5007, has no public specification.
//!
//! Sources, besides the research note: the iQ-R and Q03UDVCPU manuals on
//! manualslib (tables there come out garbled; values "paired by position"
//! are marked), Mitsubishi PSIRT 2022-023, pymcprotocol, and nmap.

use fictionet::stdlib::devices::identity::Identity;
use fictionet::stdlib::devices::memory::Layout;
use fictionet::stdlib::devices::plc;
use fictionet::stdlib::devices::station::Station;

use super::Unit;
use super::serve::Greeting;

/// The MELSOFT ports of a CPU's built-in Ethernet: UDP 5006 and TCP 5007,
/// and 5008 for a direct connection (iQ-R manual p. 133; Q03UDVCPU
/// manual p. 202).
pub const MELSOFT_PORTS: [u16; 3] = [5006, 5007, 5008];

/// SLMP commands (pymcprotocol).
pub mod command {
    /// Read CPU model name; subcommand 0x0000.
    pub const READ_CPU_MODEL: u16 = 0x0101;
    /// Remote RUN: mode 1, or 3 to force.
    pub const REMOTE_RUN: u16 = 0x1001;
    /// Remote STOP.
    pub const REMOTE_STOP: u16 = 0x1002;
    /// Remote password unlock.
    pub const UNLOCK: u16 = 0x1630;
    /// Remote password lock.
    pub const LOCK: u16 = 0x1631;
}

/// SLMP end codes.
pub mod end_code {
    /// Wrong remote password (iQ-R manual, search summary).
    pub const WRONG_PASSWORD: u16 = 0xc200;
    /// The port is locked by a remote password (same source).
    pub const LOCKED: u16 = 0xc201;
    /// Wrong command or subcommand (Q C-Controller manual p. 435).
    pub const WRONG_COMMAND: u16 = 0xc059;
    /// A wrong request, such as bit access to a word device.
    pub const WRONG_REQUEST: u16 = 0xc05c;
    /// The request length does not match.
    pub const LENGTH: u16 = 0xc061;
}

/// What a CPU's SLMP view needs beyond its identity.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Slmp {
    /// The model name "Read CPU model name" returns: 16 bytes, padded with
    /// spaces (pymcprotocol `read_cputype`).
    pub model: &'static str,
    /// The model code that follows it, two bytes little-endian.
    pub code: u16,
    /// The lengths a remote password may have: 6 to 32 ASCII characters
    /// on iQ-R, exactly 4 on other series (pymcprotocol).
    pub password: std::ops::RangeInclusive<u8>,
}

/// A MELSEC CPU.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Melsec {
    /// iQ-R R08CPU.
    R08,
    /// Q-series Q03UDVCPU.
    Q03Udv,
    /// Q-series Q06UDEHCPU, the model nmap-os-db fingerprinted.
    Q06Udeh,
}

impl Melsec {
    fn name(self) -> &'static str {
        match self {
            Melsec::R08 => "R08CPU",
            Melsec::Q03Udv => "Q03UDVCPU",
            Melsec::Q06Udeh => "Q06UDEHCPU",
        }
    }

    /// What `unit` says it is. The sources name no firmware version, so
    /// the unit's is used.
    pub fn identity(self, unit: &Unit) -> Identity {
        Identity {
            vendor: "Mitsubishi Electric".into(),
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

    /// What the SLMP view needs. The model codes are paired by position
    /// in garbled manual tables: R08CPU 0x4801 (iQ-R manual p. 170), and
    /// for the Q series, Q03UDVCPU 0x0366 and Q06UDEHCPU 0x026A (p. 171),
    /// which are not confirmed.
    pub fn slmp(self) -> Slmp {
        match self {
            Melsec::R08 => Slmp {
                model: "R08CPU",
                code: 0x4801,
                password: 6..=32,
            },
            Melsec::Q03Udv => Slmp {
                model: "Q03UDVCPU",
                code: 0x0366,
                password: 4..=4,
            },
            Melsec::Q06Udeh => Slmp {
                model: "Q06UDEHCPU",
                code: 0x026a,
                password: 4..=4,
            },
        }
    }

    /// The memory areas at the device defaults. iQ-R (manual 2919238
    /// p. 450, paired by position): X and Y 12K points each, the input and
    /// output images; M 12K points, the markers, eight to a byte; T 1K
    /// timers; C 512 counters; D 18K words in data block [`D`]; W 8K words
    /// in data block [`W`]. Q, from a parameter example not specific to
    /// one CPU: X, Y and M 8K points, T 2K, C 1K, D 12K words, W 8K words.
    pub fn layout(self) -> Layout {
        let k = 1024;
        let (points, timers, counters, d) = match self {
            Melsec::R08 => (12 * k, k, 512, 18 * k),
            Melsec::Q03Udv | Melsec::Q06Udeh => (8 * k, 2 * k, k, 12 * k),
        };
        Layout {
            inputs: points / 8,
            outputs: points / 8,
            markers: points / 8,
            timers,
            counters,
            data_blocks: vec![(D, d * 2), (W, 8 * k * 2)],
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

    /// The FTP server's greeting, where nmap records it: "220 iQ-R FTP
    /// server ready." (`nmap-service-probes` line 1320) and "220 QnUDVCPU
    /// FTP server ready." (line 1326). The Q06UDEHCPU's is not confirmed.
    pub fn ftp_greeting(self) -> Option<Greeting> {
        let text: &[u8] = match self {
            Melsec::R08 => b"220 iQ-R FTP server ready.\r\n",
            Melsec::Q03Udv => b"220 QnUDVCPU FTP server ready.\r\n",
            Melsec::Q06Udeh => return None,
        };
        Some(Greeting {
            port: 21,
            bytes: text.to_vec(),
        })
    }

    /// The device's views: the FTP server's greeting on TCP 21 when `ftp`
    /// is set and the model's greeting is known. On iQ-R, FTP is off until
    /// "FTP Server" is set to "Use" (PSIRT 2022-023); its default on the Q
    /// series is not confirmed. SLMP waits for its view. nmap-os-db's
    /// Q06UDEH entry answers no SEQ probe options (`OPS(R=N)`, `WIN(R=N)`),
    /// which no typed stack setting describes, so the station keeps core's
    /// stack; that entry's TTL 64 matches core's.
    pub fn station(self, ftp: bool) -> Station {
        match self.ftp_greeting().filter(|_| ftp) {
            Some(greeting) => Station::new().view(greeting),
            None => Station::new(),
        }
    }
}

/// The data block that holds the D (data register) device.
pub const D: u16 = 1;

/// The data block that holds the W (link register) device.
pub const W: u16 = 2;

/// Default FTP logins: QnUDVCPU `MELSEC`/`MELSEC`, QnUDE(H)CPU
/// `QNUDECPU`/`QNUDECPU` (Q03UDVCPU manual p. 143).
pub const FTP_LOGINS: [(&str, &str); 2] = [("MELSEC", "MELSEC"), ("QNUDECPU", "QNUDECPU")];

//! Rockwell Automation (Allen-Bradley): ControlLogix 5580, CompactLogix
//! 5370, and MicroLogix 1400 and 1100.
//!
//! All three answer EtherNet/IP on TCP and UDP 44818, which core's
//! [`EnipView`] serves: list identity and the CIP identity object, from
//! the profile's [`CipIdentity`] and the device's [`Identity`]. Rockwell is
//! ODVA vendor 1 (`enip-info.nse` vendor table).
//!
//! What waits on other branches: the Logix symbolic tag services (CIP
//! 0x4C, 0x4D, 0x52, 0x53, 0x55, 0x0A; Rockwell 1756-PM020) for the
//! ControlLogix and CompactLogix, and PCCC over CIP (service 0x4B to class
//! 0x67; Rockwell 1770-RM516) for the MicroLogix. The profiles keep what
//! those need: [`Logix`] and the MicroLogix [`data_files`].
//!
//! Sources, besides the research note: `enip-info.nse`, pycomm3
//! (`cip/status_info.py`, `cip/pccc.py`, `const.py`, `slc_driver.py`), the
//! Censys ARC report of April 7, 2026, ODVA's marketplace listings, the
//! CyberX MicroLogix 1100 banner, HoneyPLC's copy of a real MicroLogix
//! 1100's web site and nmap scan, and nmap-os-db.

use fictionet::Cx;
use fictionet::stdlib::devices::enip::{CipIdentity, EnipView};
use fictionet::stdlib::devices::identity::{Device, Identity, Version};
use fictionet::stdlib::devices::memory::Layout;
use fictionet::stdlib::devices::plc;
use fictionet::stdlib::devices::process::Shared;
use fictionet::stdlib::devices::station::Station;
use fictionet::stdlib::network::tcp;

use super::Unit;
use super::serve::{Field, Page, Version as Http, Web};
use super::stack::Stack;

/// Rockwell's ODVA vendor id (`enip-info.nse` vendor table).
pub const VENDOR_ID: u16 = 1;

/// Rockwell's IANA private enterprise number, "Rockwell Automation, Inc.
/// (formerly 'Allen-Bradley Company')" (IANA PEN registry).
pub const ENTERPRISE: u32 = 95;

/// CIP device type of a programmable logic controller.
pub const PLC: u16 = 0x0e;

/// CIP device type of a communications adapter.
pub const COMMUNICATIONS_ADAPTER: u16 = 0x0c;

/// The vendor's name in the identity, as `enip-info.nse` names vendor 1.
const VENDOR: &str = "Rockwell Automation/Allen-Bradley";

/// The position of a Logix or MicroLogix keyswitch.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Keyswitch {
    /// RUN: the program runs, and writes and downloads are refused.
    Run,
    /// PROG: the program is stopped and may be changed.
    Program,
    /// REMOTE: a client chooses the mode.
    Remote,
}

/// The identity object's status word for a controller whose keyswitch is
/// at `keyswitch`, running its program or not. Rockwell KB 28917, as
/// pycomm3 cites it: the low byte is 0x60 in RUN and 0x70 in PROG, and the
/// high byte gives the keyswitch, 0x10 RUN, 0x20 PROG, 0x30 REMOTE. The
/// fault bits (8 to 11, CIP Volume 3 table 5A-2.3) stay clear.
pub fn status(keyswitch: Keyswitch, running: bool) -> u16 {
    let mode = if running { 0x60 } else { 0x70 };
    let key = match keyswitch {
        Keyswitch::Run => 0x10,
        Keyswitch::Program => 0x20,
        Keyswitch::Remote => 0x30,
    };
    key << 8 | mode
}

/// The CIP serial number of `unit`: its serial, read as hexadecimal, as
/// Rockwell prints it. A serial that is not hexadecimal reads as 0.
fn serial_number(unit: &Unit) -> u32 {
    u32::from_str_radix(unit.serial.trim_start_matches("0x"), 16).unwrap_or(0)
}

/// What the Logix tag services need of a controller.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Logix {
    /// The largest connection a Forward Open may ask for: 4000 bytes with
    /// Large Forward Open (0x5B), which needs firmware v20 or later, and
    /// 500 without (pycomm3 `const.py`, `cip_driver.py`).
    pub connection_size: u16,
    /// Whether tags may be addressed by symbol instance id, which needs
    /// firmware v21 or later (pycomm3).
    pub symbol_ids: bool,
    /// The CPU's slot on the backplane, which a client's route path names
    /// after port 1. None when the client reaches the CPU's own port and
    /// needs no backplane hop.
    pub slot: Option<u8>,
}

impl Logix {
    /// What a controller at `firmware` allows.
    fn at(firmware: Version, slot: Option<u8>) -> Logix {
        Logix {
            connection_size: if firmware.major >= 20 { 4000 } else { 500 },
            symbol_ids: firmware.major >= 21,
            slot,
        }
    }
}

/// The stack of a Logix controller's own Ethernet port, from nmap-os-db's
/// "Rockwell Automation 1756-L8xE ControlLogix processor" (1756-L83E
/// version 28.013, line 103459). Its IP identification is a byte-swapped
/// counter (TI=BI), which core's counter does not reproduce.
pub const L8XE_STACK: Stack = Stack {
    // T1 DF=Y TG=40; resets T4 to T7 DF=N TG=40.
    segments: tcp::Ipv4 {
        ttl: 64,
        dont_fragment: true,
    },
    resets: tcp::Ipv4 {
        ttl: 64,
        dont_fragment: false,
    },
    // U1 and IE TG=40. IE DFI=S copies the request's DF, which core's
    // ICMP choices cannot see; set it off.
    icmp_ttl: 64,
    icmp_dont_fragment: false,
    window: 0x2710,
    // O1 to O5 = M5B4NW0: MSS 1460, NOP, window scale 0.
    mss: tcp::Mss::Fixed(1460),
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
    // IE CD=Z.
    echo_nonzero_code: false,
};

/// A ControlLogix 5580 controller with its own Ethernet port.
///
/// A 5570 chassis is reached through its 1756-EN2T module, which answers
/// list identity as a communications adapter; the EN2T's product names and
/// codes are not confirmed, so this profile plays a 5580 CPU, which
/// answers on its own port as a PLC.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ControlLogix {
    /// 1756-L85E, product code 168 (Rockwell's ControllerDevice page,
    /// search summary).
    L85E,
}

impl ControlLogix {
    /// The firmware nmap-os-db's 1756-L83E ran, 28.013: the one version
    /// the sources name for a 5580. Not confirmed for an L85E.
    const FIRMWARE: Version = Version {
        major: 28,
        minor: 13,
        patch: 0,
    };

    /// What `unit` says it is. The product name follows Tenable's
    /// "1756-L75 LOGIX5575" pattern; the L85E's own string is not
    /// confirmed.
    pub fn identity(self, unit: &Unit) -> Identity {
        Identity {
            vendor: VENDOR.into(),
            product: "1756-L85E LOGIX5585E".into(),
            model: "1756-L85E".into(),
            order_number: "1756-L85E".into(),
            serial: unit.serial.clone(),
            firmware: unit.firmware.unwrap_or(Self::FIRMWARE),
            station: unit.station.clone(),
            location: unit.location.clone(),
            ..Identity::default()
        }
    }

    /// The registry numbers, with the status word of a controller at
    /// `keyswitch`.
    pub fn cip(self, unit: &Unit, keyswitch: Keyswitch, running: bool) -> CipIdentity {
        CipIdentity {
            vendor_id: VENDOR_ID,
            device_type: PLC,
            product_code: 168,
            serial_number: serial_number(unit),
            status: status(keyswitch, running),
        }
    }

    /// The controller configuration for `unit`. Logix memory is tags, not
    /// fixed areas: a world that maps tags declares them as data blocks.
    pub fn config(self, unit: &Unit) -> plc::Config {
        plc::Config {
            identity: self.identity(unit),
            layout: Layout::default(),
            ..plc::Config::default()
        }
    }

    /// What the tag services need. A client reaching the L85E's own port
    /// still routes to the CPU over the backplane; its slot is the world's
    /// choice.
    pub fn logix(self, unit: &Unit, slot: u8) -> Logix {
        Logix::at(unit.firmware.unwrap_or(Self::FIRMWARE), Some(slot))
    }

    /// The device's views: EtherNet/IP on TCP 44818. UDP 44818 and implicit
    /// I/O on UDP 2222 wait for core's UDP EtherNet/IP view.
    pub fn station(
        self,
        fcx: &Cx,
        unit: &Unit,
        plc: Shared<dyn Device>,
        keyswitch: Keyswitch,
    ) -> Station {
        let running = keyswitch != Keyswitch::Program;
        Station::new()
            .look(L8XE_STACK.look(fcx))
            .view(EnipView::new(plc, self.cip(unit, keyswitch, running)))
    }
}

/// The stack of a CompactLogix 5370, from nmap-os-db's "Rockwell
/// Automation Logix EtherNet/IP module" (1769-L30ER, line 103530).
pub const L30ER_STACK: Stack = Stack {
    // T1 DF=Y TG=40; T4 and T5 resets DF=N TG=FF.
    segments: tcp::Ipv4 {
        ttl: 64,
        dont_fragment: true,
    },
    resets: tcp::Ipv4 {
        ttl: 255,
        dont_fragment: false,
    },
    icmp_ttl: 64,
    icmp_dont_fragment: false,
    window: 0x2710,
    // O1 = NNM592SNW0: MSS 0x592 (1426), SACK permitted, window scale 0.
    // Core lays the same options out as M592NNSNW0, the two NOPs before
    // SACK rather than before MSS.
    mss: tcp::Mss::Fixed(0x592),
    window_scale: Some(0),
    sack: true,
    timestamps: false,
    options: tcp::OptionLayout {
        order: tcp::OptionOrder::WindowAfterTimestamp,
        align: true,
    },
    closed_port: tcp::ClosedPort::Reset,
    udp_unreachable: true,
    ping: true,
    echo_nonzero_code: false,
};

/// A CompactLogix 5370 controller, which answers list identity from the
/// CPU itself as a PLC.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CompactLogix {
    /// 1769-L33ER, product code 107 (Rockwell's ControllerDevice page,
    /// search summary); 244 hosts show "1769-L33ER/A" (Censys ARC report).
    L33ER,
    /// 1769-L30ER, the model nmap-os-db's entry came from; 97 hosts show
    /// "1769-L30ER/A" (Censys ARC report). Its product code is not
    /// confirmed.
    L30ER,
}

impl CompactLogix {
    /// What `unit` says it is. The name is ODVA's full form, as for
    /// "1769-L30ER/A LOGIX5330ER" (ODVA marketplace 562); whether Censys's
    /// "1769-L33ER/A" label was cut short before " LOGIX5333ER" is not
    /// confirmed. The sources name no firmware version, so the unit's is
    /// used.
    pub fn identity(self, unit: &Unit) -> Identity {
        let (product, model) = match self {
            CompactLogix::L33ER => ("1769-L33ER/A LOGIX5333ER", "1769-L33ER"),
            CompactLogix::L30ER => ("1769-L30ER/A LOGIX5330ER", "1769-L30ER"),
        };
        Identity {
            vendor: VENDOR.into(),
            product: product.into(),
            model: model.into(),
            order_number: model.into(),
            serial: unit.serial.clone(),
            firmware: unit.firmware.unwrap_or_default(),
            station: unit.station.clone(),
            location: unit.location.clone(),
            ..Identity::default()
        }
    }

    /// The registry numbers, with the status word of a controller at
    /// `keyswitch`. The L30ER's product code is not confirmed and reads 0.
    pub fn cip(self, unit: &Unit, keyswitch: Keyswitch, running: bool) -> CipIdentity {
        CipIdentity {
            vendor_id: VENDOR_ID,
            device_type: PLC,
            product_code: match self {
                CompactLogix::L33ER => 107,
                CompactLogix::L30ER => 0,
            },
            serial_number: serial_number(unit),
            status: status(keyswitch, running),
        }
    }

    /// The controller configuration for `unit`; tags are data blocks the
    /// world declares.
    pub fn config(self, unit: &Unit) -> plc::Config {
        plc::Config {
            identity: self.identity(unit),
            layout: Layout::default(),
            ..plc::Config::default()
        }
    }

    /// What the tag services need. The CPU answers on its own port and a
    /// client routes to it over the backplane, slot 0.
    pub fn logix(self, unit: &Unit) -> Logix {
        Logix::at(unit.firmware.unwrap_or_default(), Some(0))
    }

    /// The device's views: EtherNet/IP on TCP 44818.
    pub fn station(
        self,
        fcx: &Cx,
        unit: &Unit,
        plc: Shared<dyn Device>,
        keyswitch: Keyswitch,
    ) -> Station {
        let running = keyswitch != Keyswitch::Program;
        Station::new()
            .look(L30ER_STACK.look(fcx))
            .view(EnipView::new(plc, self.cip(unit, keyswitch, running)))
    }
}

/// The stack of a MicroLogix, from nmap-os-db's "Allen Bradley MicroLogix
/// 1100 PLC" (line 2209), which HoneyPLC's own scan of a real 1100 agrees
/// with. The 1400's stack is not confirmed; it gets the 1100's.
pub const MICROLOGIX_STACK: Stack = Stack {
    // TG=80 throughout, DF=N.
    segments: tcp::Ipv4 {
        ttl: 128,
        dont_fragment: false,
    },
    resets: tcp::Ipv4 {
        ttl: 128,
        dont_fragment: false,
    },
    icmp_ttl: 128,
    icmp_dont_fragment: false,
    window: 0x800,
    // O1 to O6 = M4000NNS: MSS 16384, NOP, NOP, SACK permitted.
    mss: tcp::Mss::Fixed(0x4000),
    window_scale: None,
    sack: true,
    timestamps: false,
    options: tcp::OptionLayout {
        order: tcp::OptionOrder::WindowBeforeSack,
        align: true,
    },
    closed_port: tcp::ClosedPort::Reset,
    // U1(R=N).
    udp_unreachable: false,
    ping: true,
    // IE CD=Z.
    echo_nonzero_code: false,
};

/// A MicroLogix controller. The list identity name is the catalog number,
/// then series and firmware.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MicroLogix {
    /// MicroLogix 1400 1766-L32AWA, series C, firmware 21.07: "1766-L32AWA
    /// C/21.07" on 299 hosts (Censys ARC report).
    L32Awa,
    /// MicroLogix 1400 1766-L32BXB, series C, firmware 21.07 (ODVA
    /// marketplace 575; Censys shows it at 21.02).
    L32Bxb,
    /// MicroLogix 1100 1763-L16AWA, series B, firmware 14.00, as the
    /// CyberX banner shows it.
    L16Awa,
}

impl MicroLogix {
    fn catalog(self) -> &'static str {
        match self {
            MicroLogix::L32Awa => "1766-L32AWA",
            MicroLogix::L32Bxb => "1766-L32BXB",
            MicroLogix::L16Awa => "1763-L16AWA",
        }
    }

    fn series(self) -> char {
        match self {
            MicroLogix::L32Awa | MicroLogix::L32Bxb => 'C',
            MicroLogix::L16Awa => 'B',
        }
    }

    fn firmware(self) -> Version {
        match self {
            MicroLogix::L32Awa | MicroLogix::L32Bxb => Version {
                major: 21,
                minor: 7,
                patch: 0,
            },
            MicroLogix::L16Awa => Version {
                major: 14,
                minor: 0,
                patch: 0,
            },
        }
    }

    /// The MAC prefix, 00:0F:73, which nmap names "RS Automation"
    /// (HoneyPLC's scan of a real 1100).
    pub const MAC_PREFIX: [u8; 3] = [0x00, 0x0f, 0x73];

    /// What `unit` says it is.
    pub fn identity(self, unit: &Unit) -> Identity {
        let firmware = unit.firmware.unwrap_or(self.firmware());
        let product = format!(
            "{} {}/{}.{:02}",
            self.catalog(),
            self.series(),
            firmware.major,
            firmware.minor
        );
        Identity {
            vendor: VENDOR.into(),
            product,
            model: self.catalog().into(),
            order_number: self.catalog().into(),
            serial: unit.serial.clone(),
            firmware,
            station: unit.station.clone(),
            location: unit.location.clone(),
            ..Identity::default()
        }
    }

    /// The registry numbers. The CyberX banner of a MicroLogix 1100 says
    /// communications adapter (12) though ODVA lists the PLC profile; a
    /// profile matches what scanners see. The product codes of the 1100
    /// and 1400 are not confirmed and read 0. A MicroLogix has a
    /// keyswitch too, and its status word follows the Logix one.
    pub fn cip(self, unit: &Unit, keyswitch: Keyswitch, running: bool) -> CipIdentity {
        CipIdentity {
            vendor_id: VENDOR_ID,
            device_type: COMMUNICATIONS_ADAPTER,
            product_code: 0,
            serial_number: serial_number(unit),
            status: status(keyswitch, running),
        }
    }

    /// The controller configuration for `unit`. PCCC data files are not
    /// core memory areas; [`data_files`] lists them for the PCCC view, and
    /// a world maps them onto data blocks.
    pub fn config(self, unit: &Unit) -> plc::Config {
        plc::Config {
            identity: self.identity(unit),
            layout: Layout::default(),
            ..plc::Config::default()
        }
    }

    /// The device's views: EtherNet/IP on TCP 44818, and on the 1100 the
    /// web server on TCP 80. SNMP (UDP 161, on by default on the 1400,
    /// Rockwell PN937) waits for an SNMP agent, PCCC for its view. The
    /// 1400's web pages are not confirmed and are left out.
    pub fn station(
        self,
        fcx: &Cx,
        unit: &Unit,
        plc: Shared<dyn Device>,
        keyswitch: Keyswitch,
    ) -> Station {
        let running = keyswitch != Keyswitch::Program;
        let identity = self.identity(unit);
        let station = Station::new()
            .look(MICROLOGIX_STACK.look(fcx))
            .view(EnipView::new(plc, self.cip(unit, keyswitch, running)));
        match self {
            MicroLogix::L16Awa => station.view(micrologix_1100_web(&identity, unit, keyswitch)),
            MicroLogix::L32Awa | MicroLogix::L32Bxb => station,
        }
    }
}

/// A MicroLogix 1100's web server: `Server: A-B WWW/0.1` (CyberX banner),
/// a frameset titled with the product name over `header.htm`,
/// `navtree.htm` and `home.htm`, and a home page with the device's name,
/// description, MAC, operating system revision, HTML file revision, CPU
/// mode and copyright line (HoneyPLC's copy of a real 1100's site; nmap's
/// match at `nmap-service-probes` line 8539 wants the server and a title
/// starting "1763-"). The markup around those values is this profile's.
fn micrologix_1100_web(identity: &Identity, unit: &Unit, keyswitch: Keyswitch) -> Web {
    let page = |body: String| Page {
        version: Http::Http10,
        code: 200,
        reason: "OK",
        fields: vec![
            Field::new("Server", "A-B WWW/0.1"),
            Field::new("Content-Type", "text/html"),
        ],
        body: body.into_bytes(),
    };
    let mac = unit
        .mac(MicroLogix::MAC_PREFIX)
        .iter()
        .map(|b| format!("{b:02X}"))
        .collect::<Vec<_>>()
        .join("-");
    let mode = match keyswitch {
        Keyswitch::Run => "Run",
        Keyswitch::Program => "Program",
        Keyswitch::Remote => "Remote Run",
    };
    let frames = format!(
        "<html><head><title>{}</title></head>\
         <frameset rows=\"80,*\"><frame src=\"header.htm\">\
         <frameset cols=\"200,*\"><frame src=\"navtree.htm\"><frame src=\"home.htm\"></frameset>\
         </frameset></html>",
        identity.product
    );
    let home = format!(
        "<html><head><title>Rockwell Automation</title></head><body><table>\
         <tr><td>Device Name</td><td>{}</td></tr>\
         <tr><td>Device Description</td><td>MicroLogix 1100 Processor</td></tr>\
         <tr><td>Ethernet Address (MAC)</td><td>{mac}</td></tr>\
         <tr><td>O/S Revision</td><td>Series B FRN {}.{}</td></tr>\
         <tr><td>HTML File Revision</td><td>1.10</td></tr>\
         <tr><td>CPU Mode</td><td>{mode}</td></tr>\
         </table><p>Copyright &copy; 2005 Rockwell Automation, Inc.</p></body></html>",
        identity.product, identity.firmware.major, identity.firmware.minor
    );
    let missing = Page {
        version: Http::Http10,
        code: 404,
        reason: "Not Found",
        fields: vec![Field::new("Server", "A-B WWW/0.1")],
        body: Vec::new(),
    };
    Web {
        port: 80,
        pages: vec![
            ("/", page(frames.clone())),
            ("/index.html", page(frames)),
            ("/home.htm", page(home)),
        ],
        missing,
    }
}

/// A PCCC data file's type, with its PCCC type code (pycomm3
/// `cip/pccc.py`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FileKind {
    /// Outputs (O).
    Output,
    /// Inputs (I).
    Input,
    /// Status (S).
    Status,
    /// Bits (B).
    Bit,
    /// Timers (T).
    Timer,
    /// Counters (C).
    Counter,
    /// Control (R).
    Control,
    /// Integers (N).
    Integer,
    /// Floats (F).
    Float,
    /// Strings (ST).
    String,
    /// Long integers (L).
    Long,
}

impl FileKind {
    /// The PCCC type code.
    pub fn code(self) -> u8 {
        match self {
            FileKind::Output => 0x82,
            FileKind::Input => 0x83,
            FileKind::Status => 0x84,
            FileKind::Bit => 0x85,
            FileKind::Timer => 0x86,
            FileKind::Counter => 0x87,
            FileKind::Control => 0x88,
            FileKind::Integer => 0x89,
            FileKind::Float => 0x8a,
            FileKind::String => 0x8d,
            FileKind::Long => 0x91,
        }
    }

    /// The bytes of one element, where pycomm3 gives it: timers and
    /// counters 6, strings 84, floats and longs 4. Bits, integers and the
    /// rest are 16-bit words.
    pub fn element_bytes(self) -> usize {
        match self {
            FileKind::Timer | FileKind::Counter => 6,
            FileKind::String => 84,
            FileKind::Float | FileKind::Long => 4,
            _ => 2,
        }
    }
}

/// One PCCC data file.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DataFile {
    /// Its number.
    pub number: u16,
    /// Its type.
    pub kind: FileKind,
}

/// A MicroLogix's default data files: O0, I1, S2, B3, T4, C5, R6, N7
/// (RSLinx help, search summary). Whether F8, ST9 and L exist by default,
/// and the default element counts, are not confirmed.
pub fn data_files() -> [DataFile; 8] {
    use FileKind::*;
    let kinds = [Output, Input, Status, Bit, Timer, Counter, Control, Integer];
    std::array::from_fn(|i| DataFile {
        number: i as u16,
        kind: kinds[i],
    })
}

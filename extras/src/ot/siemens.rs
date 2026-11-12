//! Siemens SIMATIC: the S7-1200, S7-1500 and S7-300 CPUs, and the SIMATIC
//! HMI Comfort Panel.
//!
//! The CPUs' main protocol is S7comm on TCP 102, over COTP and TPKT. Core
//! has no S7comm view yet (it is being built in
//! `src/stdlib/protocols/s7comm.rs` on another branch), so each CPU profile
//! keeps what that view needs in an [`S7`] record: rack and slot, the
//! module identification list (SZL 0x0011) beyond the identity, the PDU
//! size, how classic S7comm access is limited, and whether the CPU speaks
//! S7CommPlus. The component identification list (SZL 0x001C) comes from
//! the [`Identity`]: system name from `station`, module name from
//! `module`, plant designation from `location`, copyright, serial and
//! module type name from `copyright`, `serial` and `model`.
//!
//! Sources, besides the research note: nmap `s7-info.nse`, Wireshark
//! `packet-s7comm.c` and `packet-s7comm_szl_ids.c`, the Wireshark S7comm
//! sample captures of a real IM151-8 PN/DP CPU, HoneyPLC's SNMP walks and
//! nmap scans of real CPUs (Lopez-Morales et al., CCS 2020), the Snap7
//! reference manual, and the Siemens datasheets each value names.

use fictionet::Cx;
use fictionet::stdlib::devices::identity::{Identity, Version};
use fictionet::stdlib::devices::memory::Layout;
use fictionet::stdlib::devices::modbus::{Mapped, MemoryMap, ModbusView};
use fictionet::stdlib::devices::plc::{self, Controller};
use fictionet::stdlib::devices::process::Shared;
use fictionet::stdlib::devices::station::Station;
use fictionet::stdlib::network::tcp;
use std::sync::Arc;

use super::serve::{Field, Page, Version as Http, Web};
use super::stack::Stack;
use super::{Snmp, Unit};

/// The S7comm TCP port (RFC 1006 ISO transport over TCP).
pub const S7_PORT: u16 = 102;

/// S7comm error class and code for "password needed" (Wireshark
/// `packet-s7comm.c`; Snap7 `s7_types.h`).
pub const PASSWORD_NEEDED: u16 = 0xd241;

/// S7comm error for an SZL id the CPU does not have: 0xD402 with data
/// return code 0x0A, as the real IM151-8 answered SZL 0x0C91 in the
/// Wireshark sample captures.
pub const SZL_NOT_AVAILABLE: u16 = 0xd402;

/// The code a CPU with PUT/GET off returns for every classic S7comm read:
/// error class 0x81, code 0x04, "service not implemented on the module or
/// frame error". python-snap7's error reference reports it for an
/// S7-1500; it is not 0x8500 ("data over PDU").
pub const PUT_GET_REFUSED: u16 = 0x8104;

/// What an S7 CPU's S7comm server needs beyond its [`Identity`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct S7 {
    /// The rack the CPU is in. A client's remote TSAP is
    /// `(connection type << 8) + rack * 0x20 + slot`, connection type 1
    /// for PG, 2 for OP, 3 to 0x10 for S7 basic (Snap7, plc_connection).
    pub rack: u8,
    /// The slot the CPU is in.
    pub slot: u8,
    /// The PDU size the CPU answers Setup Communication with, where a
    /// capture shows it.
    pub pdu: Option<u16>,
    /// SZL 0x0011 index 1, the module's type: BGTyp, Ausbg and Ausbe,
    /// where a capture shows them.
    pub module_type: Option<ModuleType>,
    /// SZL 0x0011 index 0x81's boot loader version, where a capture shows
    /// it.
    pub boot_loader: Option<Version>,
    /// SZL 0x001C index 9: manufacturer id, profile id and
    /// profile-specific type, where a capture shows them.
    pub manufacturer: Option<[u16; 3]>,
    /// How classic S7comm reaches the CPU's memory.
    pub access: Access,
    /// Which S7CommPlus the CPU speaks.
    pub plus: Plus,
}

/// SZL 0x0011's module type words.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ModuleType {
    /// BGTyp.
    pub bg_type: u16,
    /// Ausbg.
    pub ausbg: u16,
    /// Ausbe.
    pub ausbe: u16,
}

/// How classic S7comm reaches a CPU.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Access {
    /// Every service answers: reads, writes, block upload and download,
    /// run and stop. A protection password, when set, is asked for with
    /// [`PASSWORD_NEEDED`] (S7-300; Snap7 manual).
    Full,
    /// Only what an HMI uses answers: DB, I, Q and M reads and writes,
    /// Read SZL, and multi-variable reads and writes. Timers, counters,
    /// the block directory, date and time, run and stop, and block upload
    /// and download do not (S7-1200 and S7-1500; Snap7 manual pp. 33 and
    /// 34). DB access also needs the DB's optimized block access off.
    Hmi {
        /// Whether PUT/GET is permitted. With it off, memory reads and
        /// writes are refused and SZL reads still answer.
        put_get: bool,
        /// The code a refused read gets, where a source confirms it.
        refusal: Option<u16>,
    },
}

/// Which S7CommPlus a CPU speaks beside classic S7comm (protocol id 0x72
/// where S7comm has 0x32).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Plus {
    /// None: classic S7comm only.
    None,
    /// The integrity-protected version: S7-1200 V4.0 and later, and the
    /// S7-1500 (Lei et al., Black Hat EU 2017).
    Integrity,
    /// The integrity-protected version, also over TLS: S7-1200 V4.3 and
    /// later (TLS 1.3 from V4.5), S7-1500 V2.9 and later (research note;
    /// S7CommPlusDriver).
    Tls,
}

/// The stack of the S7-1200 and S7-1500, from HoneyPLC's nmap scans of
/// real CPUs (`s7-1200-nmap-fingerprint.txt`, `s7-1500-nmap-fingerprint.txt`;
/// neither is in nmap-os-db). The two differ only in the window.
const fn s7_1x00(window: u16) -> Stack {
    Stack {
        // TG=20 on every reply; the MIB's ipDefaultTTL is 30 (HoneyPLC
        // S7-1200 and S7-1500 MIB walks). DF=N, DFI=N.
        segments: tcp::Ipv4 {
            ttl: 30,
            dont_fragment: false,
        },
        resets: tcp::Ipv4 {
            ttl: 30,
            dont_fragment: false,
        },
        icmp_ttl: 30,
        icmp_dont_fragment: false,
        window,
        // OPS: O1=M5B4 O2=M578 O3=M280 O4=M5B4 O5=M218 O6=M109, the MSS of
        // each probe echoed, 1460 at most and for probe 4, which has none.
        mss: tcp::Mss::Peer { max: 1460 },
        window_scale: None,
        sack: false,
        timestamps: false,
        options: tcp::OptionLayout {
            order: tcp::OptionOrder::WindowBeforeSack,
            align: false,
        },
        closed_port: tcp::ClosedPort::Reset,
        // U1(R=N).
        udp_unreachable: false,
        // IE(R=Y ... CD=S).
        ping: true,
        echo_nonzero_code: true,
    }
}

/// The S7-1200 stack: window 0x2000.
pub const S7_1200_STACK: Stack = s7_1x00(0x2000);

/// The S7-1500 stack: window 0x1000. Its RSTs to T5 to T7 carry window 0,
/// as every reset here does.
pub const S7_1500_STACK: Stack = s7_1x00(0x1000);

/// Siemens' name in the identity. SNMP sysDescr on the S7-1200 and S7-1500
/// starts "Siemens, SIMATIC S7" (HoneyPLC MIB walks).
const VENDOR: &str = "Siemens";

/// The copyright string of SZL 0x001C index 4, from the real IM151-8
/// capture. Not confirmed on the S7-1200 or S7-1500.
const COPYRIGHT: &str = "Original Siemens Equipment";

/// An S7-1200 CPU at firmware V4.5.1, the most common exposed firmware
/// (Modat 2026: 1,686 devices).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum S71200 {
    /// CPU 1214C AC/DC/RLY, 6ES7 214-1AG40-0XB0 (1,521 exposed, Modat).
    Cpu1214C,
    /// CPU 1215C AC/DC/RLY, 6ES7 215-1AG40-0XB0 (1,490 exposed, Modat).
    Cpu1215C,
}

impl S71200 {
    /// The module type name. The "CPU 1212C" pattern is HoneyPLC's
    /// edited Snap7 table; a real V4.x CPU's string is not confirmed.
    fn model(self) -> &'static str {
        match self {
            S71200::Cpu1214C => "CPU 1214C",
            S71200::Cpu1215C => "CPU 1215C",
        }
    }

    /// The order number (Modat 2026).
    fn order_number(self) -> &'static str {
        match self {
            S71200::Cpu1214C => "6ES7 214-1AG40-0XB0",
            S71200::Cpu1215C => "6ES7 215-1AG40-0XB0",
        }
    }

    /// What `unit` says it is.
    pub fn identity(self, unit: &Unit) -> Identity {
        Identity {
            vendor: VENDOR.into(),
            product: self.model().into(),
            model: self.model().into(),
            order_number: self.order_number().into(),
            serial: unit.serial.clone(),
            firmware: unit.firmware.unwrap_or(Version {
                major: 4,
                minor: 5,
                patch: 1,
            }),
            station: unit.station.clone(),
            module: self.model().into(),
            location: unit.location.clone(),
            copyright: COPYRIGHT.into(),
            ..Identity::default()
        }
    }

    /// The memory areas, from the CPU 1214C V4.5 datasheet: bit memory
    /// 8 KB, process image 1 KB of inputs and 1 KB of outputs. The
    /// S7-1200 keeps IEC timers and counters in data blocks and has no S7
    /// timers or counters. The CPU 1215C's datasheet was not read; these
    /// are the 1214C's sizes.
    pub fn layout(self) -> Layout {
        Layout {
            inputs: 1024,
            outputs: 1024,
            markers: 8192,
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

    /// What the S7comm view needs: rack 0, slot 1 (Snap7 table; ifDescr
    /// "Rack 0, Slot 1"), HMI-only classic access with PUT/GET off, the
    /// default from V4.0 (secondary sources only; not confirmed from a
    /// Siemens manual), and S7CommPlus over TLS. The PDU size the 1200
    /// negotiates and its refusal code are not confirmed.
    pub fn s7(self) -> S7 {
        S7 {
            rack: 0,
            slot: 1,
            pdu: None,
            module_type: None,
            boot_loader: None,
            manufacturer: None,
            access: Access::Hmi {
                put_get: false,
                refusal: None,
            },
            plus: Plus::Tls,
        }
    }

    /// The SNMP system group. The format is a real CPU 1212C's at firmware
    /// V2.2 (HoneyPLC S7-1200 MIB): "CPU-1200" with a dash, "FW: V." with a
    /// dot after the V, the serial with no "S C-" prefix. Its form at
    /// firmware 4.x is not confirmed, nor whether sysObjectID .0.0 is real.
    pub fn snmp(self, unit: &Unit) -> Snmp {
        Snmp {
            descr: format!(
                "Siemens, SIMATIC S7, CPU-1200, {}, HW: 2, FW: V.4.5.1, {}",
                self.order_number(),
                unit.serial
            ),
            object_id: vec![0, 0],
            services: 76,
            interfaces: vec![
                "Siemens SIMATIC S7, internal, Rack 0, Slot 1".into(),
                "Siemens SIMATIC S7, Ethernet Port 1, link, 100 Mbit, full duplex, autonegotiation"
                    .into(),
            ],
            default_ttl: 30,
        }
    }

    /// The MAC prefix of the HoneyPLC unit, 00:1C:06 (S7-1200 MIB).
    pub const MAC_PREFIX: [u8; 3] = [0x00, 0x1c, 0x06];

    /// The device's views: the web server on TCP 80, and Modbus/TCP on 502
    /// when the program runs the MB_SERVER block (`modbus` gives its map).
    /// S7comm on 102 waits for core's S7comm view, SNMP on UDP 161 for an
    /// SNMP agent, and HTTPS on 443 for a TLS identity with the CPU's
    /// certificate.
    pub fn station(
        self,
        fcx: &Cx,
        plc: Shared<dyn Controller>,
        modbus: Option<MemoryMap>,
    ) -> Station {
        let mut station = Station::new()
            .look(S7_1200_STACK.look(fcx))
            .view(s7_1200_web());
        if let Some(map) = modbus {
            station = station.view(ModbusView::new(Arc::new(Mapped::new(plc, map))));
        }
        station
    }
}

/// The S7-1200 web server's answer to every path nmap tries: a redirect to
/// `/Default.mwsl` with an empty body and no Server field
/// (`nmap-service-probes` line 9049).
fn s7_1200_web() -> Web {
    let moved = Page {
        version: Http::Http10,
        code: 302,
        reason: "Object Moved",
        fields: vec![
            Field {
                name: "Content-Type",
                value: "text/html".into(),
                spaced: false,
            },
            Field::new("Content-Length", "0"),
            Field::new("Connection", "close"),
            Field::new("Location", "/Default.mwsl"),
        ],
        body: Vec::new(),
    };
    Web {
        port: 80,
        pages: Vec::new(),
        missing: moved,
    }
}

/// An S7-1500 CPU.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum S71500 {
    /// CPU 1511-1 PN, 6ES7 511-1AK02-0AB0, at firmware V2.5, the version
    /// its datasheet describes (eshop.technoline.cz datasheet).
    Cpu1511_1Pn,
}

impl S71500 {
    /// What `unit` says it is. The module name "CPU 1511-1 PN" is
    /// HoneyPLC's edited table; the real SZL string is not confirmed.
    pub fn identity(self, unit: &Unit) -> Identity {
        Identity {
            vendor: VENDOR.into(),
            product: "CPU 1511-1 PN".into(),
            model: "CPU 1511-1 PN".into(),
            order_number: "6ES7 511-1AK02-0AB0".into(),
            serial: unit.serial.clone(),
            firmware: unit.firmware.unwrap_or(Version {
                major: 2,
                minor: 5,
                patch: 0,
            }),
            station: unit.station.clone(),
            module: "CPU 1511-1 PN".into(),
            location: unit.location.clone(),
            copyright: COPYRIGHT.into(),
            ..Identity::default()
        }
    }

    /// The memory areas, from the CPU 1511-1 PN datasheet: bit memory
    /// 16 KB, process image 32 KB of inputs and 32 KB of outputs, 2048 S7
    /// timers and 2048 S7 counters.
    pub fn layout(self) -> Layout {
        Layout {
            inputs: 32 * 1024,
            outputs: 32 * 1024,
            markers: 16 * 1024,
            timers: 2048,
            counters: 2048,
            data_blocks: Vec::new(),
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

    /// What the S7comm view needs: rack 0, slot 1 (Snap7 table), HMI-only
    /// classic access with PUT/GET off, refused with [`PUT_GET_REFUSED`]
    /// (python-snap7 error reference), and integrity-protected S7CommPlus;
    /// TLS needs firmware V2.9. The PDU size is not confirmed.
    pub fn s7(self) -> S7 {
        S7 {
            rack: 0,
            slot: 1,
            pdu: None,
            module_type: None,
            boot_loader: None,
            manufacturer: None,
            access: Access::Hmi {
                put_get: false,
                refusal: Some(PUT_GET_REFUSED),
            },
            plus: Plus::Integrity,
        }
    }

    /// The SNMP system group. The format is a real CPU 1511-1 PN's at
    /// firmware V1.8.3 (HoneyPLC S7-1500 MIB): "CPU1511-1 PN" with no
    /// space, the "S C-" serial. Its form at V2.5 is not confirmed.
    pub fn snmp(self, unit: &Unit) -> Snmp {
        Snmp {
            descr: format!(
                "Siemens, SIMATIC S7, CPU1511-1 PN, 6ES7 511-1AK02-0AB0, HW: 2, FW: V2.5.0, {}",
                unit.serial
            ),
            object_id: vec![0, 0],
            services: 78,
            interfaces: vec![
                "Siemens, SIMATIC S7, internal, X1".into(),
                "Siemens, SIMATIC S7, Ethernet Port, X1 P1R".into(),
                "Siemens, SIMATIC S7, Ethernet Port, X1 P2R".into(),
            ],
            default_ttl: 30,
        }
    }

    /// The device's views. A real CPU 1511-1 PN at V1.8.3 listens on TCP
    /// 102 alone (HoneyPLC MIB), and the web server is off by default, so
    /// none of core's views apply: S7comm waits for core's S7comm view,
    /// and SNMP (UDP 161) and the PROFINET context manager (UDP 34964) for
    /// theirs. The station still carries the CPU's stack.
    pub fn station(self, fcx: &Cx) -> Station {
        Station::new().look(S7_1500_STACK.look(fcx))
    }
}

/// The S7-300 stack, from nmap-os-db's "Siemens Simatic 300 programmable
/// logic controller" (line 105632, the same as HoneyPLC's scan). The real
/// IM151-8 in the Wireshark captures shows TTL 30 and window 4096 instead:
/// S7-300 CPUs and CPs differ, and this profile keeps to the one entry.
pub const S7_300_STACK: Stack = Stack {
    // TG=80 throughout, DF=N, DFI=N.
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
    // W1 to W6 = 800.
    window: 0x800,
    // O1=M5B4 O2=M578 O5=M218 O6=M109 echo the probes' MSS; O3 and O4
    // read M200 (512) where the probes asked 640 and none, which this
    // stack does not reproduce.
    mss: tcp::Mss::Peer { max: 1460 },
    window_scale: None,
    sack: false,
    timestamps: false,
    options: tcp::OptionLayout {
        order: tcp::OptionOrder::WindowBeforeSack,
        align: false,
    },
    closed_port: tcp::ClosedPort::Reset,
    // U1 answers, though with a bad UDP checksum in the quoted packet
    // (RUCK=1B88), which this stack does not reproduce.
    udp_unreachable: true,
    ping: true,
    // IE CD=Z: the reply's code is zero whatever the request's. Core
    // either echoes a nonzero code or drops the request; dropping it is
    // nearer.
    echo_nonzero_code: false,
};

/// An S7-300 CPU.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum S7300 {
    /// CPU 315-2 PN/DP, 6ES7 315-2EH14-0AB0 (162 exposed, Modat 2026), at
    /// firmware V3.2, the version its datasheet describes.
    Cpu315_2PnDp,
    /// IM151-8 PN/DP CPU, 6ES7 151-8AB01-0AB0, firmware V3.2.6: the ET 200S
    /// CPU in the Wireshark S7comm sample captures, the one S7 CPU whose
    /// SZL contents a real capture shows.
    Im151_8PnDp,
}

impl S7300 {
    fn model(self) -> &'static str {
        match self {
            // "CPU 315-2 PN/DP" is the catalog name; its SZL string is not
            // confirmed.
            S7300::Cpu315_2PnDp => "CPU 315-2 PN/DP",
            // SZL 0x001C index 2 and 7 in the capture.
            S7300::Im151_8PnDp => "IM151-8 PN/DP CPU",
        }
    }

    /// What `unit` says it is. A real station name comes from the
    /// engineering project, such as "SIMATIC 300(1)" (`s7-info.nse`
    /// sample) or "IM151-8-CPU" (the capture). Serials read "S C-" and 12
    /// characters on the S7-300 (the captures, `s7-info.nse`).
    pub fn identity(self, unit: &Unit) -> Identity {
        Identity {
            vendor: VENDOR.into(),
            product: self.model().into(),
            model: self.model().into(),
            order_number: match self {
                S7300::Cpu315_2PnDp => "6ES7 315-2EH14-0AB0",
                S7300::Im151_8PnDp => "6ES7 151-8AB01-0AB0",
            }
            .into(),
            serial: unit.serial.clone(),
            firmware: unit.firmware.unwrap_or(match self {
                S7300::Cpu315_2PnDp => Version {
                    major: 3,
                    minor: 2,
                    patch: 0,
                },
                S7300::Im151_8PnDp => Version {
                    major: 3,
                    minor: 2,
                    patch: 6,
                },
            }),
            station: unit.station.clone(),
            module: self.model().into(),
            // The capture's plant designation is empty (null bytes).
            location: unit.location.clone(),
            copyright: COPYRIGHT.into(),
            ..Identity::default()
        }
    }

    /// The memory areas. CPU 315-2 PN/DP datasheet (V3.2): bit memory
    /// 2048 bytes, 256 timers, 256 counters, and 2048 bytes of process
    /// image each way (128 by default; the full 2048 are addressable). The
    /// IM151-8's sizes are not in the research, so its layout is empty and
    /// the world sets it.
    pub fn layout(self) -> Layout {
        match self {
            S7300::Cpu315_2PnDp => Layout {
                inputs: 2048,
                outputs: 2048,
                markers: 2048,
                timers: 256,
                counters: 256,
                data_blocks: Vec::new(),
            },
            S7300::Im151_8PnDp => Layout::default(),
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

    /// What the S7comm view needs: rack 0, slot 2, always (Snap7), full
    /// classic access, no S7CommPlus. From the IM151-8 capture: PDU 240
    /// (asked 480 or 1920), BGTyp 0x00C0, Ausbg 3, Ausbe 1, boot loader
    /// 32.9.9, index 9 = 002a f600 0001. Those are the IM151-8's; the CPU
    /// 315-2 PN/DP's are not confirmed.
    pub fn s7(self) -> S7 {
        let captured = self == S7300::Im151_8PnDp;
        S7 {
            rack: 0,
            slot: 2,
            pdu: captured.then_some(240),
            module_type: captured.then_some(ModuleType {
                bg_type: 0x00c0,
                ausbg: 3,
                ausbe: 1,
            }),
            boot_loader: captured.then_some(Version {
                major: 32,
                minor: 9,
                patch: 9,
            }),
            manufacturer: captured.then_some([0x002a, 0xf600, 0x0001]),
            access: Access::Full,
            plus: Plus::None,
        }
    }

    /// The SNMP system group of a CP 343-1 in slot 4 in front of the CPU
    /// (HoneyPLC S7-300 MIB). MAC prefix 00:0E:8C.
    pub fn snmp(self) -> Snmp {
        Snmp {
            descr: "Siemens, SIMATIC, S7-300".into(),
            object_id: vec![0, 0],
            services: 72,
            interfaces: vec![
                "Siemens, SIMATIC NET, CP343-1 PN, 6GK7 343-1EX21-0XE0, HW: Version 2, FW: Version V1.1.13, Fast Ethernet Port 1, Rack 0, Slot 4, 100 Mbit, full duplex, autonegotiation".into(),
            ],
            default_ttl: 60,
        }
    }

    /// The device's views: the web server on TCP 80 when `web` (the CPU's
    /// or the CP's web server is on). S7comm on 102 waits for core's
    /// S7comm view, SNMP through the CP for an SNMP agent.
    pub fn station(self, fcx: &Cx, web: bool) -> Station {
        let station = Station::new().look(S7_300_STACK.look(fcx));
        if web {
            station.view(s7_300_web())
        } else {
            station
        }
    }
}

/// The S7-300 web server's answer to `/`: a redirect to `/Portal0000.htm`
/// with an "Error" page (`nmap-service-probes` line 9048). Other fields
/// before the body are not in the match and are left out.
fn s7_300_web() -> Web {
    let moved = Page {
        version: Http::Http10,
        code: 302,
        reason: "",
        fields: vec![Field::new("Location", "/Portal0000.htm")],
        body: b"<HTML><HEAD><TITLE>Error</TITLE></HEAD>\r\n<BODY><CENTER><H2>/<BR><BR>302 : MOVED TEMPORARILY</H2></CENTER></BODY></HTML>".to_vec(),
    };
    Web {
        port: 80,
        pages: Vec::new(),
        missing: moved,
    }
}

/// A SIMATIC HMI Comfort Panel, such as a TP700 Comfort, running WinCC
/// Comfort. The panel holds HMI tags bound to PLC addresses and no process
/// memory of its own: core's [`Hmi`](fictionet::stdlib::devices::hmi::Hmi)
/// polls the PLC; the panel's own client of the CPU is S7comm on TCP 102,
/// which waits for core's S7comm client.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ComfortPanel;

impl ComfortPanel {
    /// The ports the panel serves, from the WinCC Runtime Professional
    /// V15.1 readme ("Communication connections for Panels and WinCC
    /// Runtime Advanced"): Telnet 23, web 80 and 443, DCOM 135, Device
    /// Manager 5001, SCS 5002, OPC UA 4870, Sm@rtServer 5800 and 5900 (off
    /// by default, SSA-286838), PROFINET context manager UDP 34964.
    pub const PORTS: [u16; 9] = [23, 80, 135, 443, 4870, 5001, 5002, 5800, 5900];

    /// The panel's views: the Miniweb server on TCP 80. The rest of its
    /// ports wait for services core has codecs for and no device view
    /// (Telnet, TLS, OPC UA, DCE/RPC) or no codec at all (Device Manager,
    /// SCS). Its stack's look is not confirmed, so the station keeps
    /// core's.
    pub fn station(self) -> Station {
        Station::new().view(miniweb())
    }
}

/// Miniweb's answer to `/`: a redirect to `/Default.html`
/// (`nmap-service-probes` line 9050). Its 404 page is titled "MiniWeb
/// Client Workbench" with stylesheet `/CSS/MiniWeb.css` (line 14669); the
/// rest of that page is not known, so every path gets the redirect.
fn miniweb() -> Web {
    let moved = Page {
        version: Http::Http10,
        code: 302,
        reason: "Object Moved",
        fields: vec![
            Field {
                name: "Content-Type",
                value: "text/html".into(),
                spaced: false,
            },
            Field::new("Content-Length", "0"),
            Field::new("Connection", "close"),
            Field::new("Location", "/Default.html"),
        ],
        body: Vec::new(),
    };
    Web {
        port: 80,
        pages: Vec::new(),
        missing: moved,
    }
}

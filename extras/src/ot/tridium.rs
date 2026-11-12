//! Tridium Niagara: the JACE-8000 building controller running Niagara 4,
//! the most exposed OT device type (Censys, March 2026: 40,200).
//!
//! Its station protocol is Fox on TCP 1911 (4911 over TLS), which core has
//! no view for yet. The hello exchange needs no login and is what scanners
//! read; [`FoxHello`] keeps its fields. Everything after the hello needs
//! credentials.
//!
//! Sources, besides the research note: nmap's Fox probe and matches
//! (`nmap-service-probes` lines 16781 to 16787) and `fox-info.nse`,
//! Tridium's "Demystifying Fox" and the Niagara 4 Hardening Guide
//! (January 17, 2025), and nmap-os-db.

use std::net::IpAddr;

use fictionet::Cx;
use fictionet::stdlib::devices::identity::{Identity, Version};
use fictionet::stdlib::devices::station::Station;
use fictionet::stdlib::network::tcp;

use super::Unit;
use super::serve::{Field, Page, Version as Http, Web};
use super::stack::Stack;

/// Fox, plain.
pub const FOX_PORT: u16 = 1911;

/// Fox over TLS ("foxs").
pub const FOXS_PORT: u16 = 4911;

/// The platform daemon over TLS; the hardening guide says the platform
/// defaults to TLS only on this port.
pub const PLATFORM_TLS_PORT: u16 = 5011;

/// The fields of a station's answer to a Fox hello that `fox-info.nse`
/// reads. Each is typed as Fox types it: `s:` strings, `i:` integers.
/// Where the sources show no real JACE's value, the field is `None`.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct FoxHello {
    /// fox.version.
    pub fox_version: Option<String>,
    /// hostName.
    pub host_name: Option<String>,
    /// hostAddress.
    pub host_address: Option<String>,
    /// app.name: "Station" for a station.
    pub app_name: String,
    /// app.version: the Niagara version.
    pub app_version: String,
    /// vm.name.
    pub vm_name: Option<String>,
    /// vm.version.
    pub vm_version: Option<String>,
    /// os.name.
    pub os_name: Option<String>,
    /// timeZone.
    pub time_zone: Option<String>,
    /// hostId.
    pub host_id: Option<String>,
    /// vmUuid.
    pub vm_uuid: Option<String>,
    /// brandId.
    pub brand_id: Option<String>,
}

/// The JACE-8000's stack, from nmap-os-db's entry for a JACE-8000 on
/// platform qnx-jace-n4-titan-am355x-hs, Niagara 4.7.110.32 (the second
/// "QNX RTOS" entry, near line 102229). Whether newer firmware changed it
/// is not confirmed.
pub const JACE_8000_STACK: Stack = Stack {
    // T1 DF=Y TG=40; T4 to T7 DF=N TG=40.
    segments: tcp::Ipv4 {
        ttl: 64,
        dont_fragment: true,
    },
    resets: tcp::Ipv4 {
        ttl: 64,
        dont_fragment: false,
    },
    // U1 TG=FF.
    icmp_ttl: 255,
    icmp_dont_fragment: false,
    window: 0x8000,
    // O1 = M5B4NW0NNT11SNN: MSS 1460, window scale 0, timestamps, SACK
    // permitted, in an order core's two layouts do not have; core sends
    // M5B4NW0NNSNNT11.
    mss: tcp::Mss::Fixed(1460),
    window_scale: Some(0),
    sack: true,
    timestamps: true,
    options: tcp::OptionLayout {
        order: tcp::OptionOrder::WindowBeforeSack,
        align: true,
    },
    closed_port: tcp::ClosedPort::Reset,
    udp_unreachable: true,
    ping: true,
    echo_nonzero_code: true,
};

/// A Niagara controller.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Jace {
    /// JACE-8000 at Niagara 4.7.110.32, the version nmap-os-db's entry
    /// records.
    Jace8000,
}

impl Jace {
    const VERSION: Version = Version {
        major: 4,
        minor: 7,
        patch: 110,
    };

    /// What `unit` says it is; `firmware` is the Niagara version, whose
    /// fourth part (32) a [`Version`] has no room for.
    pub fn identity(self, unit: &Unit) -> Identity {
        Identity {
            vendor: "Tridium".into(),
            product: "JACE-8000".into(),
            model: "JACE-8000".into(),
            order_number: "JACE-8000".into(),
            serial: unit.serial.clone(),
            firmware: unit.firmware.unwrap_or(Self::VERSION),
            station: unit.station.clone(),
            location: unit.location.clone(),
            application: "Station".into(),
            ..Identity::default()
        }
    }

    /// The hello fields: app.name "Station" and the Niagara version. A
    /// real JACE's os.name, vm and host fields are not confirmed.
    pub fn fox_hello(self, unit: &Unit) -> FoxHello {
        let app_version = match unit.firmware {
            Some(v) => format!("{}.{}.{}", v.major, v.minor, v.patch),
            None => "4.7.110.32".into(),
        };
        FoxHello {
            app_name: "Station".into(),
            app_version,
            ..FoxHello::default()
        }
    }

    /// The device's views: the station web server on TCP 80, whose answer
    /// to `/` under Niagara 4 is a redirect to `/ord` at the address the
    /// client reached (`nmap-service-probes` line 10526); `address` is the
    /// host's. Fox on 1911 waits for its view, HTTPS (443), Foxs (4911) and
    /// the platform (5011) for TLS identities, BACnet/IP (UDP 47808) for a
    /// BACnet device view.
    pub fn station(self, fcx: &Cx, address: IpAddr) -> Station {
        let host = match address {
            IpAddr::V4(a) => a.to_string(),
            IpAddr::V6(a) => format!("[{a}]"),
        };
        let found = Page {
            version: Http::Http11,
            code: 302,
            reason: "Found",
            fields: vec![
                Field::new("Location", format!("http://{host}/ord")),
                Field::new("Content-Length", "0"),
            ],
            body: Vec::new(),
        };
        Station::new().look(JACE_8000_STACK.look(fcx)).view(Web {
            port: 80,
            pages: Vec::new(),
            missing: found,
        })
    }
}

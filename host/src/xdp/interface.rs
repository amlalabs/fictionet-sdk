//! What the host says about the data interface, the checks that must pass
//! before it is taken over, and the settings changed to take it.
//!
//! The facts come from sysfs, procfs, `getifaddrs(3)` and two ethtool
//! ioctls. The checks are pure functions of them and of the caller's
//! [`Requirements`]. The only changes made to the interface are its MTU and
//! its channel count, and [`take_over`] puts both back if taking the
//! interface fails after it changed them.

use std::fmt;
use std::fs;
use std::io;
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr};
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
use std::str::FromStr;

use super::{OpenError, Stage};

/// What the device must be for one AF_XDP socket on one queue to see every
/// frame. The caller chooses them for its hardware;
/// [`Requirements::ec2_ena`] is an EC2 instance's Elastic Network Adapter.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Requirements {
    /// The driver the interface must have, as ethtool names it, or `None`
    /// for any driver.
    pub driver: Option<DriverName>,
    /// The MTU the interface is set to and must read back.
    pub mtu: u32,
    /// What the driver needs of the channel count before it attaches XDP.
    pub channel_limit: ChannelLimit,
}

impl Requirements {
    /// An EC2 Elastic Network Adapter (driver `ena`) at MTU 1500, the most
    /// an internet gateway carries. ENA attaches XDP only while at most
    /// half its channels are in use.
    pub fn ec2_ena() -> Self {
        Self {
            driver: Some(DriverName("ena".into())),
            mtu: 1500,
            channel_limit: ChannelLimit::HalfOfMaximum,
        }
    }
}

/// What a driver needs of its channel count before it attaches XDP.
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum ChannelLimit {
    /// Any count up to the device maximum.
    Maximum,
    /// At most half the device maximum: the driver takes a transmit queue
    /// per channel in use for XDP, as ENA does.
    HalfOfMaximum,
}

impl ChannelLimit {
    /// Whether `channels` combined channels in use fit under a device
    /// maximum of `maximum`.
    fn allows(self, channels: u32, maximum: u32) -> bool {
        match self {
            Self::Maximum => channels <= maximum,
            Self::HalfOfMaximum => channels.saturating_mul(2) <= maximum,
        }
    }
}

impl fmt::Display for ChannelLimit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Maximum => "at most the maximum",
            Self::HalfOfMaximum => "at most half the maximum",
        })
    }
}

/// A Linux interface name: 1 to 15 bytes, not `.` or `..`, with no `/`,
/// `:` or whitespace (`dev_valid_name` in `net/core/dev.c`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InterfaceName(String);

impl InterfaceName {
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

/// An interface name the kernel would not accept.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InvalidName(pub String);

impl fmt::Display for InvalidName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?} is not a Linux interface name", self.0)
    }
}

impl std::error::Error for InvalidName {}

impl FromStr for InterfaceName {
    type Err = InvalidName;

    fn from_str(name: &str) -> Result<Self, InvalidName> {
        let valid = (1..libc::IFNAMSIZ).contains(&name.len())
            && name != "."
            && name != ".."
            && !name
                .bytes()
                .any(|b| b == b'/' || b == b':' || b.is_ascii_whitespace() || b == 0);
        if valid {
            Ok(Self(name.to_owned()))
        } else {
            Err(InvalidName(name.to_owned()))
        }
    }
}

impl fmt::Display for InterfaceName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

/// A driver identity from ethtool, distinct from its version text.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(transparent)]
pub struct DriverName(String);

impl DriverName {
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl From<String> for DriverName {
    fn from(name: String) -> Self {
        Self(name)
    }
}

impl From<&str> for DriverName {
    fn from(name: &str) -> Self {
        Self(name.into())
    }
}

impl fmt::Display for DriverName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// The driver as `ETHTOOL_GDRVINFO` reports it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Driver {
    pub name: DriverName,
    pub version: String,
    pub firmware: String,
    pub bus: String,
}

/// Queue channels as `ETHTOOL_GCHANNELS` reports them. ENA has only
/// combined channels.
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Channels {
    pub combined: u32,
    pub max_combined: u32,
    pub rx: u32,
    pub tx: u32,
}

/// One route in the main routing table.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Route {
    pub interface: String,
    pub destination: IpAddr,
    pub prefix: u8,
}

impl Route {
    pub fn is_default(&self) -> bool {
        self.prefix == 0
    }

    fn contains(&self, address: IpAddr) -> bool {
        match (self.destination, address) {
            (IpAddr::V4(net), IpAddr::V4(ip)) => {
                let mask = u32::MAX
                    .checked_shl(32 - u32::from(self.prefix))
                    .unwrap_or(0);
                u32::from(net) & mask == u32::from(ip) & mask
            }
            (IpAddr::V6(net), IpAddr::V6(ip)) => {
                let mask = u128::MAX
                    .checked_shl(128 - u32::from(self.prefix))
                    .unwrap_or(0);
                u128::from(net) & mask == u128::from(ip) & mask
            }
            _ => false,
        }
    }
}

impl fmt::Display for Route {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{}/{} dev {}",
            self.destination, self.prefix, self.interface
        )
    }
}

/// An established kernel TCP connection, such as the SSH session.
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Connection {
    pub local: SocketAddr,
    pub peer: SocketAddr,
}

/// Everything the startup checks read about the host.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Facts {
    pub name: InterfaceName,
    pub ifindex: u32,
    pub mac: [u8; 6],
    pub up: bool,
    pub mtu: u32,
    /// Receive queues the kernel has for the interface.
    pub rx_queues: u32,
    pub driver: Driver,
    pub channels: Channels,
    /// Interfaces stacked on this one, such as a bridge or bond it is
    /// enslaved to or a VLAN on it (its `upper_*` links in sysfs).
    pub uppers: Vec<String>,
    /// Every address on every interface, by interface name.
    pub addresses: Vec<(String, IpAddr)>,
    /// The main routing table, both families.
    pub routes: Vec<Route>,
    /// Established TCP connections.
    pub connections: Vec<Connection>,
}

/// Why a connection runs over the named interface.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Path {
    /// Its local address is on the interface.
    LocalAddress,
    /// The route to its peer uses the interface.
    Route(Route),
}

/// A reason not to take the interface.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Refusal {
    /// The default route uses it: it is the management path.
    DefaultRoute(Route),
    /// An established connection, such as the SSH session, runs over it.
    Connection(Connection, Path),
    /// A route uses it. The data interface carries none.
    Route(Route),
    /// It has an address. The data interface has none.
    Address(IpAddr),
    /// Another interface is stacked on it: it is a bridge or bond port, or
    /// carries a VLAN, whose traffic, the management path's included,
    /// would go to the socket.
    Upper(String),
    /// Its driver is not the one required.
    Driver {
        found: DriverName,
        required: DriverName,
    },
    /// It is administratively down.
    Down,
    /// Its MTU read back is not the one required.
    Mtu { found: u32, required: u32 },
    /// It has more or fewer than one receive queue, so one socket would not
    /// see every frame.
    ReceiveQueues(u32),
    /// Its channel setting is not one combined channel within the limit
    /// the driver needs to attach XDP.
    Channels {
        channels: Channels,
        limit: ChannelLimit,
    },
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::DefaultRoute(route) => write!(f, "it carries the default route ({route})"),
            Self::Connection(connection, Path::LocalAddress) => write!(
                f,
                "it carries the connection {} to {}, whose local address is on it",
                connection.local, connection.peer
            ),
            Self::Connection(connection, Path::Route(route)) => write!(
                f,
                "it carries the connection {} to {}, routed by {route}",
                connection.local, connection.peer
            ),
            Self::Route(route) => write!(f, "a route uses it ({route})"),
            Self::Address(address) => write!(f, "it has the address {address}"),
            Self::Upper(upper) => write!(f, "{upper} is stacked on it"),
            Self::Driver { found, required } => {
                write!(
                    f,
                    "its driver is {:?}, not {:?}",
                    found.as_str(),
                    required.as_str()
                )
            }
            Self::Down => f.write_str("it is down"),
            Self::Mtu { found, required } => write!(f, "its MTU is {found}, not {required}"),
            Self::ReceiveQueues(queues) => write!(f, "it has {queues} receive queues, not 1"),
            Self::Channels { channels, limit } => write!(
                f,
                "it has {} combined channels of at most {}; XDP needs 1, {limit}",
                channels.combined, channels.max_combined
            ),
        }
    }
}

/// The interface settings [`take_over`] reads and changes.
pub(crate) trait Settings {
    /// Every fact the checks need.
    fn read(&self) -> io::Result<Facts>;
    /// Sets the MTU.
    fn set_mtu(&self, mtu: u32) -> io::Result<()>;
    /// Sets the number of combined channels, keeping the rest.
    fn set_combined_channels(&self, combined: u32) -> io::Result<()>;
}

/// The settings of a live interface, through sysfs, procfs and ethtool.
pub(crate) struct Live<'a>(pub &'a InterfaceName);

impl Settings for Live<'_> {
    fn read(&self) -> io::Result<Facts> {
        read(self.0)
    }

    fn set_mtu(&self, mtu: u32) -> io::Result<()> {
        set_mtu(self.0, mtu)
    }

    fn set_combined_channels(&self, combined: u32) -> io::Result<()> {
        set_combined_channels(self.0, combined)
    }
}

fn step<T>(stage: Stage, result: io::Result<T>) -> Result<T, OpenError> {
    result.map_err(|source| OpenError::Io { stage, source })
}

/// Checks the interface, sets the MTU and one combined channel, checks
/// the facts read back, and calls `attach` with them. Refuses before
/// changing anything if the interface looks like the management path or
/// has the wrong driver. If anything fails after a setting changed, the
/// settings changed go back to what they were.
pub(crate) fn take_over<T>(
    settings: &impl Settings,
    requirements: &Requirements,
    attach: impl FnOnce(Facts) -> Result<T, OpenError>,
) -> Result<T, OpenError> {
    let facts = step(Stage::ReadInterface, settings.read())?;
    let mut refusals = management_refusals(&facts);
    refusals.extend(driver_refusal(&facts, requirements));
    if !refusals.is_empty() {
        return Err(OpenError::Refused(refusals));
    }
    let mut changed = Changed::default();
    let result = (|| {
        if facts.mtu != requirements.mtu {
            step(Stage::SetMtu, settings.set_mtu(requirements.mtu))?;
            changed.mtu = Some(facts.mtu);
        }
        if facts.channels.combined != 1 {
            step(Stage::SetChannels, settings.set_combined_channels(1))?;
            changed.combined_channels = Some(facts.channels.combined);
        }
        let facts = step(Stage::ReadInterface, settings.read())?;
        let mut refusals = management_refusals(&facts);
        refusals.extend(driver_refusal(&facts, requirements));
        refusals.extend(fit_refusals(&facts, requirements));
        if !refusals.is_empty() {
            return Err(OpenError::Refused(refusals));
        }
        attach(facts)
    })();
    result.map_err(|error| match changed.restore(settings) {
        Ok(()) => error,
        Err(restore) => OpenError::Unrestored {
            error: Box::new(error),
            restore,
        },
    })
}

/// The settings [`take_over`] changed, with their values before.
#[derive(Default)]
struct Changed {
    mtu: Option<u32>,
    combined_channels: Option<u32>,
}

impl Changed {
    /// Puts back every changed setting, in the reverse order of the
    /// changes, and reports the first failure.
    fn restore(&self, settings: &impl Settings) -> io::Result<()> {
        let channels = self
            .combined_channels
            .map_or(Ok(()), |combined| settings.set_combined_channels(combined));
        let mtu = self.mtu.map_or(Ok(()), |mtu| settings.set_mtu(mtu));
        channels.and(mtu)
    }
}

/// Reasons the interface may be the management path. Checked before
/// anything on the host changes.
pub fn management_refusals(facts: &Facts) -> Vec<Refusal> {
    let name = facts.name.as_str();
    let mut refusals = Vec::new();
    for route in facts.routes.iter().filter(|route| route.interface == name) {
        refusals.push(if route.is_default() {
            Refusal::DefaultRoute(route.clone())
        } else {
            Refusal::Route(route.clone())
        });
    }
    for connection in &facts.connections {
        let local = facts
            .addresses
            .iter()
            .any(|(interface, address)| interface == name && *address == connection.local.ip());
        if local {
            refusals.push(Refusal::Connection(*connection, Path::LocalAddress));
        } else if let Some(route) = route_to(&facts.routes, connection.peer.ip())
            && route.interface == name
        {
            refusals.push(Refusal::Connection(*connection, Path::Route(route.clone())));
        }
    }
    refusals.extend(
        facts
            .addresses
            .iter()
            .filter(|(interface, _)| interface == name)
            .map(|(_, address)| Refusal::Address(*address)),
    );
    refusals.extend(facts.uppers.iter().cloned().map(Refusal::Upper));
    if !facts.up {
        refusals.push(Refusal::Down);
    }
    refusals
}

/// The interface's driver, if it is not the one required. Checked before
/// anything on the host changes.
pub fn driver_refusal(facts: &Facts, requirements: &Requirements) -> Option<Refusal> {
    let required = requirements.driver.as_ref()?;
    (facts.driver.name != *required).then(|| Refusal::Driver {
        found: facts.driver.name.clone(),
        required: required.clone(),
    })
}

/// Reasons the interface does not fit one socket on one queue at the
/// required MTU. Checked after setting the MTU and channels, on facts read
/// back.
pub fn fit_refusals(facts: &Facts, requirements: &Requirements) -> Vec<Refusal> {
    let mut refusals = Vec::new();
    if facts.mtu != requirements.mtu {
        refusals.push(Refusal::Mtu {
            found: facts.mtu,
            required: requirements.mtu,
        });
    }
    if facts.rx_queues != 1 {
        refusals.push(Refusal::ReceiveQueues(facts.rx_queues));
    }
    let channels = facts.channels;
    let limit = requirements.channel_limit;
    if channels.combined != 1
        || channels.rx != 0
        || channels.tx != 0
        || !limit.allows(channels.combined, channels.max_combined)
    {
        refusals.push(Refusal::Channels { channels, limit });
    }
    refusals
}

/// The longest-prefix route for `address`.
fn route_to(routes: &[Route], address: IpAddr) -> Option<&Route> {
    routes
        .iter()
        .filter(|route| route.contains(address))
        .max_by_key(|route| route.prefix)
}

/// Parses `/proc/net/route`: the IPv4 main table. Fields are hexadecimal
/// in host byte order. Only routes marked up (`RTF_UP`) count.
fn parse_ipv4_routes(text: &str) -> io::Result<Vec<Route>> {
    let mut routes = Vec::new();
    for line in text.lines().skip(1) {
        let fields: Vec<&str> = line.split_whitespace().collect();
        let [interface, destination, _gateway, flags, _, _, _, mask, ..] = fields[..] else {
            return Err(malformed("/proc/net/route", line));
        };
        let hex = |field: &str| {
            u32::from_str_radix(field, 16).map_err(|_| malformed("/proc/net/route", line))
        };
        if hex(flags)? & libc::RTF_UP as u32 == 0 {
            continue;
        }
        let mask = u32::from_be_bytes(hex(mask)?.to_ne_bytes());
        if mask.leading_ones() + mask.trailing_zeros() != 32 {
            return Err(malformed("/proc/net/route", line));
        }
        routes.push(Route {
            interface: interface.to_owned(),
            destination: IpAddr::V4(Ipv4Addr::from(hex(destination)?.to_ne_bytes())),
            prefix: mask.leading_ones() as u8,
        });
    }
    Ok(routes)
}

/// Parses `/proc/net/ipv6_route`: destination and prefix length in
/// hexadecimal, network byte order, and the device last.
fn parse_ipv6_routes(text: &str) -> io::Result<Vec<Route>> {
    let mut routes = Vec::new();
    for line in text.lines() {
        let fields: Vec<&str> = line.split_whitespace().collect();
        let [destination, prefix, .., flags, interface] = fields[..] else {
            return Err(malformed("/proc/net/ipv6_route", line));
        };
        let destination = u128::from_str_radix(destination, 16)
            .map_err(|_| malformed("/proc/net/ipv6_route", line))?;
        let prefix =
            u8::from_str_radix(prefix, 16).map_err(|_| malformed("/proc/net/ipv6_route", line))?;
        let flags =
            u32::from_str_radix(flags, 16).map_err(|_| malformed("/proc/net/ipv6_route", line))?;
        if flags & libc::RTF_UP as u32 == 0 || prefix > 128 {
            continue;
        }
        routes.push(Route {
            interface: interface.to_owned(),
            destination: IpAddr::V6(Ipv6Addr::from(destination)),
            prefix,
        });
    }
    Ok(routes)
}

/// Parses `/proc/net/tcp` or `/proc/net/tcp6` for established
/// connections. Addresses are 32-bit words printed in host byte order.
fn parse_tcp(text: &str) -> io::Result<Vec<Connection>> {
    const ESTABLISHED: &str = "01";
    let mut connections = Vec::new();
    for line in text.lines().skip(1) {
        let fields: Vec<&str> = line.split_whitespace().collect();
        let [_, local, peer, state, ..] = fields[..] else {
            return Err(malformed("/proc/net/tcp", line));
        };
        if state != ESTABLISHED {
            continue;
        }
        let address = |field: &str| -> io::Result<SocketAddr> {
            let (ip, port) = field
                .split_once(':')
                .ok_or_else(|| malformed("/proc/net/tcp", line))?;
            let port =
                u16::from_str_radix(port, 16).map_err(|_| malformed("/proc/net/tcp", line))?;
            let mut bytes = Vec::with_capacity(16);
            for word in ip.as_bytes().chunks(8) {
                let word = std::str::from_utf8(word)
                    .ok()
                    .and_then(|word| u32::from_str_radix(word, 16).ok())
                    .ok_or_else(|| malformed("/proc/net/tcp", line))?;
                bytes.extend_from_slice(&word.to_ne_bytes());
            }
            let ip = match bytes.len() {
                4 => IpAddr::V4(Ipv4Addr::from(<[u8; 4]>::try_from(bytes).unwrap())),
                16 => {
                    let v6 = Ipv6Addr::from(<[u8; 16]>::try_from(bytes).unwrap());
                    v6.to_ipv4_mapped().map_or(IpAddr::V6(v6), IpAddr::V4)
                }
                _ => return Err(malformed("/proc/net/tcp", line)),
            };
            Ok(SocketAddr::new(ip, port))
        };
        connections.push(Connection {
            local: address(local)?,
            peer: address(peer)?,
        });
    }
    Ok(connections)
}

fn malformed(file: &str, line: &str) -> io::Error {
    io::Error::new(
        io::ErrorKind::InvalidData,
        format!("unexpected line in {file}: {line:?}"),
    )
}

/// A file under procfs, or empty text when the file is absent (IPv6 off).
fn read_optional(path: &str) -> io::Result<String> {
    match fs::read_to_string(path) {
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(String::new()),
        other => other,
    }
}

fn sysfs(name: &InterfaceName, attribute: &str) -> io::Result<String> {
    fs::read_to_string(format!("/sys/class/net/{name}/{attribute}"))
        .map(|text| text.trim().to_owned())
}

fn sysfs_number(name: &InterfaceName, attribute: &str, radix: u32) -> io::Result<u32> {
    let text = sysfs(name, attribute)?;
    let digits = text.strip_prefix("0x").unwrap_or(&text);
    u32::from_str_radix(digits, radix).map_err(|_| {
        io::Error::new(
            io::ErrorKind::InvalidData,
            format!("unexpected /sys/class/net/{name}/{attribute}: {text:?}"),
        )
    })
}

fn parse_mac(text: &str) -> Option<[u8; 6]> {
    let bytes: Vec<u8> = text
        .split(':')
        .map(|byte| u8::from_str_radix(byte, 16).ok())
        .collect::<Option<_>>()?;
    bytes.try_into().ok()
}

/// The main routing table, both families.
pub fn routes() -> io::Result<Vec<Route>> {
    let mut routes = parse_ipv4_routes(&fs::read_to_string("/proc/net/route")?)?;
    routes.extend(parse_ipv6_routes(&read_optional("/proc/net/ipv6_route")?)?);
    Ok(routes)
}

/// Reads every fact the checks need.
pub fn read(name: &InterfaceName) -> io::Result<Facts> {
    let mac = sysfs(name, "address")?;
    let mac = parse_mac(&mac).ok_or_else(|| {
        io::Error::new(
            io::ErrorKind::InvalidData,
            format!("unexpected MAC address for {name}: {mac:?}"),
        )
    })?;
    let rx_queues = fs::read_dir(format!("/sys/class/net/{name}/queues"))?
        .filter_map(Result::ok)
        .filter(|entry| entry.file_name().to_string_lossy().starts_with("rx-"))
        .count() as u32;
    let mut uppers = Vec::new();
    for entry in fs::read_dir(format!("/sys/class/net/{name}"))? {
        let file = entry?.file_name();
        if let Some(upper) = file.to_string_lossy().strip_prefix("upper_") {
            uppers.push(upper.to_owned());
        }
    }
    let ethtool = Ethtool::open(name)?;
    let routes = routes()?;
    let mut connections = parse_tcp(&fs::read_to_string("/proc/net/tcp")?)?;
    connections.extend(parse_tcp(&read_optional("/proc/net/tcp6")?)?);
    Ok(Facts {
        name: name.clone(),
        ifindex: sysfs_number(name, "ifindex", 10)?,
        mac,
        up: sysfs_number(name, "flags", 16)? & libc::IFF_UP as u32 != 0,
        mtu: sysfs_number(name, "mtu", 10)?,
        rx_queues,
        driver: ethtool.driver()?,
        channels: ethtool.channels()?.into(),
        uppers,
        addresses: addresses()?,
        routes,
        connections,
    })
}

/// Sets the interface's MTU through sysfs.
/// Sets the MTU with `SIOCSIFMTU`, which needs only `CAP_NET_ADMIN`.
/// Writing `/sys/class/net/<name>/mtu` would also need write access to a
/// root-owned file, which the service's user does not have.
fn set_mtu(name: &InterfaceName, mtu: u32) -> io::Result<()> {
    Ethtool::open(name)?.set_mtu(mtu)
}

/// Sets the interface to `combined` combined channels, keeping the rest.
fn set_combined_channels(name: &InterfaceName, combined: u32) -> io::Result<()> {
    let ethtool = Ethtool::open(name)?;
    let mut channels = ethtool.channels()?;
    channels.combined_count = combined;
    ethtool.set_channels(channels)
}

/// Every address on every interface, from `getifaddrs(3)`.
fn addresses() -> io::Result<Vec<(String, IpAddr)>> {
    let mut list: *mut libc::ifaddrs = std::ptr::null_mut();
    // SAFETY: `list` is a valid place for the result pointer.
    if unsafe { libc::getifaddrs(&mut list) } != 0 {
        return Err(io::Error::last_os_error());
    }
    let mut addresses = Vec::new();
    let mut entry = list;
    while !entry.is_null() {
        // SAFETY: `entry` is a node of the list getifaddrs returned, which
        // stays allocated until freeifaddrs below.
        let node = unsafe { &*entry };
        entry = node.ifa_next;
        if node.ifa_addr.is_null() || node.ifa_name.is_null() {
            continue;
        }
        // SAFETY: `ifa_name` is a NUL-terminated string in the list.
        let name = unsafe { std::ffi::CStr::from_ptr(node.ifa_name) }
            .to_string_lossy()
            .into_owned();
        // SAFETY: `ifa_addr` is non-null and points to a sockaddr whose
        // family says which larger struct it is.
        let family = i32::from(unsafe { (*node.ifa_addr).sa_family });
        let address = match family {
            libc::AF_INET => {
                // SAFETY: an AF_INET address is a `sockaddr_in`.
                let sin = unsafe { &*node.ifa_addr.cast::<libc::sockaddr_in>() };
                IpAddr::V4(Ipv4Addr::from(u32::from_be(sin.sin_addr.s_addr)))
            }
            libc::AF_INET6 => {
                // SAFETY: an AF_INET6 address is a `sockaddr_in6`.
                let sin6 = unsafe { &*node.ifa_addr.cast::<libc::sockaddr_in6>() };
                IpAddr::V6(Ipv6Addr::from(sin6.sin6_addr.s6_addr))
            }
            _ => continue,
        };
        addresses.push((name, address));
    }
    // SAFETY: `list` came from getifaddrs and is freed once; no reference
    // into it outlives this point.
    unsafe { libc::freeifaddrs(list) };
    Ok(addresses)
}

const ETHTOOL_GDRVINFO: u32 = 0x03;
const ETHTOOL_GCHANNELS: u32 = 0x3c;
const ETHTOOL_SCHANNELS: u32 = 0x3d;

/// `struct ethtool_drvinfo`.
#[repr(C)]
struct EthtoolDrvinfo {
    cmd: u32,
    driver: [u8; 32],
    version: [u8; 32],
    fw_version: [u8; 32],
    bus_info: [u8; 32],
    erom_version: [u8; 32],
    reserved2: [u8; 12],
    n_priv_flags: u32,
    n_stats: u32,
    testinfo_len: u32,
    eedump_len: u32,
    regdump_len: u32,
}

/// `struct ethtool_channels`.
#[derive(Clone, Copy)]
#[repr(C)]
pub(crate) struct EthtoolChannels {
    cmd: u32,
    max_rx: u32,
    max_tx: u32,
    max_other: u32,
    max_combined: u32,
    rx_count: u32,
    tx_count: u32,
    other_count: u32,
    combined_count: u32,
}

impl From<EthtoolChannels> for Channels {
    fn from(channels: EthtoolChannels) -> Self {
        Self {
            combined: channels.combined_count,
            max_combined: channels.max_combined,
            rx: channels.rx_count,
            tx: channels.tx_count,
        }
    }
}

/// Ethtool and MTU requests for one interface, over a datagram socket.
struct Ethtool {
    socket: OwnedFd,
    name: [libc::c_char; libc::IFNAMSIZ],
}

impl Ethtool {
    fn open(name: &InterfaceName) -> io::Result<Self> {
        // SAFETY: socket takes only scalars.
        let fd = unsafe { libc::socket(libc::AF_INET, libc::SOCK_DGRAM | libc::SOCK_CLOEXEC, 0) };
        if fd < 0 {
            return Err(io::Error::last_os_error());
        }
        // SAFETY: socket returned a fresh descriptor nothing else owns.
        let socket = unsafe { OwnedFd::from_raw_fd(fd) };
        let mut bytes = [0 as libc::c_char; libc::IFNAMSIZ];
        for (slot, byte) in bytes.iter_mut().zip(name.as_str().bytes()) {
            *slot = byte as libc::c_char;
        }
        Ok(Self {
            socket,
            name: bytes,
        })
    }

    /// Runs one ethtool command whose request and reply are `T`, which
    /// starts with its `u32` command number.
    ///
    /// # Safety
    ///
    /// `T` must be the ethtool struct the command in its first field reads
    /// and writes, with no pointer fields.
    unsafe fn request<T>(&self, data: &mut T) -> io::Result<()> {
        // SAFETY: an all-zero ifreq is valid: a name and a union of plain
        // data and a pointer, which is set below.
        let mut ifreq: libc::ifreq = unsafe { std::mem::zeroed() };
        ifreq.ifr_name = self.name;
        ifreq.ifr_ifru.ifru_data = (data as *mut T).cast();
        // SAFETY: `ifreq` names the interface and points at `data`, which
        // is the struct the command expects (caller's contract) and stays
        // live and exclusive for the call.
        let result =
            unsafe { libc::ioctl(self.socket.as_raw_fd(), libc::SIOCETHTOOL as _, &mut ifreq) };
        if result < 0 {
            Err(io::Error::last_os_error())
        } else {
            Ok(())
        }
    }

    fn driver(&self) -> io::Result<Driver> {
        // SAFETY: all-zero bytes are a valid `ethtool_drvinfo`.
        let mut info: EthtoolDrvinfo = unsafe { std::mem::zeroed() };
        info.cmd = ETHTOOL_GDRVINFO;
        // SAFETY: GDRVINFO reads and writes `struct ethtool_drvinfo`.
        unsafe { self.request(&mut info)? };
        let text = |bytes: &[u8]| {
            let end = bytes.iter().position(|&b| b == 0).unwrap_or(bytes.len());
            String::from_utf8_lossy(&bytes[..end]).into_owned()
        };
        Ok(Driver {
            name: text(&info.driver).into(),
            version: text(&info.version),
            firmware: text(&info.fw_version),
            bus: text(&info.bus_info),
        })
    }

    fn channels(&self) -> io::Result<EthtoolChannels> {
        let mut channels = EthtoolChannels {
            cmd: ETHTOOL_GCHANNELS,
            max_rx: 0,
            max_tx: 0,
            max_other: 0,
            max_combined: 0,
            rx_count: 0,
            tx_count: 0,
            other_count: 0,
            combined_count: 0,
        };
        // SAFETY: GCHANNELS reads and writes `struct ethtool_channels`.
        unsafe { self.request(&mut channels)? };
        Ok(channels)
    }

    fn set_channels(&self, mut channels: EthtoolChannels) -> io::Result<()> {
        channels.cmd = ETHTOOL_SCHANNELS;
        // SAFETY: SCHANNELS reads `struct ethtool_channels`.
        unsafe { self.request(&mut channels) }
    }

    fn set_mtu(&self, mtu: u32) -> io::Result<()> {
        let mtu =
            libc::c_int::try_from(mtu).map_err(|_| io::Error::from_raw_os_error(libc::EINVAL))?;
        // SAFETY: an all-zero ifreq is valid: a name and a union of plain
        // data and a pointer; only the name and `ifru_mtu` are set.
        let mut ifreq: libc::ifreq = unsafe { std::mem::zeroed() };
        ifreq.ifr_name = self.name;
        ifreq.ifr_ifru.ifru_mtu = mtu;
        // SAFETY: SIOCSIFMTU reads the name and `ifru_mtu` of `ifreq`,
        // which stays live and exclusive for the call.
        let result =
            unsafe { libc::ioctl(self.socket.as_raw_fd(), libc::SIOCSIFMTU as _, &mut ifreq) };
        if result < 0 {
            Err(io::Error::last_os_error())
        } else {
            Ok(())
        }
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    /// A data ENA as Stage 6 provisions it, beside a management ENA.
    pub fn provisioned() -> Facts {
        Facts {
            name: "ens6".parse().unwrap(),
            ifindex: 3,
            mac: [0x0a, 0, 0, 0, 0, 2],
            up: true,
            mtu: 1500,
            rx_queues: 1,
            driver: Driver {
                name: "ena".into(),
                version: "6.12.0".into(),
                firmware: String::new(),
                bus: "0000:00:06.0".into(),
            },
            channels: Channels {
                combined: 1,
                max_combined: 2,
                rx: 0,
                tx: 0,
            },
            uppers: Vec::new(),
            addresses: vec![
                ("lo".into(), "127.0.0.1".parse().unwrap()),
                ("ens5".into(), "10.0.1.10".parse().unwrap()),
            ],
            routes: vec![route("ens5", "0.0.0.0", 0), route("ens5", "10.0.1.0", 24)],
            connections: vec![Connection {
                local: "10.0.1.10:22".parse().unwrap(),
                peer: "198.51.100.7:51234".parse().unwrap(),
            }],
        }
    }

    fn route(interface: &str, destination: &str, prefix: u8) -> Route {
        Route {
            interface: interface.into(),
            destination: destination.parse().unwrap(),
            prefix,
        }
    }

    #[test]
    fn interface_names_follow_the_kernel_rules() {
        for good in ["ens6", "eth0", "a", "fifteen-chars-x"] {
            assert!(good.parse::<InterfaceName>().is_ok(), "{good}");
        }
        for bad in [
            "",
            ".",
            "..",
            "has/slash",
            "has:colon",
            "has space",
            "sixteen-chars-xx",
        ] {
            assert!(bad.parse::<InterfaceName>().is_err(), "{bad}");
        }
    }

    #[test]
    fn a_provisioned_data_interface_passes() {
        let facts = provisioned();
        assert_eq!(management_refusals(&facts), []);
        assert_eq!(driver_refusal(&facts, &Requirements::ec2_ena()), None);
        assert_eq!(fit_refusals(&facts, &Requirements::ec2_ena()), []);
    }

    #[test]
    fn the_management_interface_is_refused() {
        let mut facts = provisioned();
        facts.name = "ens5".parse().unwrap();
        let refusals = management_refusals(&facts);
        assert!(refusals.contains(&Refusal::DefaultRoute(route("ens5", "0.0.0.0", 0))));
        assert!(refusals.contains(&Refusal::Route(route("ens5", "10.0.1.0", 24))));
        assert!(refusals.contains(&Refusal::Address("10.0.1.10".parse().unwrap())));
        assert!(refusals.contains(&Refusal::Connection(
            facts.connections[0],
            Path::LocalAddress
        )));
    }

    #[test]
    fn an_ssh_session_routed_over_the_interface_is_refused() {
        let mut facts = provisioned();
        // The session's local address is elsewhere, but its peer is reached
        // through ens6 by a more specific route.
        facts.routes.push(route("ens6", "198.51.100.0", 24));
        let refusals = management_refusals(&facts);
        assert!(refusals.contains(&Refusal::Connection(
            facts.connections[0],
            Path::Route(route("ens6", "198.51.100.0", 24))
        )));
        assert!(refusals.contains(&Refusal::Route(route("ens6", "198.51.100.0", 24))));
    }

    #[test]
    fn a_default_route_on_the_interface_is_refused() {
        let mut facts = provisioned();
        facts.routes.push(route("ens6", "::", 0));
        assert_eq!(
            management_refusals(&facts),
            [Refusal::DefaultRoute(route("ens6", "::", 0))]
        );
    }

    #[test]
    fn an_address_on_the_interface_is_refused() {
        let mut facts = provisioned();
        let link_local: IpAddr = "fe80::8ff:feff:fe00:2".parse().unwrap();
        facts.addresses.push(("ens6".into(), link_local));
        assert_eq!(management_refusals(&facts), [Refusal::Address(link_local)]);
    }

    #[test]
    fn a_down_link_is_refused() {
        let mut facts = provisioned();
        facts.up = false;
        assert_eq!(management_refusals(&facts), [Refusal::Down]);
    }

    #[test]
    fn a_bridge_or_bond_port_is_refused() {
        // A port has no address or route of its own: the bridge carries
        // them, the management path's included.
        let mut facts = provisioned();
        facts.uppers.push("br0".into());
        assert_eq!(management_refusals(&facts), [Refusal::Upper("br0".into())]);
    }

    #[test]
    fn the_driver_is_the_callers_requirement() {
        let mut facts = provisioned();
        facts.driver.name = "virtio_net".into();
        assert_eq!(
            driver_refusal(&facts, &Requirements::ec2_ena()),
            Some(Refusal::Driver {
                found: "virtio_net".into(),
                required: "ena".into(),
            })
        );
        let virtio = Requirements {
            driver: Some("virtio_net".into()),
            ..Requirements::ec2_ena()
        };
        assert_eq!(driver_refusal(&facts, &virtio), None);
        let any = Requirements {
            driver: None,
            ..Requirements::ec2_ena()
        };
        assert_eq!(driver_refusal(&facts, &any), None);
        assert_eq!(management_refusals(&facts), []);
    }

    #[test]
    fn jumbo_mtu_and_extra_queues_do_not_fit() {
        let mut facts = provisioned();
        facts.mtu = 9001;
        facts.rx_queues = 2;
        facts.channels.combined = 2;
        let ena = Requirements::ec2_ena();
        assert_eq!(
            fit_refusals(&facts, &ena),
            [
                Refusal::Mtu {
                    found: 9001,
                    required: 1500
                },
                Refusal::ReceiveQueues(2),
                Refusal::Channels {
                    channels: facts.channels,
                    limit: ChannelLimit::HalfOfMaximum
                }
            ]
        );
        let jumbo = Requirements { mtu: 9001, ..ena };
        assert!(
            !fit_refusals(&facts, &jumbo)
                .iter()
                .any(|refusal| matches!(refusal, Refusal::Mtu { .. }))
        );
    }

    #[test]
    fn the_channel_limit_is_the_callers_requirement() {
        let mut facts = provisioned();
        facts.channels.max_combined = 1;
        assert_eq!(
            fit_refusals(&facts, &Requirements::ec2_ena()),
            [Refusal::Channels {
                channels: facts.channels,
                limit: ChannelLimit::HalfOfMaximum
            }]
        );
        let whole = Requirements {
            channel_limit: ChannelLimit::Maximum,
            ..Requirements::ec2_ena()
        };
        assert_eq!(fit_refusals(&facts, &whole), []);
    }

    #[derive(Debug, PartialEq, Eq)]
    enum Setting {
        Mtu(u32),
        Channels(u32),
    }

    /// An interface in memory: settings change its facts, and each step
    /// can be made to fail.
    struct Fake {
        facts: std::cell::RefCell<Facts>,
        /// What the device reports for its receive queues once read back.
        rx_queues_after: u32,
        fail_read_after_changes: bool,
        refused_channels: Option<u32>,
        /// An MTU the device refuses to take.
        refused_mtu: Option<u32>,
        calls: std::cell::RefCell<Vec<Setting>>,
    }

    impl Fake {
        /// An interface as EC2 attaches it: jumbo MTU and two channels.
        fn fresh() -> Self {
            let mut facts = provisioned();
            facts.mtu = 9001;
            facts.channels.combined = 2;
            facts.channels.max_combined = 4;
            facts.rx_queues = 2;
            Self {
                facts: facts.into(),
                rx_queues_after: 1,
                fail_read_after_changes: false,
                refused_channels: None,
                refused_mtu: None,
                calls: Vec::new().into(),
            }
        }

        fn settings(&self) -> (u32, u32) {
            let facts = self.facts.borrow();
            (facts.mtu, facts.channels.combined)
        }
    }

    impl Settings for Fake {
        fn read(&self) -> io::Result<Facts> {
            if self.fail_read_after_changes && !self.calls.borrow().is_empty() {
                return Err(io::Error::from_raw_os_error(libc::EIO));
            }
            Ok(self.facts.borrow().clone())
        }

        fn set_mtu(&self, mtu: u32) -> io::Result<()> {
            self.calls.borrow_mut().push(Setting::Mtu(mtu));
            if self.refused_mtu == Some(mtu) {
                return Err(io::Error::from_raw_os_error(libc::EPERM));
            }
            self.facts.borrow_mut().mtu = mtu;
            Ok(())
        }

        fn set_combined_channels(&self, combined: u32) -> io::Result<()> {
            self.calls.borrow_mut().push(Setting::Channels(combined));
            if self.refused_channels == Some(combined) {
                return Err(io::Error::from_raw_os_error(libc::EOPNOTSUPP));
            }
            let mut facts = self.facts.borrow_mut();
            facts.channels.combined = combined;
            facts.rx_queues = if combined == 1 {
                self.rx_queues_after
            } else {
                combined
            };
            Ok(())
        }
    }

    #[test]
    fn taking_over_sets_the_mtu_and_one_channel() {
        let fake = Fake::fresh();
        let taken = take_over(&fake, &Requirements::ec2_ena(), |facts| Ok(facts.mtu));
        assert_eq!(taken.unwrap(), 1500);
        assert_eq!(fake.settings(), (1500, 1));
    }

    #[test]
    fn a_refusal_before_any_change_changes_nothing() {
        let fake = Fake::fresh();
        fake.facts.borrow_mut().driver.name = "virtio_net".into();
        let taken = take_over(&fake, &Requirements::ec2_ena(), |_| Ok(()));
        assert!(matches!(taken, Err(OpenError::Refused(_))));
        assert!(fake.calls.borrow().is_empty());
    }

    #[test]
    fn a_refusal_after_the_changes_puts_them_back() {
        let mut fake = Fake::fresh();
        // One channel still leaves two receive queues.
        fake.rx_queues_after = 2;
        let taken = take_over(&fake, &Requirements::ec2_ena(), |_| Ok(()));
        let Err(OpenError::Refused(refusals)) = taken else {
            panic!("expected a refusal");
        };
        assert_eq!(refusals, [Refusal::ReceiveQueues(2)]);
        assert_eq!(fake.settings(), (9001, 2));
    }

    #[test]
    fn a_failed_attach_puts_the_settings_back() {
        for (mtu, channels, calls) in [
            (
                9001,
                2,
                vec![
                    Setting::Mtu(1500),
                    Setting::Channels(1),
                    Setting::Channels(2),
                    Setting::Mtu(9001),
                ],
            ),
            (1500, 2, vec![Setting::Channels(1), Setting::Channels(2)]),
            (9001, 1, vec![Setting::Mtu(1500), Setting::Mtu(9001)]),
            (1500, 1, vec![]),
        ] {
            let fake = Fake::fresh();
            {
                let mut facts = fake.facts.borrow_mut();
                facts.mtu = mtu;
                facts.channels.combined = channels;
                facts.rx_queues = channels;
            }
            let taken: Result<(), _> = take_over(&fake, &Requirements::ec2_ena(), |_| {
                Err(OpenError::Occupied)
            });
            assert!(matches!(taken, Err(OpenError::Occupied)));
            assert_eq!(fake.settings(), (mtu, channels));
            assert_eq!(*fake.calls.borrow(), calls);
        }
    }

    #[test]
    fn a_failed_read_after_the_changes_puts_them_back() {
        let mut fake = Fake::fresh();
        fake.fail_read_after_changes = true;
        let taken: Result<(), _> = take_over(&fake, &Requirements::ec2_ena(), |_| {
            panic!("attach must not follow a failed read")
        });
        let Err(OpenError::Io { stage, source }) = taken else {
            panic!("expected the read failure");
        };
        assert_eq!(stage, Stage::ReadInterface);
        assert_eq!(source.raw_os_error(), Some(libc::EIO));
        assert_eq!(fake.settings(), (9001, 2));
        assert_eq!(
            *fake.calls.borrow(),
            [
                Setting::Mtu(1500),
                Setting::Channels(1),
                Setting::Channels(2),
                Setting::Mtu(9001)
            ]
        );
    }

    #[test]
    fn a_failed_change_puts_back_the_changes_before_it() {
        let mut fake = Fake::fresh();
        fake.refused_channels = Some(1);
        let taken = take_over(&fake, &Requirements::ec2_ena(), |_| Ok(()));
        assert!(matches!(
            taken,
            Err(OpenError::Io {
                stage: Stage::SetChannels,
                ..
            })
        ));
        assert_eq!(fake.settings(), (9001, 2));
    }

    #[test]
    fn a_failed_restore_is_reported_with_the_failure() {
        for (mtu, channels, errno, remaining) in [
            (Some(9001), None, libc::EPERM, (1500, 2)),
            (None, Some(2), libc::EOPNOTSUPP, (9001, 1)),
            (Some(9001), Some(2), libc::EOPNOTSUPP, (1500, 1)),
        ] {
            let mut fake = Fake::fresh();
            fake.refused_mtu = mtu;
            fake.refused_channels = channels;
            let taken: Result<(), _> = take_over(&fake, &Requirements::ec2_ena(), |_| {
                Err(OpenError::Occupied)
            });
            let Err(OpenError::Unrestored { error, restore }) = taken else {
                panic!("expected the restore failure");
            };
            assert!(matches!(*error, OpenError::Occupied));
            assert_eq!(restore.raw_os_error(), Some(errno));
            assert_eq!(fake.settings(), remaining);
            assert_eq!(
                *fake.calls.borrow(),
                [
                    Setting::Mtu(1500),
                    Setting::Channels(1),
                    Setting::Channels(2),
                    Setting::Mtu(9001)
                ]
            );
        }
    }

    #[test]
    fn ipv4_routes_parse_from_host_order_hex() {
        let text = "Iface\tDestination\tGateway \tFlags\tRefCnt\tUse\tMetric\tMask\t\tMTU\tWindow\tIRTT\n\
                    ens5\t00000000\t01010A0A\t0003\t0\t0\t512\t00000000\t0\t0\t0\n\
                    ens5\t00010A0A\t00000000\t0001\t0\t0\t512\t00FFFFFF\t0\t0\t0\n\
                    ens6\t00020A0A\t00000000\t0000\t0\t0\t0\t00FFFFFF\t0\t0\t0\n";
        assert_eq!(
            parse_ipv4_routes(text).unwrap(),
            [route("ens5", "0.0.0.0", 0), route("ens5", "10.10.1.0", 24)]
        );
    }

    #[test]
    fn ipv6_routes_parse_with_the_device_last() {
        let text = "fe800000000000000000000000000000 40 00000000000000000000000000000000 00 00000000000000000000000000000000 00000100 00000001 00000000 00000001     ens5\n\
                    00000000000000000000000000000000 00 00000000000000000000000000000000 00 00000000000000000000000000000000 ffffffff 00000001 00000000 00200200       lo\n";
        assert_eq!(
            parse_ipv6_routes(text).unwrap(),
            [route("ens5", "fe80::", 64)]
        );
    }

    #[test]
    fn tcp_tables_yield_established_connections() {
        let v4 = "  sl  local_address rem_address   st tx_queue rx_queue tr tm->when retrnsmt   uid  timeout inode\n\
                  0: 0A01000A:0016 07643364:C842 01 00000000:00000000 02:000A3D1E 00000000     0        0 1 1\n\
                  1: 00000000:0016 00000000:0000 0A 00000000:00000000 00:00000000 00000000     0        0 2 1\n";
        assert_eq!(
            parse_tcp(v4).unwrap(),
            [Connection {
                local: "10.0.1.10:22".parse().unwrap(),
                peer: "100.51.100.7:51266".parse().unwrap(),
            }]
        );
        let v6 = "  sl  local_address                         remote_address                        st\n\
                  0: 0000000000000000FFFF00000A01000A:0016 0000000000000000FFFF000007643364:C842 01 0\n";
        assert_eq!(
            parse_tcp(v6).unwrap(),
            [Connection {
                local: "10.0.1.10:22".parse().unwrap(),
                peer: "100.51.100.7:51266".parse().unwrap(),
            }]
        );
    }

    #[test]
    fn ethtool_structs_match_the_uapi_layout() {
        assert_eq!(size_of::<EthtoolChannels>(), 36);
        assert_eq!(size_of::<EthtoolDrvinfo>(), 196);
    }
}

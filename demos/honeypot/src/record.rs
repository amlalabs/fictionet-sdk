//! The typed records the honeypot emits.
//!
//! The world hands each [`Record`] to an [`EventSink`](crate::evidence::EventSink)
//! as an owned value. Admission counts serialized bytes without retaining
//! a JSON copy. The evidence writer writes it into the event log and passes
//! the same value to its [`RecordConsumer`](crate::evidence::RecordConsumer)s. Every
//! record serializes to one JSON object with an `event` field, and reads
//! back from it, so a stored log reads back as the same values.
//!
//! Captured IP packets are not records. They go to the IP pcapng file as
//! [`Packet`]s, and a record names one by its ordinal.

use std::fmt;
use std::net::{Ipv4Addr, Ipv6Addr};
use std::path::PathBuf;

use fictionet::Seed;
use fictionet::stdlib::network::ethernet::frame::Mac;
use fictionet::stdlib::network::ethernet::host::Ipv6Gateway;
use fictionet::stdlib::network::route::Prefix;
use fictionet::stdlib::protocols::dns::rr::Name;
use fictionet_host::xdp::{DriverName, InterfaceName};
use serde::{Deserialize, Serialize};

use crate::config::{Config, HttpProfile, Service};
use crate::evidence::MetricsSnapshot;
use crate::inference::{Inference, VisitorId};
use crate::observe::{Direction, Observation};

/// One record of the event log.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(untagged)]
#[allow(clippy::large_enum_variant)] // boxing would allocate for every observation
pub enum Record {
    /// Something the world observed.
    Observation(Observed),
    /// An Ethernet frame that crossed the card.
    Frame(Frame),
    /// The executable starting, attaching and stopping.
    Lifecycle(Lifecycle),
    /// Live attribution's verdicts, written back into the log by the
    /// [`attribution`](crate::attribution) consumer.
    Attribution(Attribution),
}

/// What live attribution concluded about a visitor.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(tag = "event", rename_all = "snake_case")]
pub enum Attribution {
    /// A trap or SSH record, or the end of a connection the visitor used,
    /// changed the visitor's verdict.
    Verdict {
        visitor: VisitorId,
        inference: Box<Inference>,
    },
    /// The visitor is closed: a later trap or SSH record from its address
    /// starts a new visitor.
    VisitorClosed { visitor: VisitorId, reason: Closed },
}

/// Why a visitor closed.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Closed {
    /// Thirty minutes without a trap or SSH record.
    Idle,
    /// Its state was evicted to make room: more visitors were open at once
    /// than live attribution keeps.
    Evicted,
}

impl Record {
    /// The ordinal of the captured IP packet this record describes, if any.
    pub fn capture_packet(&self) -> Option<u64> {
        match self {
            Record::Observation(Observed {
                observation: Observation::PortZero { capture_packet, .. },
                ..
            }) => Some(*capture_packet),
            Record::Observation(Observed {
                packet: Some(source),
                ..
            }) => source.capture_packet,
            Record::Observation(_)
            | Record::Frame(_)
            | Record::Lifecycle(_)
            | Record::Attribution(_) => None,
        }
    }
}

/// An observation, with the packet it was made from when it came from one.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Observed {
    /// What was observed.
    #[serde(flatten)]
    pub observation: Observation,
    /// The whole packet it was read from.
    #[serde(flatten)]
    pub packet: Option<PacketSource>,
}

/// The whole IP packet an observation was read from.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PacketSource {
    /// The packet's ordinal in the IP capture. None for a packet put
    /// together from fragments, which were captured one by one.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub capture_packet: Option<u64>,
    /// How the packet reached the observer.
    pub packet_provenance: Provenance,
}

/// How a whole IP packet reached the observer.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Provenance {
    /// As it crossed the attachment.
    AttachmentIp,
    /// Put together from fragments that crossed the attachment.
    ReassembledIp,
}

/// An IP packet as it crossed an attachment, as one pcapng Enhanced Packet
/// Block. Records name it by `ordinal`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Packet {
    /// The packet's number in this run, from 1.
    pub ordinal: u64,
    /// Which way it crossed.
    pub direction: Direction,
    /// The pcapng block.
    pub block: Vec<u8>,
}

/// An Ethernet frame that crossed the card, both ways, before any parsing:
/// malformed headers, VLAN tags, unknown EtherTypes and padding included.
/// The frame goes to the Ethernet pcapng file. The log keeps its length.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "event", rename = "ethernet_capture")]
pub struct Frame {
    /// World processing time.
    pub at_us: u64,
    /// When the host received it, by the host system clock, if known.
    pub received_at_us: Option<u64>,
    /// Which clock `received_at_us` or, without it, `at_us` is from.
    pub timestamp_source: TimestampSource,
    /// Which way it crossed.
    pub direction: Direction,
    /// Frame records the queue refused since the last one it took.
    pub lost: u64,
    /// Frames the full receive queue discarded since the last record taken.
    pub rx_queue_dropped: u64,
    /// Frames the full transmit queue discarded since the last record taken.
    pub tx_queue_dropped: u64,
    /// Received frames the driver's path lost before the receive queue,
    /// since the last record taken: for AF_XDP, the socket's `rx_dropped`
    /// and `rx_ring_full`, read once a second, plus frames whose length the
    /// attachment does not carry. `None` when the attachment has no device
    /// counters, as an in-memory one has none: unknown, not zero.
    pub nic_rx_dropped: Option<u64>,
    /// The frame's length.
    pub length: usize,
    /// The frame. It goes to the Ethernet capture, not the log.
    #[serde(skip)]
    pub bytes: Vec<u8>,
}

/// Which clock a frame's time is from. Neither is a hardware timestamp.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum TimestampSource {
    /// The host system clock, read when the backend received the frame.
    HostSystemTime,
    /// The world's clock, when the world sent the frame.
    WorldClock,
}

/// An opaque run identity shared by records, captures and attribution.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(transparent)]
pub struct RunId(String);

impl RunId {
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl From<String> for RunId {
    fn from(value: String) -> Self {
        Self(value)
    }
}

impl From<&str> for RunId {
    fn from(value: &str) -> Self {
        Self(value.into())
    }
}

impl fmt::Display for RunId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// The executable's lifecycle.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "event", rename_all = "snake_case")]
pub enum Lifecycle {
    /// The configuration of this run.
    Configuration(Box<Configuration>),
    /// The packet backend is attached.
    BackendAttached {
        /// The backend and its facts.
        backend: Backend,
    },
    /// The world is serving. Whether the internet reaches it is never
    /// tested from inside.
    LocalReady {
        /// The writer's run identity.
        run_id: RunId,
    },
    /// The sensor's health, every few seconds while it runs.
    Health {
        /// The writer's counters.
        writer: MetricsSnapshot,
        /// The backend's loss counters, if read yet.
        backend_statistics: Option<BackendStatistics>,
    },
    /// The world stopped.
    Shutdown {
        /// Whether it stopped cleanly.
        status: Stopped,
        /// Why it failed.
        error: Option<ShutdownError>,
        /// The backend's loss counters as last read, if it has them and
        /// they were read.
        backend_statistics: Option<BackendStatistics>,
    },
}

/// The evidence writer's result after the service has drained its queues.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "event", rename = "evidence_shutdown")]
pub struct Drain {
    pub run_id: RunId,
    pub metrics: MetricsSnapshot,
    pub error: Option<ShutdownError>,
}

/// The packet backend the world runs behind, with that backend's facts.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Backend {
    /// An interface taken over through native XDP and an AF_XDP socket in
    /// copy mode. There is no fallback to generic XDP or to zero-copy.
    AfXdp(AfXdp),
}

impl Backend {
    /// Which backend it is.
    pub fn kind(&self) -> BackendKind {
        match self {
            Backend::AfXdp(_) => BackendKind::AfXdp,
        }
    }
}

/// Which packet backend a run used, as every line of the log names it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum BackendKind {
    /// [`Backend::AfXdp`].
    AfXdp,
    /// An in-memory wire a program drives, with no device.
    InMemory,
}

/// A backend's loss counters, one variant per backend that has them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum BackendStatistics {
    /// The AF_XDP socket's counters.
    AfXdp {
        /// From `XDP_STATISTICS`, since the socket was bound.
        xsk_statistics: XskCounters,
    },
}

/// The data interface the AF_XDP backend took over.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct AfXdp {
    /// The interface's name.
    #[serde(with = "text")]
    pub interface: InterfaceName,
    /// The interface's index.
    pub ifindex: u32,
    /// The interface's MAC address, colon-separated hex.
    #[serde(with = "mac")]
    pub mac: Mac,
    /// The driver, from ethtool.
    pub driver: DriverName,
    /// The driver's version.
    pub driver_version: String,
    /// The device firmware's version.
    pub firmware_version: String,
    /// The device's bus address or the driver's description of it.
    pub bus: String,
    /// The MTU, read back after setting it.
    pub mtu: u32,
    /// The receive queue the socket is bound to.
    pub queue: u32,
    /// Combined channels, read back after setting them.
    pub combined_channels: u32,
    /// The device's maximum combined channels.
    pub max_combined_channels: u32,
}

/// A shutdown failure, with its machine-readable cause and full context.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ShutdownError {
    pub kind: ErrorKind,
    pub message: String,
}

/// The failure's recognized cause, found through its error sources.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ErrorKind {
    Io,
    Cancelled,
    Other,
}

impl From<&fictionet::Error> for ShutdownError {
    fn from(error: &fictionet::Error) -> Self {
        let cause: &(dyn std::error::Error + 'static) = error.as_ref();
        let kind = std::iter::successors(Some(cause), |error| error.source())
            .find_map(|error| {
                if error.is::<std::io::Error>() {
                    Some(ErrorKind::Io)
                } else if error.is::<fictionet::Cancelled>() {
                    Some(ErrorKind::Cancelled)
                } else {
                    None
                }
            })
            .unwrap_or(ErrorKind::Other);
        Self {
            kind,
            message: fictionet::ErrorChain(error.as_ref()).to_string(),
        }
    }
}

/// The AF_XDP socket's loss counters, from `XDP_STATISTICS`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct XskCounters {
    /// Received frames dropped other than for a full RX ring.
    pub rx_dropped: u64,
    /// Received frames dropped because the RX ring was full.
    pub rx_ring_full: u64,
    /// Times the kernel found the fill ring empty.
    pub rx_fill_ring_empty: u64,
    /// Invalid RX descriptors.
    pub rx_invalid: u64,
    /// Invalid TX descriptors.
    pub tx_invalid: u64,
    /// Times a transmit wake found no descriptor to send.
    pub tx_ring_empty: u64,
}

/// The system the world presents to the internet.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Persona {
    /// The operating system its SSH server, pages and TCP behavior name.
    pub os: Os,
    /// The HTTP server.
    pub http: HttpProfile,
}

impl Persona {
    /// The persona a configuration presents.
    pub fn of(config: &Config) -> Persona {
        Persona {
            os: Os::Ubuntu2404,
            http: config.http_profile,
        }
    }
}

/// An operating system the world presents.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Os {
    /// Ubuntu 24.04 LTS on Linux 6.8.
    #[serde(rename = "ubuntu_24.04")]
    Ubuntu2404,
}

/// Where the log's packets are captured: whole Ethernet frames as they
/// crossed the attachment, and the IP packets read from them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CaptureBoundary {
    /// The Ethernet capture, and the IP capture derived from it.
    EthernetAndDerivedIp,
}

/// A kind of observation the log holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ObservationKind {
    /// MPTCP options on SYNs and segments.
    Mptcp,
    /// IPv4 options and their retransmissions.
    Ipv4Options,
    /// SSH sessions.
    Ssh,
    /// Literal TCP and UDP port zero.
    PortZero,
    /// The trap services' events.
    Trap,
    /// Every valid TCP segment, as the wire carried it.
    TcpWire,
    /// Decoded DNS questions.
    DnsWire,
    /// Exact TLS ClientHello bytes.
    TlsClientHello,
}

impl ObservationKind {
    /// Every kind, which every run collects.
    pub const ALL: [ObservationKind; 8] = [
        ObservationKind::Mptcp,
        ObservationKind::Ipv4Options,
        ObservationKind::Ssh,
        ObservationKind::PortZero,
        ObservationKind::Trap,
        ObservationKind::TcpWire,
        ObservationKind::DnsWire,
        ObservationKind::TlsClientHello,
    ];
}

/// How the world stopped.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Stopped {
    /// On a signal.
    Stopped,
    /// On an error.
    Failed,
}

/// The configuration of one run, without the SSH password.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Configuration {
    /// The executable's version.
    pub build: String,
    /// The commit the executable was built from, when the build named it.
    /// Logs written before it was recorded read back as `None`.
    pub build_commit: Option<BuildCommit>,
    /// The seed the world's random choices come from: run the same build
    /// with it over the same frames and the world chooses alike. Logs
    /// written before it was recorded read back as `None`.
    #[serde(default, with = "world_seed")]
    pub world_seed: Option<Seed>,
    /// The data interface the honeypot takes over.
    #[serde(with = "text")]
    pub interface: InterfaceName,
    /// The public address mapped to `address`. Recorded only: the world
    /// uses `address`, which NAT puts in inbound packets.
    pub public_address: Option<Ipv4Addr>,
    /// The server's IPv4 address.
    pub address: Ipv4Addr,
    /// The server's IPv6 address.
    pub address_v6: Option<Ipv6Addr>,
    /// The system the server presents.
    pub persona: Persona,
    /// The open ports.
    pub listeners: Vec<Listener>,
    /// The company's application hosts.
    pub company_hosts: Vec<CompanyHost>,
    /// The SSH authentication policy.
    pub ssh_auth: SshAuthPolicy,
    /// The IPv4 prefix the internet comes from.
    #[serde(with = "text")]
    pub internet_ipv4: Prefix,
    /// The IPv6 prefix the internet comes from.
    #[serde(with = "text")]
    pub internet_ipv6: Prefix,
    /// How close together SYNs of a burst are.
    pub burst_window_ms: u64,
    /// How many SYNs make a burst.
    pub burst_syns: usize,
    /// The IPv4 gateway.
    pub gateway: Ipv4Addr,
    /// Where the IPv6 gateway comes from.
    pub gateway_v6: GatewayV6,
    /// The kinds of observation the log holds.
    pub observations: Vec<ObservationKind>,
    /// The state directory.
    pub state_dir: PathBuf,
    /// Whether exact application bytes are kept.
    pub restricted_evidence: bool,
    /// The evidence queue's byte limit.
    pub queue_bytes: usize,
    /// The largest record the log takes.
    pub max_record_bytes: usize,
    /// The size at which files rotate.
    pub rotate_bytes: u64,
    /// Files kept per stream.
    pub retain_files_per_stream: usize,
    /// Entries kept in each of the observer's maps.
    pub observation_state_limit_per_map: usize,
    /// Connections open at once.
    pub connection_limit: usize,
}

/// The commit an executable was built from.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BuildCommit {
    /// The commit's object name.
    #[serde(with = "text")]
    pub commit: CommitId,
    /// Whether tracked files in the working tree differed from the commit.
    pub modified: bool,
}

impl BuildCommit {
    /// The commit this executable was built from, as `HONEYPOT_COMMIT`
    /// names it when it is compiled: the commit's 40 hex digits, followed
    /// by `-dirty` when tracked files had changes. `cargo xtask-host
    /// honeypot-aws deploy` sets it. `None` for a build made without it;
    /// a malformed value fails the build.
    pub const THIS_BUILD: Option<BuildCommit> = match option_env!("HONEYPOT_COMMIT") {
        Some(text) => match BuildCommit::parse(text.as_bytes()) {
            Some(commit) => Some(commit),
            None => panic!("HONEYPOT_COMMIT is not 40 hex digits, optionally followed by -dirty"),
        },
        None => None,
    };

    const fn parse(text: &[u8]) -> Option<BuildCommit> {
        const DIRTY: &[u8] = b"-dirty";
        let modified = match text.len() {
            40 => false,
            46 => {
                let mut at = 0;
                while at < DIRTY.len() {
                    if text[40 + at] != DIRTY[at] {
                        return None;
                    }
                    at += 1;
                }
                true
            }
            _ => return None,
        };
        match CommitId::decode(text) {
            Some(commit) => Some(BuildCommit { commit, modified }),
            None => None,
        }
    }
}

/// A git commit's object name, 20 bytes, written as 40 lowercase hex digits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CommitId(pub [u8; 20]);

impl CommitId {
    /// The object name in the first 40 bytes of `text`, which must all be
    /// hex digits.
    const fn decode(text: &[u8]) -> Option<CommitId> {
        const fn digit(byte: u8) -> Option<u8> {
            match byte {
                b'0'..=b'9' => Some(byte - b'0'),
                b'a'..=b'f' => Some(byte - b'a' + 10),
                b'A'..=b'F' => Some(byte - b'A' + 10),
                _ => None,
            }
        }
        if text.len() < 40 {
            return None;
        }
        let mut bytes = [0; 20];
        let mut at = 0;
        while at < 20 {
            let (Some(high), Some(low)) = (digit(text[2 * at]), digit(text[2 * at + 1])) else {
                return None;
            };
            bytes[at] = high << 4 | low;
            at += 1;
        }
        Some(CommitId(bytes))
    }
}

impl fmt::Display for CommitId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.iter().try_for_each(|byte| write!(f, "{byte:02x}"))
    }
}

impl std::str::FromStr for CommitId {
    type Err = &'static str;
    fn from_str(text: &str) -> Result<CommitId, Self::Err> {
        match text.len() {
            40 => CommitId::decode(text.as_bytes()).ok_or("a commit name is hex digits"),
            _ => Err("a commit name is 40 hex digits"),
        }
    }
}

/// One open port.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Listener {
    /// The TCP port.
    pub port: u16,
    /// What it serves.
    pub service: Service,
}

/// A company application host.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CompanyHost {
    /// Its DNS name.
    #[serde(with = "text")]
    pub name: Name,
    /// Its private address.
    pub address: Ipv4Addr,
    /// Its HTTP port.
    pub http: u16,
    /// Its HTTPS port.
    pub https: u16,
}

/// The SSH authentication policy, without the password.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SshAuthPolicy {
    /// Every attempt refused.
    Reject,
    /// Any password or signed public key.
    Accept,
    /// The configured password, or any signed public key.
    ConfiguredPasswordOrSignedPublicKey,
}

/// Where the IPv6 gateway comes from.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum GatewayV6 {
    /// This address.
    Configured(Ipv6Addr),
    /// The first router that advertises itself as a default router.
    FromRouterAdvertisements,
}

impl From<Ipv6Gateway> for GatewayV6 {
    fn from(gateway: Ipv6Gateway) -> GatewayV6 {
        match gateway {
            Ipv6Gateway::Configured(address) => GatewayV6::Configured(address),
            Ipv6Gateway::FromRouterAdvertisements => GatewayV6::FromRouterAdvertisements,
        }
    }
}

/// MAC addresses remain colon-separated hexadecimal in the log.
mod mac {
    use super::{Mac, fmt};
    use serde::{Deserialize, Deserializer, Serializer, de::Error};

    struct Text<'a>(&'a Mac);

    impl fmt::Display for Text<'_> {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            let [a, b, c, d, e, g] = self.0;
            write!(f, "{a:02x}:{b:02x}:{c:02x}:{d:02x}:{e:02x}:{g:02x}")
        }
    }

    pub fn serialize<S: Serializer>(value: &Mac, s: S) -> Result<S::Ok, S::Error> {
        s.collect_str(&Text(value))
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Mac, D::Error> {
        let text = String::deserialize(d)?;
        let mut parts = text.split(':');
        let mut mac = [0; 6];
        for byte in &mut mac {
            let part = parts
                .next()
                .ok_or_else(|| D::Error::custom("short MAC address"))?;
            if part.len() != 2 || !part.bytes().all(|byte| byte.is_ascii_hexdigit()) {
                return Err(D::Error::custom("invalid MAC octet"));
            }
            *byte = u8::from_str_radix(part, 16).map_err(D::Error::custom)?;
        }
        if parts.next().is_some() {
            return Err(D::Error::custom("long MAC address"));
        }
        Ok(mac)
    }
}

/// A value written as its text form, such as a prefix as `10.0.0.0/8`.
/// A world seed as its 64 hex digits, or null.
mod world_seed {
    use fictionet::Seed;
    use serde::{Deserialize, Deserializer, Serializer, de::Error};

    pub fn serialize<S: Serializer>(value: &Option<Seed>, s: S) -> Result<S::Ok, S::Error> {
        match value {
            Some(seed) => s.collect_str(seed),
            None => s.serialize_none(),
        }
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Option<Seed>, D::Error> {
        let Some(text) = Option::<String>::deserialize(d)? else {
            return Ok(None);
        };
        if text.len() != 64 || !text.bytes().all(|byte| byte.is_ascii_hexdigit()) {
            return Err(D::Error::custom("a world seed is 64 hex digits"));
        }
        let mut seed = [0; 32];
        for (at, byte) in seed.iter_mut().enumerate() {
            *byte = u8::from_str_radix(&text[2 * at..2 * at + 2], 16).map_err(D::Error::custom)?;
        }
        Ok(Some(Seed(seed)))
    }
}

mod text {
    use std::fmt::Display;
    use std::str::FromStr;

    use serde::{Deserialize, Deserializer, Serializer, de::Error};

    pub fn serialize<T: Display, S: Serializer>(value: &T, s: S) -> Result<S::Ok, S::Error> {
        s.collect_str(value)
    }

    pub fn deserialize<'de, T, D>(d: D) -> Result<T, D::Error>
    where
        T: FromStr<Err: Display>,
        D: Deserializer<'de>,
    {
        String::deserialize(d)?.parse().map_err(D::Error::custom)
    }
}

#[cfg(test)]
mod tests {
    use std::net::SocketAddr;
    use std::sync::Arc;

    use fictionet::stdlib::network::ConnInfo;
    use fictionet::stdlib::services::ssh::{Context, Event};
    use fictionet::time::Instant;
    use fictionet_extras::ssh::honeypot::Record as SshRecord;

    use super::*;
    use crate::network_observe::{Fact, Incomplete};
    use crate::observe::{
        BurstKind, Collection, DssMapping, Flags, Hex, Ipv4Opt, Key, Mptcp, MptcpFault, Opt,
        OptionsFault, Payload, ProbeEnd, RequestPhase, Seq, Timestamp, Token,
    };
    use crate::traps::{ProbeEnd as TrapProbeEnd, ProbeKind, TrapEvent};

    fn round_trip(record: Record) {
        let value = serde_json::to_value(&record).unwrap();
        assert!(value["event"].is_string(), "{value}");
        assert_eq!(
            serde_json::from_value::<Record>(value.clone()).unwrap(),
            record,
            "{value}"
        );
    }

    /// A wire reading with every kind of reading in it.
    fn wire_reading() -> crate::wire::WireReading {
        use crate::inference::{Agreement, LineRef};
        use crate::wire::{
            Cadence, Holder, KeepaliveReading, Link, Network, Os, RawShape, Said, ScanReading,
            Stack, StackReading,
        };
        let line = |sequence| LineRef {
            run_id: "run".into(),
            sequence,
        };
        crate::wire::WireReading {
            stacks: vec![StackReading {
                stack: Stack::Linux,
                link: Some(Link {
                    mtu: 9001,
                    network: Some(Network::Ec2),
                }),
                mss: Some(1460),
                window: Some(62727),
                initial_ttl: Some(64),
                ttl: Some(Agreement::Agrees),
                said: Said::UserAgent("Mozilla/5.0 (Windows NT 10.0)".into()),
                os: Some(Os::Windows),
                agreement: Some(Agreement::Contradicts),
                connections: 2,
                lines: vec![line(1), line(2), line(3)],
            }],
            keepalive: vec![KeepaliveReading {
                cadence: Cadence::Probed {
                    idle_ms: 60_001,
                    probes: 2,
                    quiet_ms: 30_000,
                },
                holders: [Holder::Curl, Holder::NodeFetch].into(),
                claimed: Some(Holder::PythonUrllib),
                agreement: Some(Agreement::Contradicts),
                connections: 1,
                lines: vec![line(4)],
            }],
            scan: Some(ScanReading {
                raw_syns: 3,
                shapes: [RawShape::NoOptions].into(),
                windows: [1024].into(),
                ports: [22, 80].into(),
                refused: 1,
                refused_ports: [23].into(),
                lead_ms: Some(5_000),
                lines: vec![line(5)],
            }),
        }
    }

    fn observed(observation: Observation) -> Record {
        Record::Observation(Observed {
            observation,
            packet: Some(PacketSource {
                capture_packet: Some(9),
                packet_provenance: Provenance::AttachmentIp,
            }),
        })
    }

    fn alone(observation: Observation) -> Record {
        Record::Observation(Observed {
            observation,
            packet: None,
        })
    }

    fn attached() -> serde_json::Value {
        serde_json::json!({
            "interface": "ens6", "ifindex": 3,
            "mac": "0a:00:00:00:00:02", "driver": "ena",
            "driver_version": "6.12.0", "firmware_version": "",
            "bus": "0000:00:06.0", "mtu": 1500, "queue": 0,
            "combined_channels": 1, "max_combined_channels": 2
        })
    }

    #[test]
    fn attached_interface_names_are_validated_when_reading_evidence() {
        assert!(serde_json::from_value::<AfXdp>(attached()).is_ok());
        for name in ["", "..", "../ens6", "an interface", "abcdefghijklmnop"] {
            let mut value = attached();
            value["interface"] = name.into();
            assert!(serde_json::from_value::<AfXdp>(value).is_err());
        }
    }

    #[test]
    fn attached_mac_addresses_are_validated_when_reading_evidence() {
        for address in ["", "not a mac", "00:01:02:03:04", "00:01:02:03:04:ff:06"] {
            let mut value = attached();
            value["mac"] = address.into();
            assert!(serde_json::from_value::<AfXdp>(value).is_err());
        }
    }

    #[test]
    fn driver_bus_descriptions_round_trip_as_text() {
        for bus in ["", "platform device", "usb-0000:00:14.0-1", "0000:00:06.0"] {
            let mut value = attached();
            value["bus"] = bus.into();
            let record: AfXdp = serde_json::from_value(value).unwrap();
            let written = serde_json::to_value(&record).unwrap();
            assert_eq!(serde_json::from_value::<AfXdp>(written).unwrap(), record);
        }
    }

    #[test]
    fn driver_names_round_trip_without_validation() {
        for name in ["", "ena\0other"] {
            let mut value = attached();
            value["driver"] = name.into();
            let record: AfXdp = serde_json::from_value(value).unwrap();
            let written = serde_json::to_value(&record).unwrap();
            assert_eq!(serde_json::from_value::<AfXdp>(written).unwrap(), record);
        }
    }

    #[test]
    fn company_host_names_are_validated_when_reading_evidence() {
        let value = serde_json::json!({
            "name": "a".repeat(64), "address": "10.44.0.11", "http": 80, "https": 443
        });
        assert!(serde_json::from_value::<CompanyHost>(value).is_err());
    }

    #[test]
    fn shutdown_errors_classify_their_source_chain() {
        let errors: [(fictionet::Error, ErrorKind); 5] = [
            (
                std::io::Error::from_raw_os_error(libc::EIO).into(),
                ErrorKind::Io,
            ),
            (
                fictionet::JoinError::Failed(std::io::Error::from_raw_os_error(libc::EIO).into())
                    .into(),
                ErrorKind::Io,
            ),
            (fictionet::Cancelled.into(), ErrorKind::Cancelled),
            (fictionet::JoinError::Cancelled.into(), ErrorKind::Cancelled),
            (fictionet::Error::msg("the world failed"), ErrorKind::Other),
        ];
        for (error, kind) in errors {
            let recorded = ShutdownError::from(&error);
            assert_eq!(recorded.kind, kind);
            assert!(!recorded.message.is_empty());
            round_trip(Record::Lifecycle(Lifecycle::Shutdown {
                status: Stopped::Failed,
                error: Some(recorded),
                backend_statistics: None,
            }));
        }
    }

    #[test]
    fn every_record_kind_round_trips_through_json() {
        let attachment: Arc<str> = Arc::from("internet");
        let src: SocketAddr = "192.0.2.1:40000".parse().unwrap();
        let dst: SocketAddr = "203.0.113.10:80".parse().unwrap();
        let mptcp = vec![
            Mptcp::MpCapable {
                version: 1,
                checksum_required: false,
                extensibility: false,
                no_new_subflows: false,
                algorithms: 1,
                sender_key: Some(Key(7)),
                receiver_key: None,
                data_level_length: None,
                checksum: None,
            },
            Mptcp::MpJoinSyn {
                backup: false,
                address_id: 1,
                token: Token(0xdead_beef),
                token_known: false,
                random: 5,
            },
            Mptcp::Dss {
                data_ack: Some(Seq::Long(1 << 40)),
                mapping: Some(DssMapping {
                    data_sequence_number: Seq::Short(3),
                    subflow_sequence_number: 1,
                    data_level_length: 10,
                    checksum: None,
                }),
                data_fin: false,
            },
            Mptcp::AddAddr {
                address_id: 2,
                address: "198.51.100.1".parse().unwrap(),
                port: Some(443),
                hmac: Some(Hex(vec![1; 8])),
            },
            Mptcp::Malformed {
                fault: MptcpFault::Length {
                    subtype: 0,
                    length: 3,
                },
                data: Hex(vec![0]),
            },
        ];
        let options = vec![
            Opt::Mss { value: 1460 },
            Opt::Nop,
            Opt::Sack {
                blocks: vec![(1, 2)],
            },
            Opt::Other {
                number: 30,
                data: Hex(vec![0x00, 0x81]),
            },
        ];
        let connection = ConnInfo::new(1, dst, src);
        let context = Context {
            connection: &connection,
            now: Instant::ZERO,
        };
        let ssh = SshRecord::redacted(
            &context,
            &Event::Input {
                channel: 0,
                data: b"ls".to_vec(),
            },
            Instant::ZERO,
        )
        .unwrap();
        let visitor = VisitorId {
            source: src.ip(),
            first: crate::inference::LineRef {
                run_id: "run".into(),
                sequence: 4,
            },
        };
        let records = [
            observed(Observation::Syn {
                at_us: 1,
                attachment: attachment.clone(),
                src,
                dst,
                flags: Flags(0x02),
                seq: 100,
                ttl: Some(52),
                ipv4_options: vec![
                    Ipv4Opt::NoOperation,
                    Ipv4Opt::Timestamp {
                        pointer: 5,
                        overflow: 0,
                        timestamps: Timestamp::Addresses(vec![("192.0.2.9".parse().unwrap(), 4)]),
                    },
                    Ipv4Opt::Malformed {
                        number: 9,
                        data: Hex(vec![1, 2]),
                    },
                ],
                ipv4_options_raw: Hex(vec![1, 0x44, 12, 5]),
                options: options.clone(),
                options_fault: Some(OptionsFault::Malformed),
                mptcp: mptcp.clone(),
                payload: Some(Payload::Kept(Hex(b"early".to_vec()))),
                gap_us: Some(40),
            }),
            observed(Observation::Syn {
                at_us: 1,
                attachment: attachment.clone(),
                src,
                dst,
                flags: Flags(0x02),
                seq: 100,
                ttl: None,
                ipv4_options: Vec::new(),
                ipv4_options_raw: Hex::default(),
                options: Vec::new(),
                options_fault: None,
                mptcp: Vec::new(),
                payload: None,
                gap_us: None,
            }),
            observed(Observation::Segment {
                at_us: 2,
                attachment: attachment.clone(),
                src,
                dst,
                flags: Flags(0x18),
                seq: 101,
                options: options.clone(),
                options_fault: None,
                mptcp: mptcp.clone(),
                payload: Payload::Counted(12),
            }),
            observed(Observation::Answer {
                at_us: 3,
                attachment: attachment.clone(),
                src: dst,
                dst: src,
                flags: Flags(0x12),
                options,
                mptcp,
            }),
            observed(Observation::IpOptionsRetransmit {
                at_us: 4,
                attachment: attachment.clone(),
                src,
                dst,
                seq: 100,
                first_syn_us: 1,
                previous_syn_us: 2,
                gap_us: 2,
                phase: RequestPhase::Completed,
                answered_us: Some(2),
                completed_us: Some(3),
                since_completed_us: Some(1),
            }),
            Record::Observation(Observed {
                observation: Observation::Network {
                    at_us: 5,
                    attachment: attachment.clone(),
                    direction: Direction::In,
                    src,
                    dst,
                    fact: Fact::Dns {
                        id: 1,
                        name: "example.internal".into(),
                        query_type: 1,
                        query_class: 1,
                        tcp: false,
                    },
                },
                packet: Some(PacketSource {
                    capture_packet: None,
                    packet_provenance: Provenance::ReassembledIp,
                }),
            }),
            observed(Observation::Network {
                at_us: 5,
                attachment: attachment.clone(),
                direction: Direction::Out,
                src,
                dst,
                fact: Fact::StreamIncomplete {
                    reason: Incomplete::Gap,
                },
            }),
            alone(Observation::PortZero {
                at_us: 6,
                attachment: attachment.clone(),
                protocol: 17,
                src: "192.0.2.1:0".parse().unwrap(),
                dst,
                capture_packet: 4,
                capture_queued: true,
                fragmented: false,
                checksum_valid: None,
            }),
            alone(Observation::StateLimit {
                at_us: 7,
                collection: Collection::Probes,
                limit: 4096,
            }),
            alone(Observation::MptcpNoData {
                at_us: 8,
                attachment: attachment.clone(),
                src,
                dst,
                seq: 100,
                completed: true,
                end: ProbeEnd::Expired,
                capture_queue_complete: Some(true),
            }),
            observed(Observation::Burst {
                at_us: 9,
                src: src.ip(),
                kind: BurstKind::Joins,
                syns: 8,
                window_us: 100_000,
            }),
            alone(Observation::Lost {
                at_us: 10,
                packets: 1,
                observations: 2,
            }),
            alone(Observation::Trap {
                at_us: 11,
                src,
                dst,
                session: "session".into(),
                trap: TrapEvent::Probe {
                    probe: ProbeKind::Hold,
                    elapsed_ms: 150_000,
                    end: TrapProbeEnd::Answered,
                },
            }),
            alone(Observation::Ssh { at_us: 12, ssh }),
            Record::Frame(Frame {
                at_us: 13,
                received_at_us: None,
                timestamp_source: TimestampSource::WorldClock,
                direction: Direction::Out,
                lost: 0,
                rx_queue_dropped: 0,
                tx_queue_dropped: 1,
                nic_rx_dropped: None,
                length: 60,
                bytes: Vec::new(),
            }),
            Record::Lifecycle(Lifecycle::BackendAttached {
                backend: Backend::AfXdp(AfXdp {
                    interface: "ens6".parse().unwrap(),
                    ifindex: 3,
                    mac: [0x0a, 0, 0, 0, 0, 2],
                    driver: "ena".into(),
                    driver_version: "6.12.0".into(),
                    firmware_version: String::new(),
                    bus: "0000:00:06.0".into(),
                    mtu: 1500,
                    queue: 0,
                    combined_channels: 1,
                    max_combined_channels: 2,
                }),
            }),
            Record::Lifecycle(Lifecycle::LocalReady {
                run_id: "run".into(),
            }),
            Record::Lifecycle(Lifecycle::Health {
                writer: crate::evidence::MetricsSnapshot {
                    queued_records: 3,
                    last_sync_us: 9,
                    ..Default::default()
                },
                backend_statistics: None,
            }),
            Record::Attribution(Attribution::Verdict {
                visitor: visitor.clone(),
                inference: Box::new(crate::inference::infer(
                    &crate::inference::tests::visitor(vec![TrapEvent::Credential {
                        shape: crate::traps::CredentialShape::TwoPart,
                        form: crate::traps::CredentialForm::Whole,
                        offered: "a.b".into(),
                    }]),
                    &wire_reading(),
                    None,
                )),
            }),
            Record::Attribution(Attribution::VisitorClosed {
                visitor,
                reason: Closed::Idle,
            }),
            Record::Lifecycle(Lifecycle::Shutdown {
                status: Stopped::Failed,
                error: Some(ShutdownError::from(&fictionet::Error::msg("stopped"))),
                backend_statistics: Some(BackendStatistics::AfXdp {
                    xsk_statistics: XskCounters {
                        rx_dropped: 1,
                        rx_ring_full: 2,
                        rx_fill_ring_empty: 3,
                        rx_invalid: 0,
                        tx_invalid: 0,
                        tx_ring_empty: 0,
                    },
                }),
            }),
            Record::Lifecycle(Lifecycle::Configuration(Box::new(configuration()))),
        ];
        for record in records {
            round_trip(record);
        }
    }

    fn configuration() -> Configuration {
        let commit = "0123456789abcdef0123456789abcdef01234567-dirty";
        Configuration {
            build: "0.0.0".into(),
            build_commit: BuildCommit::parse(commit.as_bytes()),
            world_seed: Some(Seed::from_u64(7)),
            interface: "ens6".parse().unwrap(),
            public_address: Some("198.51.100.20".parse().unwrap()),
            address: "203.0.113.10".parse().unwrap(),
            address_v6: Some("2001:db8::10".parse().unwrap()),
            persona: Persona {
                os: Os::Ubuntu2404,
                http: HttpProfile::Caddy,
            },
            listeners: vec![Listener {
                port: 8081,
                service: Service::Trap(crate::traps::Trap::of(crate::traps::Mcp)),
            }],
            company_hosts: vec![CompanyHost {
                name: "deploy.northbank.internal".parse().unwrap(),
                address: "10.44.0.11".parse().unwrap(),
                http: 80,
                https: 443,
            }],
            ssh_auth: SshAuthPolicy::Accept,
            internet_ipv4: "0.0.0.0/0".parse().unwrap(),
            internet_ipv6: "::/0".parse().unwrap(),
            burst_window_ms: 100,
            burst_syns: 8,
            gateway: "203.0.113.1".parse().unwrap(),
            gateway_v6: GatewayV6::Configured("fe80::1".parse().unwrap()),
            observations: ObservationKind::ALL.to_vec(),
            state_dir: "honeypot-state".into(),
            restricted_evidence: false,
            queue_bytes: 1,
            max_record_bytes: 1,
            rotate_bytes: 1,
            retain_files_per_stream: 3,
            observation_state_limit_per_map: 4096,
            connection_limit: 256,
        }
    }

    /// A configuration line from before the build commit and the world
    /// seed were recorded still reads, without them.
    #[test]
    fn a_configuration_without_its_commit_and_seed_reads_back_without_them() {
        let written = configuration();
        assert!(written.build_commit.is_some() && written.world_seed.is_some());
        let mut value = serde_json::to_value(Record::Lifecycle(Lifecycle::Configuration(
            Box::new(written.clone()),
        )))
        .unwrap();
        let object = value.as_object_mut().unwrap();
        assert!(object.remove("build_commit").is_some());
        assert!(object.remove("world_seed").is_some());
        let Record::Lifecycle(Lifecycle::Configuration(read)) =
            serde_json::from_value(value).unwrap()
        else {
            panic!("a configuration");
        };
        assert_eq!(
            *read,
            Configuration {
                build_commit: None,
                world_seed: None,
                ..written
            }
        );
    }

    /// A commit name is the commit's hex digits, with `-dirty` when the
    /// tree had changes; anything else is refused.
    #[test]
    fn build_commits_parse_from_the_names_the_deploy_gives() {
        let commit = CommitId([0xab; 20]);
        let clean = BuildCommit::parse(commit.to_string().as_bytes()).unwrap();
        assert_eq!((clean.commit, clean.modified), (commit, false));
        let dirty = BuildCommit::parse(format!("{commit}-dirty").as_bytes()).unwrap();
        assert_eq!((dirty.commit, dirty.modified), (commit, true));
        assert_eq!(commit.to_string().parse::<CommitId>(), Ok(commit));
        let short = &commit.to_string()[..39];
        let not_hex = format!("{}g", &commit.to_string()[..39]);
        for refused in [
            short,
            &not_hex,
            &format!("{commit}-clean"),
            &format!("{commit}x"),
        ] {
            assert_eq!(BuildCommit::parse(refused.as_bytes()), None, "{refused}");
        }
    }

    #[test]
    fn the_capture_packet_comes_from_the_packet_or_the_port_zero_fact() {
        let attachment: Arc<str> = Arc::from("internet");
        let port_zero = alone(Observation::PortZero {
            at_us: 0,
            attachment: attachment.clone(),
            protocol: 6,
            src: "192.0.2.1:0".parse().unwrap(),
            dst: "203.0.113.10:22".parse().unwrap(),
            capture_packet: 4,
            capture_queued: true,
            fragmented: false,
            checksum_valid: Some(true),
        });
        assert_eq!(port_zero.capture_packet(), Some(4));
        let lost = Observation::Lost {
            at_us: 0,
            packets: 0,
            observations: 0,
        };
        assert_eq!(observed(lost.clone()).capture_packet(), Some(9));
        assert_eq!(alone(lost).capture_packet(), None);
    }
}

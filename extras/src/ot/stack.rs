//! The look of an embedded TCP/IP stack, as typed data: what a profile
//! states about a device's stack, and the [`Look`] core's network takes.
//!
//! A [`Stack`] holds the values nmap's OS detection reads: the initial TTL
//! of TCP segments, resets and ICMP replies, Don't Fragment, the SYN-ACK
//! window, the MSS the device advertises, which TCP extensions it
//! implements, and what a closed TCP port, a closed UDP port and a ping
//! get. Each profile fills one from its nmap-os-db entry or another
//! capture of the real device and says which.
//!
//! Every stack here counts IPv4 identification on one counter for the
//! whole device, TCP and ICMP each, as every nmap entry the profiles use
//! records (`TI=I`, `CI=I`, `II=I`). The two counters are separate, so a
//! device does not show nmap's shared sequence (`SS=S`).

use std::sync::Arc;

use fictionet::stdlib::devices::station::Look;
use fictionet::stdlib::layer::{Admit, Chain, Env, Layer, PacketCommand, PacketEvent, Packets};
use fictionet::stdlib::network::packet::{CheckedIpPacket, Factory, IpLayer};
use fictionet::stdlib::network::{icmp, ip, tcp};
use fictionet::sync::Mutex;
use fictionet::{Cx, Packet};
use fictionet_buf::Audit;

/// The look of a device's TCP/IP stack.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stack {
    /// The IPv4 header of SYN-ACKs and other segments but resets.
    pub segments: tcp::Ipv4,
    /// The IPv4 header of resets.
    pub resets: tcp::Ipv4,
    /// The initial TTL of ICMP echo replies and errors.
    pub icmp_ttl: u8,
    /// Whether ICMP replies carry Don't Fragment.
    pub icmp_dont_fragment: bool,
    /// The window of a SYN-ACK.
    pub window: u16,
    /// The MSS a SYN-ACK advertises.
    pub mss: tcp::Mss,
    /// The window scale shift a SYN-ACK offers, or none for a stack that
    /// does not implement window scaling.
    pub window_scale: Option<u8>,
    /// Whether the stack implements selective acknowledgment.
    pub sack: bool,
    /// Whether the stack implements TCP timestamps.
    pub timestamps: bool,
    /// The order and padding of the options a SYN-ACK carries.
    pub options: tcp::OptionLayout,
    /// What a segment to a closed TCP port gets.
    pub closed_port: tcp::ClosedPort,
    /// Whether a datagram to a closed UDP port gets ICMP port unreachable.
    pub udp_unreachable: bool,
    /// Whether the stack answers ICMP echo requests.
    pub ping: bool,
    /// Whether an echo request with a nonzero code is answered with that
    /// code, rather than not at all.
    pub echo_nonzero_code: bool,
}

impl Stack {
    /// The [`Look`] core's network takes for this stack. `fcx` draws where
    /// the device's ICMP identification counter starts.
    pub fn look(&self, fcx: &Cx) -> Look {
        let settings = tcp::Settings {
            socket: tcp::SocketSettings {
                layout: self.options,
                syn_window: Some(self.window),
                syn_window_with_timestamps: Some(self.window),
                window_scale: self.window_scale,
                ..tcp::SocketSettings::default()
            },
            timestamp_clock: if self.timestamps {
                tcp::Settings::default().timestamp_clock
            } else {
                None
            },
            closed_port: self.closed_port,
            ..tcp::Settings::default()
        };
        let wire = tcp::Wire {
            segments: self.segments,
            resets: self.resets,
            identification: tcp::Identification::Shared,
            mss: self.mss,
            window_scale: self.window_scale.is_some(),
            sack: self.sack,
        };
        let next_id = Arc::new(Mutex::new(fcx.random_u64() as u16));
        let (ttl, dont_fragment) = (self.icmp_ttl, self.icmp_dont_fragment);
        let icmp = icmp::Options {
            echo_nonzero_code: self.echo_nonzero_code,
            ipv4_fields: Some(Arc::new(move |_, _, tos, error| {
                let mut next = next_id.lock();
                let id = *next;
                *next = id.wrapping_add(1);
                ip::Fields {
                    ttl,
                    tos: if error { 0 } else { tos },
                    id,
                    dont_fragment,
                }
            })),
        };
        let quiet = Quiet {
            ping: self.ping,
            udp_unreachable: self.udp_unreachable,
        };
        let ip = if quiet.ping && quiet.udp_unreachable {
            Factory::default()
        } else {
            Factory::new(move |_| Chain::new(IpLayer::host(), Silence::new(quiet)))
        };
        Look {
            tcp: tcp::Options::default().settings(settings).wire(wire),
            icmp,
            udp: Default::default(),
            ip,
        }
    }
}

/// Which ICMP a stack never sends.
#[derive(Audit, Clone, Copy, Debug)]
struct Quiet {
    ping: bool,
    udp_unreachable: bool,
}

/// An IP layer's upper half for a stack that does not answer pings, or
/// sends no port unreachable for a closed UDP port: echo requests never
/// reach the host's ICMP, and its port unreachables never leave.
#[derive(Audit)]
struct Silence {
    quiet: Quiet,
    up: Option<PacketEvent<CheckedIpPacket>>,
    down: Option<PacketCommand<Packet>>,
}

impl Silence {
    fn new(quiet: Quiet) -> Silence {
        Silence {
            quiet,
            up: None,
            down: None,
        }
    }
}

/// ICMPv4 echo request, and destination unreachable with its port code.
const ECHO_REQUEST: u8 = 8;
const UNREACHABLE: u8 = 3;
const PORT_UNREACHABLE: u8 = 3;

impl Layer for Silence {
    type Lower = Packets<CheckedIpPacket, Packet>;
    type Upper = Packets<CheckedIpPacket, Packet>;
    type Report = std::convert::Infallible;
    type Timer = ();
    type Work = std::convert::Infallible;
    type Done = std::convert::Infallible;
    type Error = std::convert::Infallible;

    fn on_event(
        &mut self,
        _: &mut Env<'_, Self::Report>,
        event: PacketEvent<CheckedIpPacket>,
    ) -> Result<Admit<PacketEvent<CheckedIpPacket>>, Self::Error> {
        if let PacketEvent::Packet(packet) = &event
            && !self.quiet.ping
            && packet.header().src.is_ipv4()
            && packet.header().protocol == ip::protocol::ICMP
            && packet.payload().first() == Some(&ECHO_REQUEST)
        {
            return Ok(Admit::Taken);
        }
        if self.up.is_some() {
            return Ok(Admit::Blocked(event));
        }
        self.up = Some(event);
        Ok(Admit::Taken)
    }

    fn on_command(
        &mut self,
        _: &mut Env<'_, Self::Report>,
        command: PacketCommand<Packet>,
    ) -> Result<Admit<PacketCommand<Packet>>, Self::Error> {
        if let PacketCommand::Send(packet) = &command
            && !self.quiet.udp_unreachable
            && port_unreachable(packet)
        {
            return Ok(Admit::Taken);
        }
        if self.down.is_some() {
            return Ok(Admit::Blocked(command));
        }
        self.down = Some(command);
        Ok(Admit::Taken)
    }

    fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<PacketCommand<Packet>> {
        self.down.take()
    }

    fn take_event(&mut self) -> Option<PacketEvent<CheckedIpPacket>> {
        self.up.take()
    }
}

/// Whether `packet` is an ICMPv4 port unreachable.
fn port_unreachable(packet: &[u8]) -> bool {
    let Some(&first) = packet.first() else {
        return false;
    };
    let len = usize::from(first & 15) * 4;
    first >> 4 == 4
        && packet.get(9) == Some(&ip::protocol::ICMP)
        && packet.get(len) == Some(&UNREACHABLE)
        && packet.get(len + 1) == Some(&PORT_UNREACHABLE)
}

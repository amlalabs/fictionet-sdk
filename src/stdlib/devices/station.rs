//! A device's presence on the network: the protocol views on its ports
//! and the look of its TCP/IP stack.
//!
//! A [`Station`] is data a vendor profile can build: a [`Look`] for the
//! stack (TCP choices, ICMP replies, UDP choices, the IP layer) and the
//! [`View`]s it serves, each on its protocol's port or one the profile
//! names. [`Station::host`] applies both to a [`Host`]. Every port without
//! a view is closed, and answers as the look's TCP settings say a closed
//! port does.
//!
//! ```
//! # use fictionet::stdlib::devices::{modbus::{Mapped, MemoryMap, ModbusView}, plc::{Config, Plc, Scan}, process::{shared, Tank}, station::Station};
//! # use fictionet::stdlib::world::net::Host;
//! # use std::sync::Arc;
//! let plc = shared(Plc::<Tank>::new(Config::default(), |_: &mut Scan<'_>| {}, ()));
//! let station = Station::new()
//!     .view(ModbusView::new(Arc::new(Mapped::new(plc, MemoryMap::default()))));
//! assert_eq!(station.ports().collect::<Vec<_>>(), [502]);
//! let host = station.host(Host::new("plc1").at("192.168.0.10".parse::<std::net::Ipv4Addr>().unwrap()));
//! ```

use fictionet::stdlib::network::{icmp, packet, tcp, udp};
use fictionet::stdlib::world::net::Host;

/// A protocol a device serves on a TCP or UDP port.
pub trait View: Send + 'static {
    /// The port the protocol uses unless the station names another.
    fn port(&self) -> u16;

    /// Serves the protocol on `port` of `host`.
    fn serve(self: Box<Self>, port: u16, host: Host) -> Host;
}

/// How a device's TCP/IP stack answers: the slots a vendor profile fills
/// to make a controller answer TCP and ICMP the way the real model does.
/// The default is core's own stack.
#[derive(Clone, Default)]
pub struct Look {
    /// TCP: window, option layout, closed-port answers, timers, buffers.
    pub tcp: tcp::Options,
    /// ICMP: echo choices and the IPv4 header fields of replies and
    /// errors, TTL among them.
    pub icmp: icmp::Options,
    /// UDP: what a datagram to a closed port gets.
    pub udp: udp::Settings,
    /// The IP layer between the machine's interface and its transports,
    /// for a stack whose IP behavior differs from core's.
    pub ip: packet::Factory,
}

/// A device's presence: its stack's look and the views on its ports.
#[derive(Default)]
pub struct Station {
    look: Look,
    views: Vec<(u16, Box<dyn View>)>,
}

impl Station {
    /// A station with core's look and no views.
    pub fn new() -> Station {
        Station::default()
    }

    /// Uses `look` for the stack.
    pub fn look(mut self, look: Look) -> Station {
        self.look = look;
        self
    }

    /// Serves `view` on its protocol's port.
    pub fn view(self, view: impl View) -> Station {
        let port = view.port();
        self.view_on(port, view)
    }

    /// Serves `view` on `port`.
    pub fn view_on(mut self, port: u16, view: impl View) -> Station {
        self.views.push((port, Box::new(view)));
        self
    }

    /// The ports with a view, in the order they were added.
    pub fn ports(&self) -> impl Iterator<Item = u16> + '_ {
        self.views.iter().map(|&(port, _)| port)
    }

    /// `host` with this station's look and views. Two views on one port
    /// make the network fail to start, as two services on one port do.
    pub fn host(self, host: Host) -> Host {
        let Look { tcp, icmp, udp, ip } = self.look;
        let host = host
            .tcp_options(tcp)
            .icmp_options(icmp)
            .udp_settings(udp)
            .ip_factory(ip);
        self.views
            .into_iter()
            .fold(host, |host, (port, view)| view.serve(port, host))
    }
}

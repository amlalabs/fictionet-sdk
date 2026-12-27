//! Differential tests of Fictionet's link, IP, TCP and UDP layers (through
//! `fictionet-net`) and its DHCP and DNS clients.
//!
//! Each scenario runs the stack under test against a peer over an emulated
//! link that can lose, duplicate, delay and reorder frames:
//!
//! - the Linux kernel's own TCP/IP, in a QEMU guest ([`vm`]), in real time;
//! - smoltcp, or Fictionet itself, in-process, on a simulated clock.
//!
//! The same scenarios run with smoltcp as the stack under test, so a failure
//! only Fictionet shows is Fictionet's. Every run is judged three ways: the
//! applications' outcome (every octet delivered once and in order, the
//! right ends and errors, no hang), the rules [`monitor`] checks on every
//! frame either side sent, and, in [`probe`], segment-by-segment answers to
//! crafted segments, compared with Linux's answers to the same segments.

#![allow(
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    clippy::cast_possible_wrap,
    clippy::cast_precision_loss,
    reason = "frame fields and clocks: the widths are the wire's; times are printed in seconds"
)]

pub mod app;
pub mod configs;
pub mod dnswire;
pub mod dst;
#[cfg(feature = "formal-tcpip")]
pub mod formal_tcpip;
#[cfg(feature = "freertos")]
pub mod freertos;
#[cfg(feature = "gvisor")]
pub mod gvisor;
#[cfg(any(feature = "lwip", feature = "freertos"))]
pub mod library;
pub mod link;
pub mod linux_setup;
pub mod long;
#[cfg(feature = "lwip")]
pub mod lwip;
pub mod monitor;
pub mod netcases;
pub mod nohangs;
#[cfg(feature = "packetdrill")]
pub mod packetdrill;
pub mod probe;
#[cfg(feature = "rattle")]
pub mod rattle;
pub mod reassemble;
pub mod router;
pub mod run;
pub mod scenarios;
pub mod sendcases;
pub mod stack;
pub mod suite;
pub mod tcp_late_read;
pub mod udp_close;
pub mod udp_short;
pub mod vm;
pub mod wire;

/// Fictionet's stack (`fictionet-net`) as a [`stack::Stack`].
pub mod ours {
    use fictionet_net as net;

    /// This branch's stack takes one source per consumer of randomness:
    /// each is seeded from `seed` and its place.
    fn config_of(hardware: HardwareAddress, seed: u64) -> net::Config {
        use fictionet_core::{DadSource, IsnKey, NdSource, PortSource, UdpPortSource};
        use fictionet_net::iface::{Ipv4IdKey, LinkSources};
        let of = |place: u8| {
            let mut bytes = [place; 32];
            bytes[..8].copy_from_slice(&seed.to_le_bytes());
            bytes
        };
        net::Config::new(
            hardware,
            IsnKey::new(of(1)),
            PortSource::new(of(2)),
            LinkSources {
                nd: NdSource::new(of(3)),
                dad: DadSource::new(of(6)),
            },
            Ipv4IdKey::new(of(8)),
        )
        .udp_ports(UdpPortSource::new(of(7)))
    }

    /// The network, for the largest device MTU a scenario draws (9000): its
    /// arenas take every MTU the difftest runs. Its UDP sockets may acquire
    /// an IPv4 address (for the DHCP client).
    type HostNet = net::Net<
        net::iface::OwnedTcp,
        net::iface::OwnedUdp<true>,
        { net::iface::reassembly_arena(9000) },
        { net::iface::message_arena(9000) },
    >;

    const NAME: &str = "fictionet";
    include!("device_ours.rs");
    include!("host.rs");
    include!("host_ours.rs");
    include!("fictionet_services.rs");
}

/// smoltcp as a [`stack::Stack`]: 0.14.0, or its main branch with the
/// `smoltcp-main` feature.
pub mod smol {
    #[cfg(not(feature = "smoltcp-main"))]
    use smoltcp as net;
    #[cfg(feature = "smoltcp-main")]
    use smoltcp_main as net;

    /// Which smoltcp this build runs.
    #[cfg(not(feature = "smoltcp-main"))]
    pub const VERSION: &str = "smoltcp 0.14.0";
    /// Which smoltcp this build runs.
    #[cfg(feature = "smoltcp-main")]
    pub const VERSION: &str = "smoltcp main 7de37764f7";

    /// What `SocketSet::get` gives for a TCP socket.
    type TcpRef<'s> = &'s tcp::Socket<'static>;
    /// What `SocketSet::get_mut` gives for a TCP socket.
    type TcpMut = tcp::Socket<'static>;

    /// No congestion controller, whatever the setting asks: the difftest
    /// builds smoltcp without `socket-tcp-reno` and `socket-tcp-cubic`,
    /// but a workspace build unifies features (the stack's benches turn
    /// `socket-tcp-reno` on), and smoltcp's default controller follows
    /// them. Set every time, a run is the same in every build.
    fn set_congestion(socket: &mut TcpMut, _: crate::stack::Congestion) {
        socket.set_congestion_control(tcp::CongestionControl::None);
    }

    /// smoltcp takes no data before ESTABLISHED, so none goes back to LISTEN.
    const fn abandoned(_: &mut TcpMut) -> u64 {
        0
    }

    /// smoltcp takes one seed.
    fn config_of(hardware: HardwareAddress, seed: u64) -> Config {
        let mut config = Config::new(hardware);
        config.random_seed = seed;
        config
    }

    /// The interface.
    type Interface = net::iface::Interface;

    const NAME: &str = "smoltcp";
    include!("device_smol.rs");
    include!("host.rs");
    include!("host_smol.rs");
    include!("smol_services.rs");
}

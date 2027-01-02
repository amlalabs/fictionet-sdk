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
pub mod arp_change;
pub mod configs;
pub mod dnswire;
pub mod dst;
mod error_about_error;
pub mod extension_headers;
mod fin_again;
mod fin_edge;
#[cfg(feature = "formal-tcpip")]
pub mod formal_tcpip;
#[cfg(feature = "freertos")]
pub mod freertos;
#[cfg(feature = "gvisor")]
pub mod gvisor;
mod handshake_probes;
pub mod http;
pub mod icmp_cases;
mod idle_receiver;
mod left_out;
#[cfg(any(feature = "lwip", feature = "freertos"))]
pub mod library;
pub mod link;
pub mod linux_setup;
pub mod long;
#[cfg(feature = "lwip")]
pub mod lwip;
pub mod monitor;
pub mod neighbors;
pub mod netcases;
pub mod next_hops;
pub mod nohangs;
#[cfg(feature = "packetdrill")]
pub mod packetdrill;
pub mod probe;
mod probe_text;
#[cfg(feature = "rattle")]
pub mod rattle;
pub mod reassemble;
mod reopen_number;
mod reopen_text;
pub mod route_choice;
pub mod router;
pub mod run;
pub mod scenarios;
pub mod second_judge;
pub mod sendcases;
pub mod ssh;
pub mod stack;
pub mod stations;
pub mod suite;
pub mod syn_cookies;
pub mod tcp_late_read;
pub mod udp_close;
pub mod udp_short;
pub mod vm;
pub mod wire;
pub mod wrong_octet;

/// Fictionet's stack (`fictionet-net`) as a [`stack::Stack`].
pub mod ours {
    use fictionet_net as net;

    /// The stack takes one secret for each use of randomness: each is made
    /// from `seed` and its place.
    fn secrets_of(seed: u64) -> net::Secrets {
        let of = |place: u8| {
            let mut bytes = [place; 32];
            bytes[..8].copy_from_slice(&seed.to_le_bytes());
            bytes
        };
        net::Secrets {
            tcp_sequence_numbers: of(1),
            tcp_ports: of(2),
            udp_ports: of(7),
            ipv4_identifications: of(8),
            neighbor_times: of(3),
            duplicate_address_nonces: of(6),
        }
    }

    /// The network. Its UDP sockets may acquire
    /// an IPv4 address (for the DHCP client).
    type HostNet = net::AcquiringOwnedNet;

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
    use {smoltcp as _, smoltcp_main as net};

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

/// External clients must have a private network even when instructed
/// to talk only over a Unix socket. Keep argument bytes intact.
fn client(program: impl AsRef<std::ffi::OsStr>) -> std::io::Result<std::process::Command> {
    let mut cmd = std::process::Command::new("unshare");
    cmd.args(["-Urn", "--"])
        .arg(std::env::current_exe()?)
        .arg("--loopback-client")
        .arg(std::fs::read_link("/proc/self/ns/net")?)
        .arg(program);
    Ok(cmd)
}

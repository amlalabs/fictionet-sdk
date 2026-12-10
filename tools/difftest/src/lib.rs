//! Differential tests of Fictionet's link, IP, TCP and UDP layers (through
//! `fictionet-net`, the smoltcp-shaped interface) and its DHCP and DNS
//! clients.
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
#[cfg(feature = "freertos")]
pub mod freertos;
#[cfg(feature = "gvisor")]
pub mod gvisor;
#[cfg(any(feature = "lwip", feature = "freertos"))]
pub mod library;
pub mod link;
#[cfg(feature = "lwip")]
pub mod lwip;
pub mod monitor;
pub mod netcases;
pub mod nohangs;
#[cfg(feature = "packetdrill")]
pub mod packetdrill;
pub mod probe;
pub mod run;
pub mod scenarios;
pub mod sendcases;
pub mod stack;
pub mod suite;
pub mod vm;
pub mod wire;

/// Names the TCP hosts of ours this thread makes from here on, for the
/// clause checker's recorder (feature `trace`; otherwise nothing).
#[allow(
    clippy::missing_const_for_fn,
    reason = "with the trace feature it calls the recorder"
)]
pub fn trace_label(name: &str) {
    #[cfg(feature = "trace")]
    fictionet_layer_tcp::trace::label(Some(name));
    #[cfg(not(feature = "trace"))]
    let _ = name;
}

/// Runs `f` with the clause checker's recorder off on this thread (a search
/// over seeds, not a run).
pub fn untraced<R>(f: impl FnOnce() -> R) -> R {
    #[cfg(feature = "trace")]
    return fictionet_layer_tcp::trace::quiet(f);
    #[cfg(not(feature = "trace"))]
    f()
}

/// Fictionet's stack (`fictionet-net`) as a [`stack::Stack`].
pub mod ours {
    use fictionet_net as net;

    /// What `SocketSet::get` gives for a TCP socket: a view of the set's
    /// host.
    type TcpRef<'s> = tcp::View<'s, 'static>;
    /// What `SocketSet::get_mut` gives for a TCP socket: the set's member.
    type TcpMut = tcp::Member<'static>;

    /// Sets the socket's congestion controller (RFC 5681 Reno, RFC 9438 CUBIC).
    fn set_congestion(socket: &mut TcpMut, congestion: crate::stack::Congestion) {
        socket.set_congestion_control(match congestion {
            crate::stack::Congestion::Reno => tcp::Algorithm::Reno,
            crate::stack::Congestion::Cubic => tcp::Algorithm::Cubic,
        });
    }

    /// Octets queued in SYN-RECEIVED that went with a connection returned
    /// to LISTEN.
    fn abandoned(socket: &mut TcpMut) -> u64 {
        socket.take_abandoned()
    }

    /// This branch's stack takes one source per consumer of randomness:
    /// each is seeded from `seed` and its place.
    fn config_of(hardware: HardwareAddress, seed: u64) -> Config {
        use fictionet_core::{DadSource, DhcpSource, DnsSource, IsnKey, NdSource, PortSource};
        use fictionet_net::iface::LinkSources;
        let of = |place: u8| {
            let mut bytes = [place; 32];
            bytes[..8].copy_from_slice(&seed.to_le_bytes());
            bytes
        };
        Config::new(
            hardware,
            IsnKey::new(of(1)),
            PortSource::new(of(2)),
            LinkSources {
                nd: NdSource::new(of(3)),
                dad: DadSource::new(of(6)),
            },
            DhcpSource::new(of(4)),
            DnsSource::new(of(5)),
        )
    }

    /// The interface, configured for the largest device MTU a scenario
    /// draws (9000): its arenas take every MTU the difftest runs.
    type Interface = net::iface::InterfaceOf<
        { net::iface::reassembly_arena(9000) },
        { net::iface::message_arena(9000) },
    >;

    const NAME: &str = "fictionet";
    include!("host.rs");
}

/// smoltcp 0.14 as a [`stack::Stack`].
pub mod smol {
    use smoltcp as net;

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
    include!("host.rs");
}

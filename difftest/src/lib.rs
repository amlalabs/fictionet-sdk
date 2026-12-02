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

    /// Sets the socket's congestion controller (RFC 5681 Reno, RFC 9438 CUBIC).
    const fn set_congestion(socket: &mut tcp::Socket<'_>, congestion: crate::stack::Congestion) {
        socket.set_congestion_control(match congestion {
            crate::stack::Congestion::Reno => fictionet_layer_tcp::Algorithm::Reno,
            crate::stack::Congestion::Cubic => fictionet_layer_tcp::Algorithm::Cubic,
        });
    }

    /// Octets queued in SYN-RECEIVED that went with a connection returned
    /// to LISTEN.
    const fn abandoned(socket: &mut tcp::Socket<'_>) -> u64 {
        socket.take_abandoned()
    }

    /// The world draws one seed per entropy source from its own stream
    /// keyed by `seed`.
    fn seed_sources(config: &mut Config, seed: u64) {
        let mut world = {
            let mut key = [0; 32];
            key[..8].copy_from_slice(&seed.to_le_bytes());
            fictionet_core::Stream::new(key)
        };
        let mut draw = || {
            let mut seed = [0; 32];
            world.fill(&mut seed);
            seed
        };
        config.isn_key = fictionet_core::IsnKey::new(draw());
        config.ports = fictionet_core::PortSource::new(draw());
        config.cookie_key = fictionet_core::CookieKey::new(draw());
        config.nd = fictionet_net::iface::LinkSources {
            nd: fictionet_core::NdSource::new(draw()),
            dad: fictionet_core::DadSource::new(draw()),
        };
        config.dhcp = fictionet_core::DhcpSource::new(draw());
        config.dns = fictionet_core::DnsSource::new(draw());
    }

    /// The server idle timeout the harness gives the DNS engine, in
    /// milliseconds: the harness's own choice, as no RFC fixes one (RFC
    /// 7766 section 6.2.3); the host only opens connections to servers.
    const DNS_SERVER_IDLE_MS: u64 = 1_000;

    /// The host's socket set, with the DNS timers its DNS sockets need.
    fn new_sockets() -> SocketSet<'static> {
        let mut sockets = SocketSet::new(Vec::new());
        let timed = sockets.set_dns_timers(dns::DnsTimers::new(DNS_SERVER_IDLE_MS));
        debug_assert!(timed, "the DNS timers are in the engine's ranges");
        sockets
    }

    const NAME: &str = "fictionet";
    include!("host.rs");
}

/// smoltcp 0.14 as a [`stack::Stack`].
pub mod smol {
    use smoltcp as net;

    /// smoltcp here is built with no congestion controller to choose.
    const fn set_congestion(_: &mut tcp::Socket<'_>, _: crate::stack::Congestion) {}

    /// smoltcp takes no data before ESTABLISHED, so none goes back to LISTEN.
    const fn abandoned(_: &mut tcp::Socket<'_>) -> u64 {
        0
    }

    /// smoltcp takes one seed.
    const fn seed_sources(config: &mut Config, seed: u64) {
        config.random_seed = seed;
    }

    /// The host's socket set.
    fn new_sockets() -> SocketSet<'static> {
        SocketSet::new(Vec::new())
    }

    const NAME: &str = "smoltcp";
    include!("host.rs");
}

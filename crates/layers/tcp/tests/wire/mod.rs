//! Two hosts wired through TCP's network side, as IP drives it: a segment
//! leaves a host by `Layer::prepare` and `Layer::emit`, behind the IP header
//! written here from what the host asked of IP, and arrives at the other by
//! `Takes::arrive`, as IP hands it up. For the callers outside the crate (the
//! events bench, the trace replay).

use fictionet_core::Address;
use fictionet_core::layer::{Layer, Takes};
use fictionet_interface_datagrams::{Datagram, Specific, Up, Upward};
use fictionet_interface_packets::LinkCast;
use fictionet_layer_tcp::{Memory, PROTOCOL, Tcp};

/// The IP header written in front of `len` octets of segment for a SEND of
/// `tos` from `source` to `destination` into `packet`.
pub fn ip_header(packet: &mut [u8], source: Address, destination: Address, tos: u8, len: usize) {
    match (source, destination) {
        (Address::V4(s), Address::V4(d)) => {
            let total = (20 + len) as u16;
            packet[..20].fill(0);
            packet[0] = 0x45;
            packet[1] = tos;
            packet[2..4].copy_from_slice(&total.to_be_bytes());
            packet[8] = 64;
            packet[9] = PROTOCOL;
            packet[12..16].copy_from_slice(&s);
            packet[16..20].copy_from_slice(&d);
        }
        (Address::V6(s), Address::V6(d)) => {
            packet[..40].fill(0);
            packet[0] = 0x60 | (tos >> 4);
            packet[1] = tos << 4;
            packet[4..6].copy_from_slice(&(len as u16).to_be_bytes());
            packet[6] = PROTOCOL;
            packet[7] = 64;
            packet[8..24].copy_from_slice(&s);
            packet[24..40].copy_from_slice(&d);
        }
        _ => panic!("a SEND across families"),
    }
}

/// The next segment `host` sends at `now`, in an IP packet written into
/// `packet`: the packet's length and where its segment starts.
pub fn out<M: Memory>(host: &mut Tcp<M>, now: u64, packet: &mut [u8]) -> Option<(usize, usize)> {
    let header = Layer::prepare(host, now)?;
    let send = header.requested;
    let start = match send.destination {
        Address::V4(_) => 20,
        Address::V6(_) => 40,
    };
    Layer::emit(host, now, &mut packet[start..start + header.len]);
    ip_header(packet, send.source, send.destination, send.tos, header.len);
    Some((start + header.len, start))
}

/// The IP packet `packet`, whose segment starts at `start`, handed up to
/// `host` at `now`.
pub fn into<M: Memory>(host: &mut Tcp<M>, now: u64, packet: &[u8], start: usize) {
    use fictionet_interface_datagrams::DatagramEndpoints;
    let (endpoints, traffic_class) = if packet[0] >> 4 == 6 {
        (
            DatagramEndpoints::V6 {
                source: u128::from_be_bytes(packet[8..24].try_into().unwrap()),
                destination: u128::from_be_bytes(packet[24..40].try_into().unwrap()),
            },
            (packet[0] << 4) | (packet[1] >> 4),
        )
    } else {
        (
            DatagramEndpoints::V4 {
                source: u32::from_be_bytes(packet[12..16].try_into().unwrap()),
                destination: u32::from_be_bytes(packet[16..20].try_into().unwrap()),
            },
            packet[1],
        )
    };
    let d = Datagram {
        endpoints,
        traffic_class,
        delivery: endpoints.delivery(LinkCast::Unicast, false),
        source_class: endpoints.source_class(false, false),
        packet,
        start: start as u32,
        end: packet.len() as u32,
        specific: Specific::Destination,
        link: LinkCast::Unicast,
        reply_allowed: true,
        directed_broadcast: false,
        source_directed_broadcast: false,
        from_outside: true,
        source_anycast: false,
        options_start: 20,
        options_apart: 0,
    };
    let _ = Takes::arrive(
        host,
        now,
        Up::Upward(Upward::Transport {
            protocol: PROTOCOL,
            d,
        }),
    );
}

/// More segments than any host here sends at one time.
pub const ENDLESS: u32 = 2_000_000;

/// Every segment `from` sends at `now`, handed to `to`; whether any went.
///
/// # Panics
///
/// If `from` always has one more segment.
pub fn moved<M: Memory, N: Memory>(from: &mut Tcp<M>, to: &mut Tcp<N>, now: u64) -> bool {
    let mut packet = [0u8; 1600];
    for went in 0..ENDLESS {
        let Some((len, start)) = out(from, now, &mut packet) else {
            return went > 0;
        };
        into(to, now, &packet[..len], start);
    }
    panic!("no end of segments at {now}");
}

//! Two facts about a row at a device of IP MTU `mtu`, checked after every
//! step of a passive and an active handshake on IPv4 and IPv6, with and
//! without Timestamps, at every small MTU and some large ones:
//! a row's send MSS plus the 12 octets of the Timestamps option when they
//! are agreed is at most the device MSS: OPEN sets min(default, device
//! MSS), and a SYN sets Eff.snd.MSS = min(SendMSS + 20, MMS_S) - 20 - 12
//! with Timestamps (RFC 9293 section 3.7.1), MMS_S = device MSS + 20, which
//! the listener and SYN-SENT refuse to leave at zero. So MMS_S holds a
//! timestamped header of 32 octets whenever Timestamps are agreed.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::{F_ACK, F_SYN, Host, Opens, made_rows as made};
use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall};
use fictionet_layer_tcp::{Bound, Stamps, State, Syns};
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Summary, Timestamps};

static SYN_SENT_SEEN: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
static STAMPS_SEEN: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
static STAMPS_SMALL_SEEN: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

const V4: Network = Network::V4 {
    source: 0x0a00_0001,
    destination: 0x0a00_0002,
};
const V6: Network = Network::V6 {
    source: 0xfe80 << 112 | 1,
    destination: 0xfe80 << 112 | 2,
};

fn back(network: Network) -> Network {
    match network {
        Network::V4 {
            source,
            destination,
        } => Network::V4 {
            source: destination,
            destination: source,
        },
        Network::V6 {
            source,
            destination,
        } => Network::V6 {
            source: destination,
            destination: source,
        },
    }
}

/// The two clauses on row 0, for the device MTU `mtu`.
fn check(host: &Host, mtu: u32, what: &str) {
    let row = &host.rows[0];
    let inc = &row.incarnation;
    if matches!(inc.state, State::Closed | State::Listen) {
        return;
    }
    let dev = fictionet_layer_tcp::device_mss(&inc.ends.network, mtu);
    if matches!(inc.state, State::SynSent) {
        SYN_SENT_SEEN.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    }
    let options = if matches!(inc.agreed.stamps, Stamps::On) {
        STAMPS_SEEN.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        if dev < 40 {
            STAMPS_SMALL_SEEN.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        }
        12
    } else {
        0
    };
    assert!(
        inc.agreed.send_mss + options <= dev,
        "send MSS {} and options {options} above device MSS {dev} in {:?}: {what}",
        inc.agreed.send_mss,
        inc.state
    );
}

fn segment_bytes(network: Network, out: Outgoing) -> Vec<u8> {
    let header = segment::encode(&network, &out, &[]).expect("fits");
    header.bytes[..header.len as usize].to_vec()
}

fn options(mss: u16, stamps: Option<(u32, u32)>) -> Summary {
    let mut o = Summary::absent();
    o.mss = Some(mss);
    o.timestamps = stamps.map(|(value, echo)| Timestamps { value, echo });
    o
}

fn drain(host: &mut Host, now: u64) -> Option<segment::Decoded> {
    let mut out = vec![0u8; 70000];
    let (n, net) = crate::common::pull(host, &mut out, now)?;
    Some(segment::decode(&net, &out[..n]).expect("own segment decodes"))
}

/// A listener takes a SYN, then the ACK of its SYN,ACK.
fn passive(network: Network, mtu: u32, offer: bool, stamps: bool, peer_mss: u16) {
    let what = format!("passive {network:?} {mtu} {offer} {stamps} {peer_mss}");
    let mut host: Host = made(1, 4096, 3);
    host.set_device_mtu(mtu);
    host.listen(0, 80, Bound::Any).unwrap();
    host.rows[0].set_timestamps(offer);
    let peer = back(network);
    let syn = Outgoing {
        source_port: 10000,
        destination_port: 80,
        sequence: 100,
        acknowledgment: 0,
        flags: F_SYN,
        window: 4096,
        urgent: 0,
        options: options(peer_mss, stamps.then_some((7, 0))),
    };
    let _ = host.take_with_mtu(&peer, &segment_bytes(peer, syn), Syns::Taken, false, 0, mtu);
    check(&host, mtu, &what);
    let Some(d) = drain(&mut host, 0) else {
        return;
    };
    check(&host, mtu, &what);
    if d.fields.flags != F_SYN | F_ACK {
        return;
    }
    let ack = Outgoing {
        source_port: 10000,
        destination_port: 80,
        sequence: 101,
        acknowledgment: d.fields.sequence.wrapping_add(1),
        flags: F_ACK,
        window: 4096,
        urgent: 0,
        options: options(
            peer_mss,
            stamps.then_some((8, d.options.timestamps.map_or(0, |t| t.value))),
        )
        .without_mss(),
    };
    let _ = host.take_with_mtu(&peer, &segment_bytes(peer, ack), Syns::Taken, false, 1, mtu);
    check(&host, mtu, &what);
}

trait WithoutMss {
    fn without_mss(self) -> Self;
}
impl WithoutMss for Summary {
    fn without_mss(mut self) -> Self {
        self.mss = None;
        self
    }
}

/// An active OPEN, then the peer's SYN,ACK (`crossing` false) or a crossing
/// SYN (`crossing` true).
fn active(network: Network, mtu: u32, offer: bool, stamps: bool, peer_mss: u16, crossing: bool) {
    let what = format!("active {network:?} {mtu} {offer} {stamps} {peer_mss} {crossing}");
    let mut host: Host = made(1, 4096, 3);
    host.set_device_mtu(mtu);
    let (local_address, remote_address) = fictionet_layer_tcp::addresses_of(&network);
    let opened = host.host_call(
        0,
        TcpHostCall::OpenActive {
            row: 0,
            local_address,
            local_port: 10000,
            remote_address,
            remote_port: 80,
        },
    );
    if !matches!(opened, TcpHostAnswer::Named(_)) {
        return;
    }
    host.rows[0].set_timestamps(offer);
    check(&host, mtu, &what);
    let Some(syn) = drain(&mut host, 0) else {
        check(&host, mtu, &what);
        return;
    };
    check(&host, mtu, &what);
    let peer = back(network);
    let answer = Outgoing {
        source_port: 80,
        destination_port: 10000,
        sequence: 5000,
        acknowledgment: if crossing {
            0
        } else {
            syn.fields.sequence.wrapping_add(1)
        },
        flags: if crossing { F_SYN } else { F_SYN | F_ACK },
        window: 4096,
        urgent: 0,
        options: options(
            peer_mss,
            stamps.then_some((
                7,
                if crossing {
                    0
                } else {
                    syn.options.timestamps.map_or(0, |t| t.value)
                },
            )),
        ),
    };
    let _ = host.take(&peer, &segment_bytes(peer, answer), Syns::Taken, 1);
    check(&host, mtu, &what);
    let _ = drain(&mut host, 1);
    check(&host, mtu, &what);
}

#[test]
fn send_mss_and_timestamps_room_hold_at_every_device_mtu() {
    let mut mtus: Vec<u32> = (68..=160).collect();
    mtus.extend([0, 576, 1280, 1500, 9000, 65535]);
    for network in [V4, V6] {
        for &mtu in &mtus {
            for offer in [false, true] {
                for stamps in [false, true] {
                    for peer_mss in [1, 48, 536, 1460, 8960, 65535] {
                        passive(network, mtu, offer, stamps, peer_mss);
                        active(network, mtu, offer, stamps, peer_mss, false);
                        active(network, mtu, offer, stamps, peer_mss, true);
                    }
                }
            }
        }
    }
    use std::sync::atomic::Ordering::Relaxed;
    // The sweep reaches both clauses, Timestamps near the smallest device MSS included.
    assert!(SYN_SENT_SEEN.load(Relaxed) > 0);
    assert!(STAMPS_SEEN.load(Relaxed) > 0);
    assert!(STAMPS_SMALL_SEEN.load(Relaxed) > 0);
}

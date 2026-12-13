//! A listener on a device of small IP MTU answers a SYN with RST,ACK exactly
//! when MMS_S <= the SYN,ACK's TCP header (20, or 32 with Timestamps), where
//! MMS_S = device MSS + 20 (RFC 9293 section 3.7.1: Eff.snd.MSS =
//! min(SendMSS + 20, MMS_S) - TCPhdrsize - IPoptionsize has no room left).
//! Above that it answers SYN,ACK with MSS option MMS_S - 20.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::{F_ACK, F_RST, F_SYN, Host, Opens, made_rows as made};
use fictionet_layer_tcp::{Bound, Syns};
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Summary, Timestamps};

const V4: Network = Network::V4 {
    source: 0x0a00_0001,
    destination: 0x0a00_0002,
};
const V6: Network = Network::V6 {
    source: 0xfe80 << 112 | 1,
    destination: 0xfe80 << 112 | 2,
};

/// The answer a listener on port 80 (Timestamps offered when `offer`) makes
/// at device MTU `mtu` to a SYN with MSS 1460 (Timestamps when `stamps`):
/// its flags and MSS option.
fn answer(network: Network, mtu: u32, offer: bool, stamps: bool) -> (u8, Option<u16>) {
    let mut host: Host = made(1, 4096, 3);
    host.listen(0, 80, Bound::Any).unwrap();
    host.rows[0].set_timestamps(offer);
    let mut options = Summary::absent();
    options.mss = Some(1460);
    if stamps {
        options.timestamps = Some(Timestamps { value: 7, echo: 0 });
    }
    let syn = Outgoing {
        source_port: 10000,
        destination_port: 80,
        sequence: 100,
        acknowledgment: 0,
        flags: F_SYN,
        window: 4096,
        urgent: 0,
        options,
    };
    let header = segment::encode(&network, &syn, &[]).expect("fits");
    let bytes = header.bytes[..header.len as usize].to_vec();
    let _ = host.take_with_mtu(&network, &bytes, Syns::Taken, false, 0, mtu);
    let mut out = vec![0u8; 70000];
    let (n, net) = crate::common::pull(&mut host, &mut out, 0).expect("an answer goes");
    let d = segment::decode(&net, &out[..n]).expect("own segment decodes");
    assert!(
        crate::common::pull(&mut host, &mut out, 0).is_none(),
        "one answer"
    );
    (d.fields.flags, d.options.mss)
}

/// The RFC 9293 section 3.7.1 condition: MMS_S <= the SYN,ACK header.
fn no_room(network: Network, mtu: u32, ts_used: bool) -> bool {
    let mms_s = fictionet_layer_tcp::device_mss(&network, mtu) + 20;
    mms_s <= if ts_used { 32 } else { 20 }
}

#[test]
fn listener_resets_exactly_when_mms_s_leaves_no_room() {
    // The named cases.
    assert_eq!(answer(V4, 40, false, false), (F_RST | F_ACK, None));
    assert_eq!(answer(V4, 41, false, false), (F_SYN | F_ACK, Some(1)));
    assert_eq!(answer(V4, 52, false, false), (F_SYN | F_ACK, Some(12)));
    assert_eq!(answer(V4, 60, true, true), (F_SYN | F_ACK, Some(20)));
    for mtu in 68..=72 {
        assert_eq!(
            answer(V6, mtu, true, true),
            (F_RST | F_ACK, None),
            "v6 {mtu}"
        );
    }
    assert_eq!(answer(V6, 73, true, true), (F_SYN | F_ACK, Some(13)));
    // Every small MTU on both versions, every Timestamps combination.
    for (network, top) in [(V4, 120u32), (V6, 140)] {
        for mtu in 1..=top {
            for offer in [false, true] {
                for stamps in [false, true] {
                    let (flags, mss) = answer(network, mtu, offer, stamps);
                    let ts_used = offer && stamps;
                    if no_room(network, mtu, ts_used) {
                        assert_eq!(flags, F_RST | F_ACK, "{network:?} {mtu} {offer} {stamps}");
                    } else {
                        assert_eq!(flags, F_SYN | F_ACK, "{network:?} {mtu} {offer} {stamps}");
                        let dev = fictionet_layer_tcp::device_mss(&network, mtu);
                        assert_eq!(mss.map(u64::from), Some(dev), "{network:?} {mtu}");
                    }
                }
            }
        }
    }
}

/// SYN-SENT on IPv6 at device MTU `mtu` (Timestamps offered when `offer`):
/// the flags of the answer to a SYN,ACK with MSS 1460 (Timestamps echoing
/// the SYN when `stamps`).
fn syn_sent_answer(mtu: u32, offer: bool, stamps: bool) -> u8 {
    use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall};
    let mut host: Host = made(1, 4096, 3);
    host.set_device_mtu(mtu);
    let (local_address, remote_address) = fictionet_layer_tcp::addresses_of(&V6);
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
    assert!(matches!(opened, TcpHostAnswer::Named(_)), "opens at {mtu}");
    host.rows[0].set_timestamps(offer);
    let mut out = vec![0u8; 70000];
    let (n, net) = crate::common::pull(&mut host, &mut out, 0).expect("the SYN goes");
    let syn = segment::decode(&net, &out[..n]).expect("own segment decodes");
    let back = Network::V6 {
        source: 0xfe80 << 112 | 2,
        destination: 0xfe80 << 112 | 1,
    };
    let mut options = Summary::absent();
    options.mss = Some(1460);
    if stamps {
        options.timestamps = Some(Timestamps {
            value: 7,
            echo: syn.options.timestamps.map_or(0, |t| t.value),
        });
    }
    let syn_ack = Outgoing {
        source_port: 80,
        destination_port: 10000,
        sequence: 5000,
        acknowledgment: syn.fields.sequence.wrapping_add(1),
        flags: F_SYN | F_ACK,
        window: 4096,
        urgent: 0,
        options,
    };
    let header = segment::encode(&back, &syn_ack, &[]).expect("fits");
    let bytes = header.bytes[..header.len as usize].to_vec();
    let _ = host.take(&back, &bytes, Syns::Taken, 1);
    let (n, net) = crate::common::pull(&mut host, &mut out, 1).expect("an answer goes");
    segment::decode(&net, &out[..n])
        .expect("own segment decodes")
        .fields
        .flags
}

#[test]
fn syn_sent_on_ipv6_resets_exactly_when_mms_s_leaves_no_room() {
    for mtu in 68..=140u32 {
        for offer in [false, true] {
            for stamps in [false, true] {
                let flags = syn_sent_answer(mtu, offer, stamps);
                if no_room(V6, mtu, offer && stamps) {
                    assert_eq!(
                        flags & (F_RST | F_ACK | F_SYN),
                        F_RST,
                        "{mtu} {offer} {stamps}"
                    );
                } else {
                    assert_eq!(flags & (F_RST | F_SYN), 0, "{mtu} {offer} {stamps}");
                }
            }
        }
    }
}

//! A SYN-SENT row's reset to an unacceptable ACK carries Timestamps when
//! the segment it answers does, though the row offered none. On an IPv6
//! device of IP MTU 68 to 71, MMS_S (device MSS + 20, RFC 9293 section
//! 3.7.1) is 28 to 31 octets, so that reset (32 octets) is longer than
//! MMS_S. The SYN-SENT side of `rst_timestamps_small_device_mtu`.
//!
//! The IPv6 cases are outside RFC 8200 section 5 ("IPv6 requires that every
//! link in the Internet have an MTU of 1280 octets or greater"): a link below
//! 1280 octets turns IPv6 off (`Link::ipv6_disabled`), so in the stack no
//! IPv6 segment reaches TCP at these MTUs. The test keeps the out-of-RFC case
//! to document what TCP alone does there.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::{F_ACK, F_RST, F_SYN, Host, made_rows as made};
use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall};
use fictionet_layer_tcp::{State, Syns};
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Summary, Timestamps};

const LOCAL: u128 = 0xfe80 << 112 | 2;
const PEER: u128 = 0xfe80 << 112 | 1;

fn from_peer(seq: u32, ack: u32, flags: u8, options: Summary) -> Vec<u8> {
    let to_us = Network::V6 {
        source: PEER,
        destination: LOCAL,
    };
    let out = Outgoing {
        source_port: 80,
        destination_port: 5000,
        sequence: seq,
        acknowledgment: ack,
        flags,
        window: 4096,
        urgent: 0,
        options,
    };
    let header = segment::encode(&to_us, &out, &[]).expect("fits");
    header.bytes[..header.len as usize].to_vec()
}

#[test]
fn syn_sent_reset_with_timestamps_exceeds_mms_s_at_small_ipv6_mtu() {
    let ours = Network::V6 {
        source: LOCAL,
        destination: PEER,
    };
    let arriving = Network::V6 {
        source: PEER,
        destination: LOCAL,
    };
    for mtu in 68u32..=71 {
        let mut host: Host = made(1, 4096, 3);
        host.set_device_mtu(mtu);
        let (local_address, remote_address) = fictionet_layer_tcp::addresses_of(&ours);
        let answer = host.host_call(
            0,
            TcpHostCall::OpenActive {
                row: 0,
                local_address,
                local_port: 5000,
                remote_address,
                remote_port: 80,
            },
        );
        assert!(
            matches!(answer, TcpHostAnswer::Named(_)),
            "opens at mtu {mtu}"
        );
        let mut out = vec![0u8; 70000];
        let (n, net) = crate::common::pull(&mut host, &mut out, 0).expect("the SYN goes");
        let d = segment::decode(&net, &out[..n]).expect("own segment decodes");
        assert_eq!(
            d.fields.flags & (F_SYN | F_ACK),
            F_SYN,
            "a SYN at mtu {mtu}"
        );
        assert!(
            d.options.timestamps.is_none(),
            "no Timestamps offered at mtu {mtu}"
        );
        assert_eq!(host.rows[0].incarnation.state, State::SynSent);
        let iss = d.fields.sequence;
        // An ACK of ISS is not acceptable in SYN-SENT (RFC 9293 section
        // 3.10.7.3): it is answered by <SEQ=SEG.ACK><CTL=RST>.
        let mut stamped = Summary::absent();
        stamped.timestamps = Some(Timestamps { value: 5, echo: 0 });
        let ack = from_peer(100, iss, F_ACK, stamped);
        let _ = host.take_with_mtu(&arriving, &ack, Syns::Taken, false, 1, mtu);
        let (n, net) = crate::common::pull(&mut host, &mut out, 1).expect("the reset goes");
        let rst = segment::decode(&net, &out[..n]).expect("own segment decodes");
        assert_eq!(rst.fields.flags & F_RST, F_RST, "a reset at mtu {mtu}");
        assert_eq!(rst.fields.sequence, iss, "SEQ=SEG.ACK");
        assert!(
            rst.options.timestamps.is_some(),
            "the reset carries Timestamps"
        );
        let mms_s = fictionet_layer_tcp::device_mss(&ours, mtu) + 20;
        assert_eq!(n, 32, "a 32-octet reset");
        assert!((n as u64) > mms_s, "longer than MMS_S {mms_s} at mtu {mtu}");
    }
}

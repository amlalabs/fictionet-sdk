//! A connection row's reset carries Timestamps whenever the segment it
//! answers does (`seg_ts_present` in `take_general`), whether or not the
//! connection sent a timestamped segment. On an IPv6 device of IP MTU 68
//! to 71, MMS_S (device MSS + 20, RFC 9293 section 3.7.1) is 28 to 31
//! octets, so that reset (32 octets) is longer than MMS_S.
//!
//! The IPv6 cases are outside RFC 8200 section 5 ("IPv6 requires that every
//! link in the Internet have an MTU of 1280 octets or greater"): a link below
//! 1280 octets turns IPv6 off (`Link::ipv6_disabled`), so in the stack no
//! IPv6 segment reaches TCP at these MTUs. The test keeps the out-of-RFC case
//! to document what TCP alone does there.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::{F_ACK, F_RST, F_SYN, Host, Opens, made_rows as made};
use fictionet_layer_tcp::{Bound, State, Syns};
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Summary, Timestamps};

const V6: Network = Network::V6 {
    source: 0xfe80 << 112 | 1,
    destination: 0xfe80 << 112 | 2,
};

fn from_peer(seq: u32, ack: u32, flags: u8, options: Summary) -> Vec<u8> {
    let out = Outgoing {
        source_port: 10000,
        destination_port: 80,
        sequence: seq,
        acknowledgment: ack,
        flags,
        window: 4096,
        urgent: 0,
        options,
    };
    let header = segment::encode(&V6, &out, &[]).expect("fits");
    header.bytes[..header.len as usize].to_vec()
}

#[test]
fn syn_received_reset_with_timestamps_exceeds_mms_s_at_small_ipv6_mtu() {
    for mtu in 68u32..=71 {
        let mut host: Host = made(1, 4096, 3);
        host.set_device_mtu(mtu);
        host.listen(0, 80, Bound::Any).unwrap();
        host.rows[0].set_timestamps(false);
        let mut options = Summary::absent();
        options.mss = Some(1460);
        let irs = 100u32;
        let syn = from_peer(irs, 0, F_SYN, options);
        let _ = host.take_with_mtu(&V6, &syn, Syns::Taken, false, 0, mtu);
        let mut out = vec![0u8; 70000];
        let (n, net) = crate::common::pull(&mut host, &mut out, 0).expect("the SYN,ACK goes");
        let d = segment::decode(&net, &out[..n]).expect("own segment decodes");
        assert_eq!(d.fields.flags, F_SYN | F_ACK, "a SYN,ACK at mtu {mtu}");
        assert!(d.options.timestamps.is_none(), "no Timestamps sent");
        assert_eq!(host.rows[0].incarnation.state, State::SynReceived);
        let iss = d.fields.sequence;
        // An ACK of ISS is not acceptable in SYN-RECEIVED (RFC 9293
        // section 3.10.7.4): it is answered by <SEQ=SEG.ACK><CTL=RST>.
        let mut stamped = Summary::absent();
        stamped.timestamps = Some(Timestamps { value: 5, echo: 0 });
        let ack = from_peer(irs.wrapping_add(1), iss, F_ACK, stamped);
        let _ = host.take_with_mtu(&V6, &ack, Syns::Taken, false, 1, mtu);
        let (n, net) = crate::common::pull(&mut host, &mut out, 1).expect("the reset goes");
        let rst = segment::decode(&net, &out[..n]).expect("own segment decodes");
        assert_eq!(rst.fields.flags & F_RST, F_RST, "a reset at mtu {mtu}");
        assert!(
            rst.options.timestamps.is_some(),
            "the reset carries Timestamps"
        );
        let mms_s = fictionet_layer_tcp::device_mss(&V6, mtu) + 20;
        assert_eq!(n, 32, "a 32-octet reset");
        assert!((n as u64) > mms_s, "longer than MMS_S {mms_s} at mtu {mtu}");
    }
}

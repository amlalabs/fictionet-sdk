//! On a device of IP MTU 9000 a connection's send MSS is the peer's MSS
//! option up to the device MSS (RFC 9293 section 3.7.1), above the 1460 of
//! a 1500-octet device.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::{F_ACK, F_SYN, Host, Opens, made_rows as made};
use fictionet_layer_tcp::{Bound, State, Syns};
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Summary};

const V4: Network = Network::V4 {
    source: 0x0a00_0001,
    destination: 0x0a00_0002,
};

fn from_peer(seq: u32, ack: u32, flags: u8, options: Summary) -> Vec<u8> {
    let out = Outgoing {
        source_port: 10000,
        destination_port: 80,
        sequence: seq,
        acknowledgment: ack,
        flags,
        window: 65535,
        urgent: 0,
        options,
    };
    let header = segment::encode(&V4, &out, &[]).expect("fits");
    header.bytes[..header.len as usize].to_vec()
}

#[test]
fn established_send_mss_exceeds_1460_at_mtu_9000() {
    let mtu = 9000;
    let mut host: Host = made(1, 65536, 3);
    host.set_device_mtu(mtu);
    host.listen(0, 80, Bound::Any).unwrap();
    host.rows[0].set_timestamps(false);
    let mut options = Summary::absent();
    options.mss = Some(8960);
    let irs = 100u32;
    let _ = host.take_with_mtu(
        &V4,
        &from_peer(irs, 0, F_SYN, options),
        Syns::Taken,
        false,
        0,
        mtu,
    );
    let mut out = vec![0u8; 70000];
    let (n, net) = crate::common::pull(&mut host, &mut out, 0).expect("the SYN,ACK goes");
    let d = segment::decode(&net, &out[..n]).expect("own segment decodes");
    assert_eq!(d.fields.flags, F_SYN | F_ACK);
    let iss = d.fields.sequence;
    let ack = from_peer(
        irs.wrapping_add(1),
        iss.wrapping_add(1),
        F_ACK,
        Summary::absent(),
    );
    let _ = host.take_with_mtu(&V4, &ack, Syns::Taken, false, 1, mtu);
    assert_eq!(host.rows[0].incarnation.state, State::Established);
    assert_eq!(host.rows[0].incarnation.agreed.send_mss, 8960);
}

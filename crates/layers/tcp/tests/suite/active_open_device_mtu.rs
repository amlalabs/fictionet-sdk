//! An active OPEN through `host_call` offers the MSS of the device TCP is
//! on (`set_device_mtu`), as a passive open does: RFC 9293 section 3.7.1
//! (MUST-67) bounds the MSS it sends by MMS_R - 20, and below a device of
//! IP MTU `mtu` the IP layer receives datagrams of `mtu` octets.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::{Host, made_rows as made};
use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall};
use fictionet_proto_tcp::segment::{self, Network};

const A: u32 = 0x0a00_0001;
const B: u32 = 0x0a00_0002;

fn open_active(host: &mut Host, network: Network) -> TcpHostAnswer {
    let (local_address, remote_address) = fictionet_layer_tcp::addresses_of(&network);
    host.host_call(
        0,
        TcpHostCall::OpenActive {
            row: 0,
            local_address,
            local_port: 5000,
            remote_address,
            remote_port: 80,
        },
    )
}

fn syn_mss(host: &mut Host) -> Option<u16> {
    let mut out = vec![0u8; 70000];
    let (n, net) = crate::common::pull(host, &mut out, 0).expect("the SYN goes");
    let d = segment::decode(&net, &out[..n]).expect("own segment decodes");
    assert_eq!(d.fields.flags & 0x12, 0x02, "a SYN");
    d.options.mss
}

#[test]
fn an_active_open_offers_the_device_mss() {
    let v4 = Network::V4 {
        source: B,
        destination: A,
    };
    let v6 = Network::V6 {
        source: 0xfe80 << 112 | 2,
        destination: 0xfe80 << 112 | 1,
    };
    for (network, mtu, mss) in [
        (v4, 0u32, 1460u16),
        (v4, 576, 536),
        (v4, 1500, 1460),
        (v4, 9000, 8960),
        (v6, 0, 1220),
        (v6, 1280, 1220),
        (v6, 9000, 8940),
    ] {
        let mut host = made(2, 2048, 9);
        host.set_device_mtu(mtu);
        assert!(
            matches!(open_active(&mut host, network), TcpHostAnswer::Named(_)),
            "opens at mtu {mtu}"
        );
        assert_eq!(syn_mss(&mut host), Some(mss), "MSS at device MTU {mtu}");
    }
}

#[test]
fn an_active_open_on_a_device_with_no_room_is_refused() {
    let v4 = Network::V4 {
        source: B,
        destination: A,
    };
    let mut host = made(2, 2048, 9);
    host.set_device_mtu(40);
    assert!(matches!(
        open_active(&mut host, v4),
        TcpHostAnswer::Refused(_)
    ));
}

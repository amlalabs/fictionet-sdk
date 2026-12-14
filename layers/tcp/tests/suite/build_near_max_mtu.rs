//! On an IPv4 device of IP MTU 65535 the device MSS is 65495 (RFC 9293
//! section 3.7.1: MMS_S - 20 with MMS_S = 65535 - 20). A connection that
//! agreed Timestamps and SACK sends full-sized text while it holds SACK
//! blocks to report; each segment, header and options included, must stay
//! within the largest TCP segment IPv4 carries (65515 octets), so the text
//! shrinks by the options beyond the 12 of Timestamps (RFC 6691 section 2,
//! RFC 2018 section 3).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::{F_ACK, F_SYN, Host, Opens, made_rows as made, row_send};
use fictionet_layer_tcp::{Bound, State, Syns};
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Permitted, Summary, Timestamps};

const V4: Network = Network::V4 {
    source: 0x0a00_0001,
    destination: 0x0a00_0002,
};

fn from_peer(seq: u32, ack: u32, flags: u8, options: Summary, data: &[u8]) -> Vec<u8> {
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
    let header = segment::encode(&V4, &out, data).expect("fits");
    let mut bytes = header.bytes[..header.len as usize].to_vec();
    bytes.extend_from_slice(data);
    bytes
}

fn stamps(value: u32, echo: u32) -> Summary {
    let mut o = Summary::absent();
    o.timestamps = Some(Timestamps { value, echo });
    o
}

#[test]
fn full_text_with_sack_blocks_fits_the_largest_ipv4_segment() {
    let mtu = 65535;
    let mut host: Host = made(1, 1 << 20, 3);
    host.set_device_mtu(mtu);
    host.listen(0, 80, Bound::Any).unwrap();
    host.rows[0].set_timestamps(true);
    let mut syn = stamps(7, 0);
    syn.mss = Some(65535);
    syn.window_scale = Some(7);
    syn.sack_permitted = Permitted::Yes;
    let irs = 100u32;
    let _ = host.take_with_mtu(
        &V4,
        &from_peer(irs, 0, F_SYN, syn, &[]),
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
    let our_ts = d.options.timestamps.expect("Timestamps agreed").value;
    let ack = from_peer(irs + 1, iss.wrapping_add(1), F_ACK, stamps(8, our_ts), &[]);
    let _ = host.take_with_mtu(&V4, &ack, Syns::Taken, false, 1, mtu);
    assert_eq!(host.rows[0].incarnation.state, State::Established);
    let send_mss = host.rows[0].incarnation.agreed.send_mss;
    assert_eq!(
        send_mss,
        65495 - 12,
        "device MSS less the Timestamps option"
    );
    // Three runs past a hole at RCV.NXT: every ACK now carries SACK blocks.
    for k in 0..3u32 {
        let seq = irs + 1 + 1000 + k * 200;
        let seg = from_peer(
            seq,
            iss.wrapping_add(1),
            F_ACK,
            stamps(9 + k, our_ts),
            &[0x55; 100],
        );
        let _ = host.take_with_mtu(&V4, &seg, Syns::Taken, false, 2, mtu);
    }
    let text = vec![0xaa; 3 * 65536];
    let sent = row_send(&mut host, 0, &text).expect("SEND");
    assert!(
        sent >= 65536,
        "the send buffer takes more than a segment: {sent}"
    );
    let mut data_segments = 0;
    let mut seen = 0;
    while let Some((n, net)) = crate::common::pull(&mut host, &mut out, 3) {
        seen += 1;
        assert!(
            n <= 65515,
            "a segment of {n} octets exceeds the largest IPv4 TCP segment"
        );
        let d = segment::decode(&net, &out[..n]).expect("own segment decodes");
        if n > 4 * usize::from(d.fields.data_offset) {
            data_segments += 1;
            assert!(
                d.options.sack_len > 0,
                "the data segment reports the SACK blocks"
            );
        }
        if seen > 16 {
            break;
        }
    }
    assert!(
        data_segments > 0,
        "text goes out with SACK blocks to report"
    );
}

//! The smallest send MSS (`MIN_SEND_MSS`, 48): a peer's MSS option below it
//! is taken as 48, as Linux's `tcp_min_snd_mss` does; 48 and above are taken
//! as they are. The Timestamps option, when used, comes out of the 48 as out
//! of any send MSS. A path never comes that low: an IPv4 MTU reported below
//! 552 is taken as 552, as IP keeps the path (Linux
//! `net.ipv4.route.min_pmtu`).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::{A_TO_B, B_TO_A, F_ACK, F_SYN, Host, Opens, Opts, made_rows as made};
use fictionet_interface_datagrams::IcmpMessage;
use fictionet_layer_tcp::{Bound, Effect, Ends, MIN_SEND_MSS, State, Syns};
use fictionet_proto_tcp::segment::{self, Decoded, Outgoing, Summary, Timestamps};

fn bytes_of(out: &Outgoing, from_b: bool) -> Vec<u8> {
    let net = if from_b { B_TO_A } else { A_TO_B };
    let header = segment::encode(&net, out, &[]).expect("fits");
    header.bytes[..header.len as usize].to_vec()
}

/// The segments `h` sends at `now`, decoded, with their text lengths.
fn drain(h: &mut Host, now: u64) -> Vec<(Decoded, usize)> {
    let mut out = vec![0u8; 70000];
    let mut got = Vec::new();
    while let Some((n, net)) = crate::common::pull(h, &mut out, now) {
        let d = segment::decode(&net, &out[..n]).expect("own segment decodes");
        let text = n - (d.fields.data_offset as usize) * 4;
        got.push((d, text));
        if got.len() > 64 {
            break;
        }
    }
    got
}

/// A segment from B (port 80) to A (port 10000).
fn from_b(seq: u32, ack: u32, flags: u8, options: Summary) -> Outgoing {
    Outgoing {
        source_port: 80,
        destination_port: 10000,
        sequence: seq,
        acknowledgment: ack,
        flags,
        window: 65535,
        urgent: 0,
        options,
    }
}

/// A, active from port 10000 to B:80, Timestamps offered when `stamps`,
/// has sent its SYN at 0; answers A, its ISS and the SYN's TSval.
fn active(stamps: bool) -> (Host, u32, u32) {
    let mut a = made(1, 65536, 7);
    let ends = Ends {
        network: A_TO_B,
        local_port: 10000,
        remote_port: 80,
    };
    a.connect(0, ends, 0).unwrap();
    a.rows[0].set_timestamps(stamps);
    let got = drain(&mut a, 0);
    assert_eq!(got.len(), 1);
    assert_eq!(got[0].0.fields.flags & (F_SYN | F_ACK), F_SYN);
    let tsval = got[0].0.options.timestamps.map_or(0, |t| t.value);
    (a, got[0].0.fields.sequence, tsval)
}

/// A after B's SYN,ACK with the MSS option `mss` (Timestamps echoing A's
/// SYN when `stamps`).
fn opened_with_peer_mss(mss: u16, stamps: bool) -> Host {
    let (mut a, iss, tsval) = active(stamps);
    let mut options = Summary::absent();
    options.mss = Some(mss);
    if stamps {
        options.timestamps = Some(Timestamps {
            value: 1,
            echo: tsval,
        });
    }
    let syn_ack = from_b(5000, iss.wrapping_add(1), F_SYN | F_ACK, options);
    let _ = a.take(&B_TO_A, &bytes_of(&syn_ack, true), Syns::Taken, 0, 10, 0);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    a
}

#[test]
fn the_floor_is_48() {
    assert_eq!(MIN_SEND_MSS, 48);
}

/// A SYN,ACK with an MSS option of 0, 1, 20 or 47 leaves A a send MSS of
/// 48, and the congestion state's SMSS with it.
#[test]
fn syn_ack_mss_below_48_is_taken_as_48() {
    for mss in [0u16, 1, 20, 47] {
        let a = opened_with_peer_mss(mss, false);
        let row = &a.rows[0].incarnation;
        assert_eq!(row.agreed.send_mss, 48, "peer MSS {mss}");
        assert_eq!(row.congestion.mss, 48, "peer MSS {mss}");
    }
}

/// An MSS option of 48 or more is taken as it is.
#[test]
fn syn_ack_mss_48_and_above_is_kept() {
    for mss in [48u16, 49, 100, 536, 1460] {
        let a = opened_with_peer_mss(mss, false);
        assert_eq!(a.rows[0].incarnation.agreed.send_mss, u64::from(mss));
    }
}

/// With Timestamps used every segment carries their twelve octets, which
/// come out of the floor's 48 (RFC 7323 section 3.2), as Linux takes them
/// out of `tcp_min_snd_mss`.
#[test]
fn syn_ack_mss_below_48_with_timestamps_leaves_36_octets_of_text() {
    for mss in [0u16, 1, 12, 47] {
        let a = opened_with_peer_mss(mss, true);
        assert_eq!(
            a.rows[0].incarnation.agreed.send_mss,
            48 - 12,
            "peer MSS {mss}"
        );
    }
    let a = opened_with_peer_mss(60, true);
    assert_eq!(a.rows[0].incarnation.agreed.send_mss, 60 - 12);
}

/// A SYN without ACK in SYN-SENT (simultaneous open) with MSS 1 is taken
/// as any other SYN, the send MSS 48.
#[test]
fn simultaneous_syn_mss_below_48_is_taken_as_48() {
    for mss in [0u16, 1, 47] {
        let (mut a, _, _) = active(false);
        let mut options = Summary::absent();
        options.mss = Some(mss);
        let syn = from_b(5000, 0, F_SYN, options);
        let _ = a.take(&B_TO_A, &bytes_of(&syn, true), Syns::Taken, 0, 10, 0);
        assert_eq!(a.rows[0].incarnation.state, State::SynReceived);
        assert_eq!(a.rows[0].incarnation.agreed.send_mss, 48, "peer MSS {mss}");
    }
}

/// A listener takes a SYN with an MSS option below 48 as 48, and one of
/// 48 or more as it is.
#[test]
fn listener_takes_syn_mss_below_48_as_48() {
    for (mss, want) in [
        (0u16, 48u64),
        (1, 48),
        (20, 48),
        (47, 48),
        (48, 48),
        (100, 100),
    ] {
        let mut b = made(1, 65536, 9);
        b.listen(0, 80, Bound::Any).unwrap();
        let mut options = Summary::absent();
        options.mss = Some(mss);
        let syn = Outgoing {
            source_port: 10000,
            destination_port: 80,
            sequence: 7000,
            acknowledgment: 0,
            flags: F_SYN,
            window: 65535,
            urgent: 0,
            options,
        };
        let _ = b.take(&A_TO_B, &bytes_of(&syn, false), Syns::Taken, 0, 0, 0);
        assert_eq!(
            b.rows[0].incarnation.state,
            State::SynReceived,
            "peer MSS {mss}"
        );
        assert_eq!(
            b.rows[0].incarnation.agreed.send_mss, want,
            "peer MSS {mss}"
        );
        let got = drain(&mut b, 0);
        assert_eq!(got.len(), 1, "a SYN,ACK, no reset");
        assert_eq!(got[0].0.fields.flags & (F_SYN | F_ACK), F_SYN | F_ACK);
    }
}

/// A peer's MSS option of 1 does not make A send one-octet segments: the
/// initial window of four segments goes out as four of 48 octets.
#[test]
fn peer_mss_one_sends_segments_of_48_octets() {
    let mut a = opened_with_peer_mss(1, false);
    let _ = drain(&mut a, 10);
    crate::common::row_send(&mut a, 0, &[7; 1000]).unwrap();
    let got = drain(&mut a, 11);
    let texts: Vec<usize> = got.iter().map(|(_, t)| *t).filter(|&t| t > 0).collect();
    assert_eq!(texts, vec![48; 4]);
}

fn too_big_v4(mtu: u16) -> IcmpMessage {
    let [hi, lo] = mtu.to_be_bytes();
    IcmpMessage {
        kind: 3,
        code: 4,
        rest: [0, 0, hi, lo],
    }
}

/// An ESTABLISHED pair with Timestamps when `ts`, A with a full-sized
/// segment on the wire; answers A and that segment's sequence number.
fn sending(ts: bool) -> (Host, u32) {
    let (mut a, _b) = crate::common::pair(Opts { ts, ..Opts::PLAIN }, 11);
    crate::common::row_send(&mut a, 0, &[5; 1460]).unwrap();
    let mut out = vec![0u8; 1600];
    let (n, _) = crate::common::pull(&mut a, &mut out, 2).unwrap();
    assert!(n > 500);
    (a, crate::common::seq_of(&out[..n]))
}

/// A Fragmentation Needed reporting an IPv4 MTU below 552 leaves a send
/// MSS of 512, as IP keeps the path at 552 and sends on it without DF
/// (Linux `net.ipv4.route.min_pmtu`): the IPv4 minimum MTU of 68 (RFC 791
/// section 3.2) would leave 28. IPv6's minimum link MTU of 1280 (RFC 8200
/// section 5) leaves 1220, above it. From 552 up the path is taken as it is.
#[test]
fn fragmentation_needed_below_mtu_552_leaves_send_mss_512() {
    for (mtu, want) in [
        (68u16, 512u64),
        (88, 512),
        (551, 512),
        (552, 512),
        (553, 513),
        (576, 536),
    ] {
        let (mut a, seq) = sending(false);
        assert_eq!(
            crate::common::icmp_error(&mut a, 0, too_big_v4(mtu), seq),
            Effect::Kept
        );
        assert_eq!(a.rows[0].incarnation.agreed.send_mss, want, "MTU {mtu}");
        assert_eq!(a.rows[0].incarnation.congestion.mss, want, "MTU {mtu}");
    }
}

/// With Timestamps the twelve octets come out of the 512.
#[test]
fn fragmentation_needed_at_mtu_68_with_timestamps_leaves_500() {
    let (mut a, seq) = sending(true);
    let _ = crate::common::icmp_error(&mut a, 0, too_big_v4(68), seq);
    assert_eq!(a.rows[0].incarnation.agreed.send_mss, 512 - 12);
}

/// IP refusing a segment as larger than a 68-octet path leaves the same
/// send MSS of 512.
#[test]
fn ip_refusing_at_mtu_68_leaves_send_mss_512() {
    let (mut a, _b) = crate::common::pair(Opts::PLAIN, 13);
    crate::common::row_send(&mut a, 0, &[5; 1460]).unwrap();
    let (len, _) = crate::common::prepare(&mut a, 2).unwrap();
    assert_eq!(len, 20 + 1460);
    a.too_large_chosen(2, crate::icmp::Limit::PathMtu(68));
    assert_eq!(a.rows[0].incarnation.agreed.send_mss, 512);
}

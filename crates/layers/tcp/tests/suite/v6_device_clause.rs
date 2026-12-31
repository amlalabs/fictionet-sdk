//! `RowMatchesInc.v6_device`: a row with a four-tuple on IPv6 runs on a device
//! of IP MTU 0 or at least 1280 octets (RFC 8200 section 5), when IPv6
//! datagrams arrive and IPv6 active OPENs are made only on such a device
//! (`tcpArrivalEvidence`, `tcpAdmits`). Checked on every row after every step
//! of a passive, an active and a crossing handshake and their teardown on
//! IPv4 and IPv6 at small and large device MTUs, the IPv6 inputs only where
//! RFC 8200 allows them. Without that condition the clause fails: an IPv6 SYN
//! taken at device MTU 576 seats an IPv6 row.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::{F_ACK, F_FIN, F_SYN, Host, Opens, made_rows as made};
use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall};
use fictionet_layer_tcp::{Bound, State, Syns};
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Summary};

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

const fn carries_v6(mtu: u32) -> bool {
    mtu == 0 || mtu >= 1280
}

/// Whether some row has a four-tuple on IPv6 at a device that does not carry IPv6.
fn broken(host: &Host, mtu: u32) -> bool {
    host.rows.iter().any(|row| {
        let inc = &row.incarnation;
        !matches!(inc.state, State::Closed | State::Listen)
            && matches!(inc.ends.network, Network::V6 { .. })
            && !carries_v6(mtu)
    })
}

/// The clause on every row; `v6_rows` counts the IPv6 rows seen.
fn check(host: &Host, mtu: u32, what: &str, v6_rows: &mut usize) {
    for row in &host.rows {
        let inc = &row.incarnation;
        if !matches!(inc.state, State::Closed | State::Listen)
            && matches!(inc.ends.network, Network::V6 { .. })
        {
            *v6_rows += 1;
        }
    }
    assert!(
        !broken(host, mtu),
        "an IPv6 row at device MTU {mtu}: {what}"
    );
}

fn bytes(network: Network, out: Outgoing) -> Vec<u8> {
    let header = segment::encode(&network, &out, &[]).expect("fits");
    header.bytes[..header.len as usize].to_vec()
}

fn seg(sport: u16, dport: u16, seq: u32, ack: u32, flags: u8) -> Outgoing {
    let mut options = Summary::absent();
    if flags & F_SYN != 0 {
        options.mss = Some(536);
    }
    Outgoing {
        source_port: sport,
        destination_port: dport,
        sequence: seq,
        acknowledgment: ack,
        flags,
        window: 4096,
        urgent: 0,
        options,
    }
}

fn drain(host: &mut Host, now: u64) -> Option<segment::Decoded> {
    let mut out = vec![0u8; 70000];
    let (n, net) = crate::common::pull(host, &mut out, now)?;
    Some(segment::decode(&net, &out[..n]).expect("own segment decodes"))
}

/// A listener takes a SYN, the ACK of its SYN,ACK, then a FIN.
fn passive(network: Network, mtu: u32, v6_rows: &mut usize) {
    let what = format!("passive {network:?} {mtu}");
    let mut host: Host = made(2, 4096, 3);
    host.set_device_mtu(mtu);
    host.listen(0, 80, Bound::Any).unwrap();
    let peer = back(network);
    let _ = host.take(
        &peer,
        &bytes(peer, seg(10000, 80, 100, 0, F_SYN)),
        Syns::Taken,
        0,
        0,
        mtu,
    );
    check(&host, mtu, &what, v6_rows);
    let Some(d) = drain(&mut host, 0) else { return };
    check(&host, mtu, &what, v6_rows);
    let ours = d.fields.sequence.wrapping_add(1);
    let _ = host.take(
        &peer,
        &bytes(peer, seg(10000, 80, 101, ours, F_ACK)),
        Syns::Taken,
        0,
        1,
        0,
    );
    check(&host, mtu, &what, v6_rows);
    let _ = host.take(
        &peer,
        &bytes(peer, seg(10000, 80, 101, ours, F_ACK | F_FIN)),
        Syns::Taken,
        0,
        2,
        0,
    );
    check(&host, mtu, &what, v6_rows);
    while drain(&mut host, 3).is_some() {
        check(&host, mtu, &what, v6_rows);
    }
}

/// An active OPEN, then the peer's SYN,ACK or a crossing SYN.
fn active(network: Network, mtu: u32, crossing: bool, v6_rows: &mut usize) {
    let what = format!("active {network:?} {mtu} {crossing}");
    let mut host: Host = made(2, 4096, 3);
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
    check(&host, mtu, &what, v6_rows);
    if !matches!(opened, TcpHostAnswer::Named(_)) {
        return;
    }
    let Some(syn) = drain(&mut host, 0) else {
        return;
    };
    check(&host, mtu, &what, v6_rows);
    let peer = back(network);
    let (ack, flags) = if crossing {
        (0, F_SYN)
    } else {
        (syn.fields.sequence.wrapping_add(1), F_SYN | F_ACK)
    };
    let _ = host.take(
        &peer,
        &bytes(peer, seg(80, 10000, 5000, ack, flags)),
        Syns::Taken,
        0,
        1,
        0,
    );
    check(&host, mtu, &what, v6_rows);
    while drain(&mut host, 2).is_some() {
        check(&host, mtu, &what, v6_rows);
    }
}

#[test]
fn ipv6_rows_only_on_a_device_that_carries_ipv6() {
    let mut v6_rows = 0;
    let mut mtus: Vec<u32> = (68..=100).collect();
    mtus.extend([0, 576, 1279, 1280, 1500, 9000, 65535]);
    for network in [V4, V6] {
        for &mtu in &mtus {
            // RFC 8200 section 5: IPv6 only on a link of MTU at least 1280.
            if matches!(network, Network::V6 { .. }) && !carries_v6(mtu) {
                continue;
            }
            passive(network, mtu, &mut v6_rows);
            active(network, mtu, false, &mut v6_rows);
            active(network, mtu, true, &mut v6_rows);
        }
    }
    assert!(v6_rows > 0);
}

#[test]
fn an_ipv6_syn_below_1280_seats_an_ipv6_row() {
    let mtu = 576;
    let mut host: Host = made(1, 4096, 3);
    host.set_device_mtu(mtu);
    host.listen(0, 80, Bound::Any).unwrap();
    let peer = back(V6);
    let _ = host.take(
        &peer,
        &bytes(peer, seg(10000, 80, 100, 0, F_SYN)),
        Syns::Taken,
        0,
        0,
        mtu,
    );
    assert!(
        broken(&host, mtu),
        "the SYN at device MTU 576 seats no IPv6 row"
    );
}

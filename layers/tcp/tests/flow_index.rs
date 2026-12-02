//! The host finds an arriving segment's row through its flow index: the
//! connection with the segment's ends first, wherever its row sits, then a
//! row in LISTEN on the port. These tests drive two hosts against each
//! other and check where each segment lands: among many rows sharing flow
//! chains, beside listeners at earlier and later places, through TIME-WAIT
//! and rows closed at the arrival, through T1's accept slots and SYN
//! cookies, and with rows opened where the host did not see it. After each
//! step every synchronizing or synchronized row must be in its chain.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_layer_tcp::{
    Arenas, Bound, Config, Conn, Ends, FLOW_END, MSL_MS, Memory, NO_RESET, Owed, RESETS, Run,
    State, Syns, Tcp, flow_of, layout, runs_for,
};
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Summary};

struct Heap;

impl Memory for Heap {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Listeners = [fictionet_layer_tcp::Listener; fictionet_layer_tcp::LISTENERS];
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = Vec<Owed>;
}

type Host = Tcp<Heap>;

fn closed_row(need: &fictionet_layer_tcp::Layout) -> Conn<Vec<u8>, Vec<Run>> {
    Conn::closed(
        vec![0; need.receive_bytes],
        vec![0; need.send_bytes],
        vec![Run::EMPTY; need.early],
        vec![Run::EMPTY; need.runs],
    )
}

fn config(connections: usize) -> Config {
    Config {
        connections,
        receive_bytes: 8192,
        send_bytes: 8192,
        runs: runs_for(8192),
        early_runs: fictionet_layer_tcp::EARLY_RUNS,
        resets: RESETS,
    }
}

fn made(connections: usize, seed: u32) -> Host {
    let config = config(connections);
    let need = layout(&config);
    let rows = (0..need.rows).map(|_| closed_row(&need)).collect();
    let arenas = Arenas {
        rows,
        owed: vec![NO_RESET; need.owed],
    };
    let mut key = [0; 32];
    key[..4].copy_from_slice(&seed.to_le_bytes());
    Tcp::new(&config, arenas, key).expect("the arenas fit the layout")
}

const A: u32 = 0x0a00_0001;
const B: u32 = 0x0a00_0002;
const A_TO_B: Network = Network::V4 {
    source: A,
    destination: B,
};
const B_TO_A: Network = Network::V4 {
    source: B,
    destination: A,
};

const F_RST: u8 = 0x04;
const F_ACK: u8 = 0x10;

fn ends_to_b(port: u16) -> Ends {
    Ends {
        network: A_TO_B,
        local_port: port,
        remote_port: 80,
    }
}

/// Every row that is synchronizing or synchronized is in the flow chain
/// of its ends, and every chain runs up by place.
fn index_holds(h: &Host, who: &str) {
    for chain in 0..h.flows.len() {
        let mut at = h.flows[chain];
        while at != FLOW_END {
            let next = h.rows[at as usize].flow_next;
            assert!(next > at, "{who}: chain {chain} runs up by place");
            at = next;
        }
    }
    for (place, row) in h.rows.iter().enumerate() {
        if matches!(row.incarnation.state, State::Closed | State::Listen) {
            continue;
        }
        let ends = &row.incarnation.ends;
        let mut at = h.flows[flow_of(ends.local_port, ends.remote_port)];
        while at != FLOW_END && at as usize != place {
            at = h.rows[at as usize].flow_next;
        }
        assert_eq!(
            at as usize, place,
            "{who}: row {place} ({:?}) is in its chain",
            row.incarnation.state
        );
    }
}

/// Moves every segment each way until both hosts are quiet.
fn settle(a: &mut Host, b: &mut Host, now: u64) {
    let mut out = vec![0u8; 70000];
    for _ in 0..1000 {
        let mut moved = false;
        while let Some((n, _)) = a.pull(&mut out, now) {
            let _ = b.take(&A_TO_B, &out[..n], Syns::Taken, now);
            moved = true;
        }
        while let Some((n, _)) = b.pull(&mut out, now) {
            let _ = a.take(&B_TO_A, &out[..n], Syns::Taken, now);
            moved = true;
        }
        if !moved {
            index_holds(a, "A");
            index_holds(b, "B");
            return;
        }
    }
    panic!("the hosts never went quiet");
}

/// The place of B's row holding the connection from A's `port`.
fn b_row_of(b: &Host, port: u16) -> usize {
    b.rows
        .iter()
        .position(|r| {
            !matches!(r.incarnation.state, State::Closed | State::Listen)
                && r.incarnation.ends.remote_port == port
        })
        .unwrap_or_else(|| panic!("B holds the connection from {port}"))
}

/// A's row `row` sends `len` octets; exactly B's row `to` takes them.
fn sends_to(a: &mut Host, b: &mut Host, row: usize, len: usize, to: usize, now: u64) {
    let before: Vec<usize> = b.rows.iter().map(|r| r.recv_buffer.len).collect();
    assert_eq!(a.rows[row].send(&vec![7; len]).unwrap(), len);
    settle(a, b, now);
    for (place, r) in b.rows.iter().enumerate() {
        let want = before[place] + if place == to { len } else { 0 };
        assert_eq!(
            r.recv_buffer.len, want,
            "B's row {place} after A's row {row} sent {len} octets for row {to}"
        );
    }
}

/// `count` source ports above 2000 whose connections to B's port 80 share
/// B's flow chains `share` at a time.
fn ports_sharing_chains(count: usize, share: usize) -> Vec<u16> {
    let mut by_chain: Vec<Vec<u16>> = vec![Vec::new(); 256];
    for port in 2000..60000u16 {
        by_chain[flow_of(80, port)].push(port);
    }
    let mut ports = Vec::new();
    let mut chain = 0;
    while ports.len() < count {
        ports.extend(by_chain[chain].iter().take(share));
        chain += 1;
    }
    ports.truncate(count);
    ports
}

/// 48 connections, four to each of B's flow chains, opened in an order
/// that files rows out of place order; then each sends, in another order,
/// and only its own row on B takes the text.
#[test]
fn each_segment_reaches_its_row_among_rows_sharing_chains() {
    let n = 48;
    let mut a = made(n, 7);
    let mut b = made(n, 9);
    for row in 0..n {
        b.listen(row, 80, Bound::Any).unwrap();
    }
    let ports = ports_sharing_chains(n, 4);
    for i in (0..n).rev() {
        a.connect(i, ends_to_b(ports[i]), 10).unwrap();
        settle(&mut a, &mut b, 10);
    }
    let rows: Vec<usize> = ports.iter().map(|&p| b_row_of(&b, p)).collect();
    for step in 0..n {
        let i = (step * 17) % n;
        sends_to(&mut a, &mut b, i, 5 + i, rows[i], 20 + step as u64);
    }
}

/// B's connection from A's port 1000 sits at place 1 beside listeners at
/// places 0 and 2 on the same port: its segments reach it, not a
/// listener; a SYN from a new port reaches the first listener by place.
#[test]
fn the_connection_comes_before_listeners_at_earlier_and_later_places() {
    let mut a = made(2, 7);
    let mut b = made(3, 9);
    b.listen(1, 80, Bound::Any).unwrap();
    a.connect(0, ends_to_b(1000), 10).unwrap();
    settle(&mut a, &mut b, 10);
    assert_eq!(b_row_of(&b, 1000), 1);
    b.listen(0, 80, Bound::Any).unwrap();
    b.listen(2, 80, Bound::Any).unwrap();
    sends_to(&mut a, &mut b, 0, 100, 1, 20);
    a.connect(1, ends_to_b(1001), 30).unwrap();
    settle(&mut a, &mut b, 30);
    assert_eq!(b_row_of(&b, 1001), 0, "the first listener by place");
    assert_eq!(b.rows[2].incarnation.state, State::Listen);
    sends_to(&mut a, &mut b, 1, 50, 0, 40);
    sends_to(&mut a, &mut b, 0, 60, 1, 50);
}

/// B's row in TIME-WAIT for A's port 1000; A opens the same ends again: the
/// SYN goes to the listener (the TIME-WAIT record ends), and the new
/// connection's segments reach the listener's row, whether it lies before
/// or after the old one.
fn time_wait_then_reopened(listener: usize, old: usize) {
    let mut a = made(1, 7);
    let mut b = made(2, 9);
    b.listen(old, 80, Bound::Any).unwrap();
    a.connect(0, ends_to_b(1000), 10).unwrap();
    settle(&mut a, &mut b, 10);
    assert_eq!(b_row_of(&b, 1000), old);
    b.listen(listener, 80, Bound::Any).unwrap();
    b.rows[old].close().unwrap();
    settle(&mut a, &mut b, 20);
    a.rows[0].close().unwrap();
    settle(&mut a, &mut b, 30);
    assert_eq!(b.rows[old].incarnation.state, State::TimeWait);
    assert_eq!(a.rows[0].incarnation.state, State::Closed);
    a.connect(0, ends_to_b(1000), 40_000).unwrap();
    settle(&mut a, &mut b, 40_000);
    assert_eq!(b.rows[old].incarnation.state, State::Closed);
    assert_eq!(b.rows[listener].incarnation.state, State::Established);
    sends_to(&mut a, &mut b, 0, 77, listener, 40_010);
}

#[test]
fn a_reopened_time_wait_connection_reaches_a_later_listener() {
    time_wait_then_reopened(1, 0);
}

#[test]
fn a_reopened_time_wait_connection_reaches_an_earlier_listener() {
    time_wait_then_reopened(0, 1);
}

/// B's TIME-WAIT row's timer has run out when the next SYN with its ends
/// arrives: the row closes at the arrival, and the SYN goes on to the
/// listener; a plain ACK for those ends after that gets a reset.
#[test]
fn a_row_closed_at_the_arrival_hands_the_segment_on() {
    let mut a = made(1, 7);
    let mut b = made(2, 9);
    b.listen(0, 80, Bound::Any).unwrap();
    a.connect(0, ends_to_b(1000), 10).unwrap();
    settle(&mut a, &mut b, 10);
    b.listen(1, 80, Bound::Any).unwrap();
    b.rows[0].close().unwrap();
    settle(&mut a, &mut b, 20);
    a.rows[0].close().unwrap();
    settle(&mut a, &mut b, 30);
    assert_eq!(b.rows[0].incarnation.state, State::TimeWait);
    let late = 30 + 2 * MSL_MS + 1_000;
    a.connect(0, ends_to_b(1000), late).unwrap();
    settle(&mut a, &mut b, late);
    assert_eq!(b.rows[0].incarnation.state, State::Closed);
    assert_eq!(b_row_of(&b, 1000), 1);
    sends_to(&mut a, &mut b, 0, 33, 1, late + 10);
    // A stray ACK for ends no row holds: a reset, and no row changes.
    let stray = Outgoing {
        source_port: 1001,
        destination_port: 80,
        sequence: 1,
        acknowledgment: 1,
        flags: F_ACK,
        window: 1000,
        urgent: 0,
        options: Summary::absent(),
    };
    let header = segment::encode(&A_TO_B, &stray, &[]).unwrap();
    let got = b.take(
        &A_TO_B,
        &header.bytes[..header.len as usize],
        Syns::Taken,
        late + 20,
    );
    assert!(
        matches!(got, fictionet_layer_tcp::Arrived::Closed),
        "{got:?}"
    );
    let mut out = vec![0u8; 2000];
    let (n, net) = b.pull(&mut out, late + 20).expect("a reset");
    let d = segment::decode(&net, &out[..n]).unwrap();
    assert_eq!(d.fields.flags & F_RST, F_RST);
    index_holds(&b, "B");
}

/// T1: B's listener on port 80 has two accept slots; both hold half-open
/// handshakes, so a third SYN gets a cookie; its ACK opens the connection
/// in the oldest half-open row, and that peer's text reaches the row. The
/// two completed connections' text reaches theirs.
#[test]
fn accept_slots_and_a_cookie_connection_reach_their_rows() {
    let mut b = made(3, 9);
    b.set_cookie_key(fictionet_core::CookieKey::new([3; 32]));
    b.listen(0, 80, Bound::Any).unwrap();
    b.listen(1, 80, Bound::Any).unwrap();
    let mut a = made(3, 7);
    // Two SYNs whose handshakes B does not see complete: A's rows 0 and
    // 1 send them, and B's SYN,ACKs are lost.
    let mut out = vec![0u8; 70000];
    for row in 0..2 {
        a.connect(row, ends_to_b(1000 + row as u16), 10).unwrap();
        while let Some((n, _)) = a.pull(&mut out, 10) {
            let _ = b.take(&A_TO_B, &out[..n], Syns::Taken, 10);
        }
        while b.pull(&mut out, 10).is_some() {}
    }
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
    assert_eq!(b.rows[1].incarnation.state, State::SynReceived);
    index_holds(&b, "B");
    // The third: a cookie, then the oldest half-open row (row 0) takes it.
    a.connect(2, ends_to_b(1002), 20).unwrap();
    settle(&mut a, &mut b, 20);
    assert_eq!(a.rows[2].incarnation.state, State::Established);
    assert_eq!(b_row_of(&b, 1002), 0);
    sends_to(&mut a, &mut b, 2, 40, 0, 30);
    // A's rows 0 and 1 send their SYNs again. Row 0's ends have no row
    // on B now, so it gets a cookie too, and its ACK takes B's oldest
    // half-open row, row 1, from the handshake with port 1001.
    settle(&mut a, &mut b, 3_000);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert_eq!(a.rows[1].incarnation.state, State::Closed);
    assert_eq!(b_row_of(&b, 1000), 1);
    sends_to(&mut a, &mut b, 0, 41, 1, 3_010);
    sends_to(&mut a, &mut b, 2, 42, 0, 3_020);
}

/// A's rows opened directly, not through the host, and a row replaced
/// whole in the middle of a chain: segments still reach every row, and
/// the index is whole again after them.
#[test]
fn rows_changed_where_the_host_did_not_see_them() {
    let n = 12;
    let mut a = made(n, 7);
    let mut b = made(n, 9);
    for row in 0..n {
        b.listen(row, 80, Bound::Any).unwrap();
    }
    // A's ports share A's chains: flow_of(port, 80) the same for four.
    let mut by_chain: Vec<Vec<u16>> = vec![Vec::new(); 256];
    for port in 2000..60000u16 {
        by_chain[flow_of(port, 80)].push(port);
    }
    let ports: Vec<u16> = (0..n).map(|i| by_chain[i / 4][i % 4]).collect();
    for (i, &port) in ports.iter().enumerate() {
        if i % 3 == 0 {
            a.rows[i].open_active(ends_to_b(port), 10).unwrap();
        } else {
            a.connect(i, ends_to_b(port), 10).unwrap();
        }
    }
    settle(&mut a, &mut b, 10);
    for i in 0..n {
        assert_eq!(a.rows[i].incarnation.state, State::Established, "A row {i}");
    }
    // Row 4 (second of its chain) replaced whole: its chain's later rows
    // are cut off until a lookup misses and the index is built again.
    let need = layout(&config(n));
    a.rows[4] = closed_row(&need);
    for i in [5usize, 6, 7, 0, 9] {
        let to = b_row_of(&b, ports[i]);
        assert_eq!(b.rows[to].send(&[1; 9]).unwrap(), 9);
        settle(&mut a, &mut b, 20 + i as u64);
        assert_eq!(a.rows[i].recv_buffer.len, 9, "A's row {i} took B's text");
        a.rows[i].receive_read(9).unwrap();
    }
}

//! Boundary runs for the first SYN of a row (`RowMatchesInc.snd_sync` after the emit):
//! a peer SYN taken by a SYN-SENT row whose own SYN has not left yet.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_layer_tcp::{
    Arenas, CYCLE, Config, Conn, Ends, Memory, NO_RESET, Owed, RESETS, Run, SYN, State, Syns, Tcp,
    layout,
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

const A_IP: u32 = 0x0a00_0001;
const B_IP: u32 = 0x0a00_0002;

fn make_host(rows: usize, resets: usize, seed: u32) -> Host {
    let config = Config {
        connections: rows,
        receive_bytes: 1024,
        send_bytes: 1024,
        runs: 8,
        resets,
        early_runs: fictionet_layer_tcp::EARLY_RUNS,
    };
    let need = layout(&config);
    let rows_vec = (0..need.rows)
        .map(|_| {
            Conn::closed(
                vec![0; need.receive_bytes],
                vec![0; need.send_bytes],
                vec![Run::EMPTY; need.early],
                vec![Run::EMPTY; need.runs],
            )
        })
        .collect();
    let mut key = [0u8; 32];
    key[..4].copy_from_slice(&seed.to_le_bytes());
    Tcp::new(
        &config,
        Arenas {
            rows: rows_vec,
            owed: vec![NO_RESET; need.owed],
        },
        key,
    )
    .expect("arenas fit layout")
}

/// SYN-SENT, our SYN not pulled yet (SND.MAX = ISS), then the peer's SYN (no ACK) is taken:
/// does the row move to SYN-RECEIVED with SND.MAX = ISS and MAX.SND.WND = the SYN's window?
#[test]
fn peer_syn_before_our_first_syn_leaves() {
    let mut a = make_host(1, RESETS, 7);
    a.connect(
        0,
        Ends {
            network: Network::V4 {
                source: A_IP,
                destination: B_IP,
            },
            local_port: 19026,
            remote_port: 80,
        },
        100,
    )
    .expect("connect");
    let row = &a.rows[0].incarnation;
    assert_eq!(row.state, State::SynSent);
    assert_eq!(row.send.max, row.send.iss, "our SYN is not sent yet");
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let peer_syn_out = Outgoing {
        source_port: 80,
        destination_port: 19026,
        sequence: 7000,
        acknowledgment: 0,
        flags: SYN,
        window: 4096,
        urgent: 0,
        options: Summary::absent(),
    };
    let hlen = segment::header_len(&peer_net, &peer_syn_out, 0, 0).expect("header fits");
    let mut peer_syn = vec![0u8; hlen];
    assert!(segment::write(
        &peer_net,
        &peer_syn_out,
        &[],
        hlen,
        &mut peer_syn
    ));
    let _ = a.take(&peer_net, &peer_syn, Syns::Taken, 110);
    let row = &a.rows[0].incarnation;
    eprintln!(
        "after take: state {:?} iss {} max {} max_window {} recv.irs {}",
        row.state, row.send.iss, row.send.max, row.send.max_window, row.recv.irs
    );
    assert_eq!(row.state, State::SynReceived);
    assert_eq!(row.send.max, row.send.iss, "still nothing of ours sent");
    assert_eq!(row.recv.irs, CYCLE + 7000);
    let max_window = row.send.max_window;
    let mut buf = [0u8; 256];
    let sent = a.pull(&mut buf, 110).expect("SYN,ACK");
    let row = &a.rows[0].incarnation;
    eprintln!(
        "after pull: len {} state {:?} iss {} max {} max_window {}",
        sent.0, row.state, row.send.iss, row.send.max, row.send.max_window
    );
    assert_eq!(
        row.send.max,
        row.send.iss + 1,
        "the SYN,ACK is our first SYN"
    );
    assert_eq!(
        max_window, 4096,
        "MAX.SND.WND carries the peer SYN's window before our first SYN"
    );
}

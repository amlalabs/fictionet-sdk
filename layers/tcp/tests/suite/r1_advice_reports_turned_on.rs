//! Two hosts joined back to back: the handshake, text both ways, its
//! acknowledgments, and the close.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::FireTimers;
use crate::common::Opens;
use crate::common::row_send_written;
use fictionet_layer_tcp::{
    Arenas, Config, Conn, Ends, Memory, NO_RESET, Owed, RESETS, Run, Syns, Tcp, layout, runs_for,
};
use fictionet_proto_tcp::segment::Network;

/// A host's arenas in vectors, sized once when it is made.
struct Heap;

impl Memory for Heap {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = Vec<Owed>;
}

type Host = Tcp<Heap>;

/// A host of `connections` rows of `receive_bytes` and `send_bytes`, its
/// run tables as large as its buffers can need, its arenas made as `layout`
/// says.
fn made(connections: usize, receive_bytes: usize, send_bytes: usize, seed: u32) -> Host {
    let runs = runs_for(receive_bytes.max(send_bytes));
    made_with_runs(connections, receive_bytes, send_bytes, runs, seed)
}

/// A host of `connections` rows of `receive_bytes` and `send_bytes`, each
/// run table of `runs` places, its arenas made as `layout` says.
fn made_with_runs(
    connections: usize,
    receive_bytes: usize,
    send_bytes: usize,
    runs: usize,
    seed: u32,
) -> Host {
    let config = Config {
        connections,
        receive_bytes,
        send_bytes,
        runs,
        early_runs: runs,
        resets: RESETS,
    };
    let need = layout(&config);
    let rows = (0..need.rows)
        .map(|_| {
            Conn::closed(
                vec![0; need.receive_bytes],
                vec![0; need.send_bytes],
                vec![Run::EMPTY; need.early],
                vec![Run::EMPTY; need.runs],
            )
        })
        .collect();
    let arenas = Arenas {
        rows,
        owed: vec![NO_RESET; need.owed],
    };
    Tcp::new(&config, arenas, key_of(seed)).expect("the arenas fit the layout")
}

/// The ISN key of a host seeded with `seed`.
fn key_of(seed: u32) -> [u8; 32] {
    let mut key = [0; 32];
    key[..4].copy_from_slice(&seed.to_le_bytes());
    key
}

fn host(rows: usize, seed: u32) -> Host {
    made(rows, 4096, 4096, seed)
}

const A: u32 = 0x0a00_0001;
const B: u32 = 0x0a00_0002;

/// Moves every segment each host owes to the other until both are quiet.
/// Answers how many segments went.
fn settle(a: &mut Host, b: &mut Host, now: u64) -> usize {
    let mut out = vec![0u8; 1600];
    let mut count = 0;
    loop {
        let mut moved = false;
        while let Some(w) = crate::common::pull(a, &mut out, now) {
            let net = Network::V4 {
                source: A,
                destination: B,
            };
            assert_eq!(w.1, net);
            let _ = b.take(
                &Network::V4 {
                    source: A,
                    destination: B,
                },
                &out[..w.0],
                Syns::Taken,
                now,
            );
            moved = true;
            count += 1;
        }
        while let Some(w) = crate::common::pull(b, &mut out, now) {
            assert_eq!(
                w.1,
                Network::V4 {
                    source: B,
                    destination: A
                }
            );
            let _ = a.take(
                &Network::V4 {
                    source: B,
                    destination: A,
                },
                &out[..w.0],
                Syns::Taken,
                now,
            );
            moved = true;
            count += 1;
        }
        if !moved {
            return count;
        }
    }
}

fn seq_of(out: &[u8]) -> u32 {
    u32::from_be_bytes([out[4], out[5], out[6], out[7]])
}

/// R1Ok's report clause against the native: reports off when R1 is reached
/// (advice, no report), reports switched on before the retransmission goes.
#[test]
fn r1_reached_with_reports_off_then_on_before_the_resend() {
    use fictionet_core::layer::{Pulled, Takes};
    use fictionet_interface_streams::Notice;
    use fictionet_interface_streams::tcp::TcpReport;
    let ends = Ends {
        network: Network::V4 {
            source: A,
            destination: B,
        },
        local_port: 11000,
        remote_port: 80,
    };
    let mut a = host(1, 10);
    let mut b = host(1, 20);
    b.listen(0, 80, fictionet_layer_tcp::Bound::Any).unwrap();
    a.connect(0, ends, 0).unwrap();
    assert_eq!(settle(&mut a, &mut b, 0), 3);
    a.rows[0].set_reports(false);
    a.rows[0].send_buffer.write(b"hello");
    row_send_written(&mut a, 0, 5).unwrap();
    let mut out = vec![0u8; 1600];
    let first = crate::common::pull(&mut a, &mut out, 0).expect("first send");
    let una = seq_of(&out[..first.0]);
    let mut now = 0u64;
    let mut reports = 0;
    let mut advice = 0;
    let mut resends_before = 0;
    loop {
        now += 500;
        assert!(now < 200_000, "R1 never reached");
        a.fire_timers(now);
        if a.rows[0].incarnation.retrans.retransmissions >= 3 {
            break;
        }
        if crate::common::take_advice(&mut a) {
            advice += 1;
        }
        while let Pulled::Up(Notice::Report(ev)) = Takes::pull(&mut a, now) {
            if matches!(ev.report, TcpReport::ExcessiveRetransmission) {
                reports += 1;
            }
        }
        while let Some(w) = crate::common::pull(&mut a, &mut out, now) {
            if seq_of(&out[..w.0]) == una {
                resends_before += 1;
            }
        }
    }
    eprintln!(
        "R1 at {now} ms; resends of SND.UNA before: {resends_before}; advice before: {advice}; reports before: {reports}"
    );
    assert!(
        a.rows[0].incarnation.retrans.negative_advice_owed,
        "advice owed at R1"
    );
    assert!(a.rows[0].incarnation.retrans.r1_advised);
    // Reports go on before the retransmission of SND.UNA is pulled.
    a.rows[0].set_reports(true);
    let mut report_before_resend = false;
    while let Pulled::Up(Notice::Report(ev)) = Takes::pull(&mut a, now) {
        if matches!(ev.report, TcpReport::ExcessiveRetransmission) {
            report_before_resend = true;
        }
    }
    let w =
        crate::common::pull(&mut a, &mut out, now).expect("the retransmission goes at the expiry");
    let resent = seq_of(&out[..w.0]);
    eprintln!(
        "sent seq {resent} (SND.UNA {una}) at {now}; report before it: {report_before_resend}"
    );
    assert_eq!(resent, una);
    assert!(
        !report_before_resend,
        "no excessive-retransmission report precedes the resend"
    );
}

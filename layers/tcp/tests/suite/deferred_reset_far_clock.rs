//! A closed-port reset the layer below defers once the host clock is at its
//! ceiling (`FAR - 1`, reached by a call at `now = u64::MAX`). Later calls
//! at earlier times leave the clock there. The host must still send the
//! reset or be quiet; it may not owe it for ever with a finite wake.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::layer::Layer;
use fictionet_layer_tcp::{
    Arenas, Config, Conn, Memory, NO_RESET, Owed, RESETS, Run, Syns, Tcp, layout,
};
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Summary};

struct Heap;

impl Memory for Heap {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = Vec<Owed>;
}

type Host = Tcp<Heap>;

const A: u32 = 0x0a00_0001;
const B: u32 = 0x0a00_0002;
const B_TO_A: Network = Network::V4 {
    source: B,
    destination: A,
};

fn made() -> Host {
    let config = Config {
        connections: 1,
        receive_bytes: 1024,
        send_bytes: 1024,
        runs: 8,
        early_runs: 8,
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
    Tcp::new(
        &config,
        Arenas {
            rows,
            owed: vec![NO_RESET; need.owed],
        },
        [7; 32],
    )
    .expect("the arenas fit the layout")
}

#[test]
fn closed_reset_deferred_at_the_clock_ceiling_goes_or_rests() {
    let mut a = made();
    let out = Outgoing {
        source_port: 80,
        destination_port: 10000,
        sequence: 5000,
        acknowledgment: 1234,
        flags: 0x10,
        window: 65535,
        urgent: 0,
        options: Summary::absent(),
    };
    let header = segment::encode(&B_TO_A, &out, &[]).expect("fits");
    let ack = header.bytes[..header.len as usize].to_vec();
    let _ = a.take(&B_TO_A, &ack, Syns::Taken, 0);
    assert_eq!(a.owed_len, 1, "an ACK for a closed port owes <RST>");
    // Chosen at now = u64::MAX (clock FAR - 1); the layer below answers Later.
    assert!(Layer::prepare(&mut a, u64::MAX).is_some());
    Layer::deferred(&mut a, u64::MAX);
    // Calls go on at earlier times, then at each wake.
    let mut now = 0;
    for round in 0..8 {
        if Layer::prepare(&mut a, now).is_some() {
            return;
        }
        let w = Layer::wake(&a);
        println!(
            "round {round}: prepare({now}) = None, owed_len {}, wake {w}",
            a.owed_len
        );
        if w == u64::MAX {
            return;
        }
        now = w;
    }
    panic!(
        "the deferred reset never goes and the host never rests: owed_len {}, wake {}",
        a.owed_len,
        Layer::wake(&a)
    );
}

/// The same reset, deferred at the ceiling with the poll at an early time
/// (`now = 5`, the host clock `FAR - 1`) and a layer below that answers
/// Later to everything: no later time can come, so the deferral drops the
/// reply as one the layer below refused, and the moves at that time end.
#[test]
fn reset_deferred_at_the_clock_ceiling_ends() {
    let mut a = made();
    let out = Outgoing {
        source_port: 80,
        destination_port: 10000,
        sequence: 5000,
        acknowledgment: 1234,
        flags: 0x10,
        window: 65535,
        urgent: 0,
        options: Summary::absent(),
    };
    let header = segment::encode(&B_TO_A, &out, &[]).expect("fits");
    let ack = header.bytes[..header.len as usize].to_vec();
    let _ = a.take(&B_TO_A, &ack, Syns::Taken, u64::MAX - 1);
    assert_eq!(a.owed_len, 1, "an ACK for a closed port owes <RST>");
    let mut deferrals = 0;
    while Layer::prepare(&mut a, 5).is_some() {
        Layer::deferred(&mut a, 5);
        deferrals += 1;
        assert!(
            deferrals < 16,
            "the deferred reset is offered again for ever"
        );
    }
    assert_eq!(deferrals, 1);
    assert_eq!(a.owed_len, 0, "the reply is dropped as refused");
}

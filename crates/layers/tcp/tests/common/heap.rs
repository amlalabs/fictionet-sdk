//! A host whose arenas are vectors sized once, when it is made, by public
//! calls only: for the tests in the crate and the ones outside it.

use fictionet_layer_tcp::{
    Arenas, Config, Conn, Memory, NO_RESET, Owed, RESETS, Run, Tcp, flight_runs_for, layout,
    runs_for,
};

/// Arenas in vectors.
pub struct Heap;

impl Memory for Heap {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = Vec<Owed>;
}

/// A host on vectors.
pub type Host = Tcp<Heap>;

/// A host of one connection, its ISN key from `seed`.
pub fn made(bytes: usize, seed: u32) -> Host {
    made_with(1, bytes, seed, Some(flight_runs_for(bytes)))
}

/// A host of `connections` connections, its ISN key from `seed`, whose rows
/// keep a table of `flight_runs` packets in flight, or none.
pub fn made_with(connections: usize, bytes: usize, seed: u32, flight_runs: Option<usize>) -> Host {
    let config = Config {
        connections,
        receive_bytes: bytes,
        send_bytes: bytes,
        runs: runs_for(bytes),
        early_runs: runs_for(bytes),
        resets: RESETS,
    };
    let need = layout(&config);
    let rows = (0..need.rows)
        .map(|_| {
            let rx = vec![0; need.receive_bytes];
            let tx = vec![0; need.send_bytes];
            let early = vec![Run::EMPTY; need.early];
            let sacked = vec![Run::EMPTY; need.runs];
            match flight_runs {
                Some(runs) => {
                    Conn::closed_with_flight(rx, tx, early, sacked, vec![Run::EMPTY; runs])
                }
                None => Conn::closed(rx, tx, early, sacked),
            }
        })
        .collect();
    let arenas = Arenas {
        rows,
        owed: vec![NO_RESET; need.owed],
    };
    let mut key = [0; 32];
    key[..4].copy_from_slice(&seed.to_le_bytes());
    Tcp::new(&config, arenas, key).expect("the arenas fit the layout")
}

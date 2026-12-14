//! The entries: a row whose generation is spent is never named again, and
//! a removed socket's handle names nothing.

use fictionet_layer_tcp::{Arenas, Config, Conn, NO_RESET, Owed, Run, Tcp};

use super::{Full, InvalidHandle, TcpEntry, TcpMemory, TcpSockets};

struct Rows;

impl fictionet_layer_tcp::Memory for Rows {
    type Buffer = [u8; 64];
    type Runs = [Run; 8];
    type Rows = [Conn<[u8; 64], [Run; 8]>; 1];
    type Owed = [Owed; 1];
}

impl TcpMemory for Rows {
    type Entries = [TcpEntry; 1];
}

fn table() -> TcpSockets<Rows> {
    let config = Config {
        connections: 1,
        receive_bytes: 64,
        send_bytes: 64,
        runs: 8,
        early_runs: 8,
        resets: 1,
    };
    let row = Conn::closed_with_flight(
        [0; 64],
        [0; 64],
        [Run::EMPTY; 8],
        [Run::EMPTY; 8],
        [Run::EMPTY; 8],
    );
    let arenas = Arenas {
        rows: [row],
        owed: [NO_RESET],
    };
    let host = Tcp::new(&config, arenas, [1; 32]).expect("the arenas fit");
    let mut t = TcpSockets::new(7, host, [TcpEntry::EMPTY], 64, 64);
    assert!(t.entries_match());
    t
}

#[test]
fn a_spent_generation_is_never_named_again() {
    let mut t = table();
    t.entries[0].generation = u32::MAX - 1;
    let last = t.add().expect("one generation is left");
    t.remove(0);
    assert_eq!(t.add(), Err(Full), "the row is spent");
    assert_eq!(t.row_of(last), Err(InvalidHandle));
}

#[test]
fn a_removed_handle_names_nothing_and_the_row_is_named_anew() {
    let mut t = table();
    let first = t.add().expect("a free row");
    t.remove(0);
    let second = t.add().expect("the row settled at once");
    assert_ne!(first, second);
    assert_eq!(t.row_of(first), Err(InvalidHandle));
    assert_eq!(t.row_of(second), Ok(0));
}

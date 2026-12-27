//! Rows that settle in their place (`Tcp::settle`), and the names the host
//! gives: a name is never given twice in the host's life, even to a row that
//! settled and is opened again.

use crate::common::{A_TO_B, Opens, drain_reports, made_rows, row_send, settle};
use fictionet_core::layer::{Places, Rows};
use fictionet_interface_streams::tcp::{TcpBound, TcpError, TcpHostAnswer, TcpHostCall, TcpName};
use fictionet_layer_tcp::{
    Arenas, Bound, Config, Conn, Ends, Memory, NO_RESET, Owed, RESETS, Run, Tcp, layout, runs_for,
};

type Row = Conn<Vec<u8>, Vec<Run>>;

/// Places that may be empty.
struct Places2 {
    places: Vec<Option<Row>>,
}

impl Rows<Row> for Places2 {
    fn count(&self) -> usize {
        self.places.len()
    }
    fn row(&self, at: usize) -> Option<&Row> {
        self.places.get(at).and_then(Option::as_ref)
    }
    fn row_mut(&mut self, at: usize) -> Option<&mut Row> {
        self.places.get_mut(at).and_then(Option::as_mut)
    }
}

impl Places<Row> for Places2 {
    fn place(&mut self, at: usize, row: Row) -> Result<(), Row> {
        match self.places.get_mut(at) {
            Some(p @ None) => {
                *p = Some(row);
                Ok(())
            }
            _ => Err(row),
        }
    }
    fn take(&mut self, at: usize) -> Option<Row> {
        self.places.get_mut(at).and_then(Option::take)
    }
}

struct Set;

impl Memory for Set {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Rows = Places2;
    type Owed = Vec<Owed>;
}

const BYTES: usize = 4096;

/// A table whose place 0 is empty and whose place 1 holds a row.
fn first_place_empty() -> Option<Tcp<Set>> {
    let config = Config {
        connections: 0,
        receive_bytes: BYTES,
        send_bytes: BYTES,
        runs: runs_for(BYTES),
        early_runs: runs_for(BYTES),
        resets: RESETS,
    };
    let need = layout(&config);
    let row = Conn::closed(
        vec![0; BYTES],
        vec![0; BYTES],
        vec![Run::EMPTY; need.early],
        vec![Run::EMPTY; need.runs],
    );
    let arenas = Arenas {
        rows: Places2 {
            places: vec![None, Some(row)],
        },
        owed: vec![NO_RESET; need.owed],
    };
    Tcp::new(&config, arenas, [7; 32])
}

fn try_listen<M: Memory>(h: &mut Tcp<M>, at: usize, port: u16) -> TcpHostAnswer {
    h.host_call(
        1,
        TcpHostCall::OpenPassive {
            row: at,
            local_port: port,
            bound: TcpBound::Any,
        },
    )
}

fn listen<M: Memory>(h: &mut Tcp<M>, at: usize, port: u16) -> TcpName {
    match try_listen(h, at, port) {
        TcpHostAnswer::Named(n) => n,
        other => panic!("passive OPEN answered {other:?}"),
    }
}

#[test]
fn a_settled_name_names_nothing_after() {
    let mut h = made_rows(1, BYTES, 1);
    let first = listen(&mut h, 0, 80);
    assert_eq!(
        h.host_call(2, TcpHostCall::Abort { name: first }),
        TcpHostAnswer::Taken
    );
    assert!(h.settle(0), "a CLOSED row with nothing owed settles");
    let second = listen(&mut h, 0, 80);
    assert_ne!(second, first, "a name was given twice");
    assert_eq!(
        h.host_call(3, TcpHostCall::Status { name: first }),
        TcpHostAnswer::Refused(TcpError::ConnectionDoesNotExist)
    );
    assert!(matches!(
        h.host_call(3, TcpHostCall::Status { name: second }),
        TcpHostAnswer::Status(_)
    ));
}

#[test]
fn names_are_unique_across_places() {
    let mut h = made_rows(2, BYTES, 1);
    let a = listen(&mut h, 0, 80);
    let b = listen(&mut h, 1, 81);
    assert_ne!(a.generation, b.generation);
}

#[test]
fn a_host_that_gave_its_last_name_has_none_left() {
    let mut h = made_rows(2, BYTES, 1);
    assert!(h.names_left());
    h.generation = u64::MAX - 1;
    assert!(h.names_left(), "one name is left");
    assert_eq!(listen(&mut h, 0, 80).generation, u64::MAX);
    assert!(!h.names_left());
    assert_eq!(
        try_listen(&mut h, 1, 81),
        TcpHostAnswer::Refused(TcpError::InsufficientResources)
    );
}

#[test]
fn only_a_closed_row_settles() {
    let mut h = made_rows(1, BYTES, 1);
    let n = listen(&mut h, 0, 80);
    assert!(!h.settle(0), "a LISTEN row settled");
    assert_eq!(
        h.host_call(2, TcpHostCall::Close { name: n }),
        TcpHostAnswer::Taken
    );
    assert!(h.settle(0));
}

#[test]
fn an_empty_place_is_refused_and_a_place_past_the_last_neither_settles_nor_opens() {
    assert!(
        first_place_empty().is_none(),
        "a table with an empty place below count was accepted"
    );
    let mut h = made_rows(1, BYTES, 1);
    assert!(!h.settle(1), "a place past the last settled");
    assert_eq!(
        try_listen(&mut h, 1, 80),
        TcpHostAnswer::Refused(TcpError::InsufficientResources)
    );
    let n = listen(&mut h, 0, 80);
    assert!(matches!(
        h.host_call(2, TcpHostCall::Status { name: n }),
        TcpHostAnswer::Status(_)
    ));
}

#[test]
fn a_settled_row_opens_again_with_nothing_to_read() {
    let mut h = made_rows(1, BYTES, 1);
    let mut q = made_rows(1, BYTES, 2);
    let first = h.listen(0, 80, Bound::Any).unwrap();
    let ends = Ends {
        network: A_TO_B,
        local_port: 10000,
        remote_port: 80,
    };
    q.connect(0, ends, 1).unwrap();
    settle(&mut q, &mut h, 1);
    assert_eq!(row_send(&mut q, 0, b"left over"), Ok(9));
    settle(&mut q, &mut h, 2);
    assert_eq!(h.readable(first).0, b"left over");
    assert_eq!(
        h.host_call(3, TcpHostCall::Abort { name: first }),
        TcpHostAnswer::Taken
    );
    drain_reports(&mut h);
    assert!(h.settle(0), "a CLOSED row settles");
    let second = listen(&mut h, 0, 80);
    let (a, b) = h.readable(second);
    assert!(a.is_empty() && b.is_empty());
}

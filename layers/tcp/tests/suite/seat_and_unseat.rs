//! Rows put into a place and taken out again (`Tcp::seat`, `Tcp::unseat`),
//! and the names the host gives: a name is never given twice in the host's
//! life, even to a row seated again in the place of one taken out.

use fictionet_core::layer::{Places, Rows};
use fictionet_interface_streams::tcp::{TcpBound, TcpError, TcpHostAnswer, TcpHostCall, TcpName};
use fictionet_layer_tcp::{
    Arenas, Config, Conn, Memory, NO_RESET, Owed, RESETS, Run, Tcp, layout, runs_for,
};

type Row = Conn<Vec<u8>, Vec<Run>>;

/// Places that may be empty, as a socket set keeps them.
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

/// A host of two empty places.
fn host() -> Tcp<Set> {
    let config = Config {
        connections: 0,
        receive_bytes: BYTES,
        send_bytes: BYTES,
        runs: runs_for(BYTES),
        early_runs: runs_for(BYTES),
        resets: RESETS,
    };
    let need = layout(&config);
    let arenas = Arenas {
        rows: Places2 {
            places: vec![None, None],
        },
        owed: vec![NO_RESET; need.owed],
    };
    Tcp::new(&config, arenas, [7; 32]).expect("the arenas fit the layout")
}

fn row() -> Row {
    Conn::closed(
        vec![0; BYTES],
        vec![0; BYTES],
        vec![Run::EMPTY; runs_for(BYTES)],
        vec![Run::EMPTY; runs_for(BYTES)],
    )
}

fn listen(h: &mut Tcp<Set>, at: usize, port: u16) -> TcpName {
    match h.host_call(
        1,
        TcpHostCall::OpenPassive {
            row: at,
            local_port: port,
            bound: TcpBound::Any,
        },
    ) {
        TcpHostAnswer::Named(n) => n,
        other => panic!("passive OPEN answered {other:?}"),
    }
}

#[test]
fn a_name_taken_out_with_its_row_names_nothing_after() {
    let mut h = host();
    assert!(h.seat(0, row()).is_ok());
    let first = listen(&mut h, 0, 80);
    assert_eq!(
        h.host_call(2, TcpHostCall::Abort { name: first }),
        TcpHostAnswer::Taken
    );
    let back = h
        .unseat(0)
        .expect("a CLOSED row with nothing owed comes out");
    assert!(h.seat(0, back).is_ok());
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
    let mut h = host();
    assert!(h.seat(0, row()).is_ok());
    assert!(h.seat(1, row()).is_ok());
    let a = listen(&mut h, 0, 80);
    let b = listen(&mut h, 1, 81);
    assert_ne!(a.generation, b.generation);
}

#[test]
fn a_place_holds_one_row() {
    let mut h = host();
    assert!(h.seat(0, row()).is_ok());
    assert!(h.seat(0, row()).is_err(), "seated over a row");
    assert!(h.seat(2, row()).is_err(), "seated past the places");
}

#[test]
fn only_a_closed_row_comes_out() {
    let mut h = host();
    assert!(h.unseat(0).is_none(), "an empty place gave a row");
    assert!(h.seat(0, row()).is_ok());
    let n = listen(&mut h, 0, 80);
    assert!(h.unseat(0).is_none(), "a LISTEN row came out");
    assert_eq!(
        h.host_call(2, TcpHostCall::Close { name: n }),
        TcpHostAnswer::Taken
    );
    assert!(h.unseat(0).is_some());
    assert!(h.unseat(0).is_none());
}

#[test]
fn a_seated_row_starts_closed_and_clean() {
    let mut h = host();
    let mut r = row();
    r.recv_buffer.write(b"left over");
    assert!(h.seat(0, r).is_ok());
    let n = listen(&mut h, 0, 80);
    let (first, second) = h.readable(n);
    assert!(first.is_empty() && second.is_empty());
}

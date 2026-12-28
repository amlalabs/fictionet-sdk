//! Work counts: the calls lane's entrances (`new`, the host calls,
//! `set_cookie_key`, the in-place stream calls), counted on the
//! counting host on two sizes against the bounds of
//! `crates/stack/verification/work/StackWork/Tcp/Bounds.lean` (section "Calls lane").
//!
//! The sizes the bounds name are varied together: 4 rows and 4 owed places,
//! then 32 and 32; the data a call writes or the buffer it reads into, 16
//! octets, then 1024.
#![allow(clippy::pedantic, clippy::nursery, clippy::result_large_err)]

use fictionet_core::Address;
use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall, TcpName};

use super::counting::{Host, Sizes, Tally, arenas, check, counted, host};
use super::prepare::row_reset;
use crate::common::{A, A_TO_B, B, B_TO_A, Opens, made, pull, row_send};
use crate::{Bound, Ends, Syns, Tcp, layout};

/// `newBound`.
const fn new_bound(n: usize) -> usize {
    57 * n + 20
}

/// `hostCallBound`.
const fn host_call_bound(n: usize, o: usize) -> usize {
    19 * n + 4 * o + 350
}

/// `writeSendAtBound`.
const fn write_send_at_bound(l: usize) -> usize {
    2 * l + 20
}

/// `readRecvAtBound`.
const fn read_recv_at_bound(l: usize) -> usize {
    2 * l + 40
}

const SET_COOKIE_KEY_BOUND: usize = 3;
const SEND_ROOM_BOUND: usize = 8;
const READABLE_BOUND: usize = 8;
const STATUS_BOUND: usize = 11;
const CLOSE_AT_BOUND: usize = 37;
const ABORT_AT_BOUND: usize = 169;
const ROW_READY_BOUND: usize = 3;
const ROW_STATE_BOUND: usize = 3;
const ROW_MAY_SEND_BOUND: usize = 2;
const ROW_TAKES_SEND_BOUND: usize = 6;
const ROW_MAY_RECV_BOUND: usize = 2;
const ROW_CAN_SEND_BOUND: usize = 4;

const SMALL: Sizes = Sizes {
    rows: 4,
    owed: 4,
    ..Sizes::rows(4)
};
const LARGE: Sizes = Sizes {
    rows: 32,
    owed: 32,
    ..Sizes::rows(32)
};
const SHORT: usize = 16;
const LONG: usize = 1024;

/// The rows `n` and the owed places `O` of a host of `sizes`.
fn n_o(sizes: Sizes) -> (usize, usize) {
    let need = layout(&sizes.config());
    (need.rows, need.owed)
}

const fn ends() -> Ends {
    Ends {
        network: A_TO_B,
        local_port: 10000,
        remote_port: 80,
    }
}

fn open_active() -> TcpHostCall {
    TcpHostCall::OpenActive {
        row: 0,
        local_address: Address::V4(A.to_be_bytes()),
        local_port: 10000,
        remote_address: Address::V4(B.to_be_bytes()),
        remote_port: 80,
    }
}

/// A host of `sizes` whose owed ring is full (the scan for a SYN,ACK owed
/// to the ends walks every place) and whose every row the scan for a
/// conflicting connection reads.
fn scanning_host(sizes: Sizes, tally: &Tally) -> Host {
    let mut h = host(sizes, 1, tally);
    h.owed_len = n_o(sizes).1;
    h
}

/// The name an OPEN answered.
fn named(a: TcpHostAnswer) -> TcpName {
    match a {
        TcpHostAnswer::Named(n) => n,
        a => panic!("an OPEN answered {a:?}"),
    }
}

/// A counting host whose row 0 is ESTABLISHED with a heap host's row 0,
/// and holds `ready` octets the peer sent; its storage counts into `tally`.
fn established(ready: usize, tally: &Tally) -> Host {
    let mut a = host(Sizes::rows(1), 3, tally);
    let mut b = made(4096, 9);
    b.listen(0, 80, Bound::Any).expect("listen");
    a.connect(0, ends(), 1).expect("connect");
    let mut out = vec![0u8; 70000];
    let mut exchange = |a: &mut Host, b: &mut crate::common::Host| {
        for _ in 0..1000 {
            let mut moved = false;
            while let Some((n, _)) = pull(a, &mut out, 1) {
                let _ = b.take(&A_TO_B, &out[..n], Syns::Taken, 1);
                moved = true;
            }
            while let Some((n, _)) = pull(b, &mut out, 1) {
                let _ = a.take(&B_TO_A, &out[..n], Syns::Taken, 1);
                moved = true;
            }
            if !moved {
                return;
            }
        }
        panic!("no quiet point");
    };
    exchange(&mut a, &mut b);
    if ready > 0 {
        let data = vec![0x5a; ready];
        assert_eq!(row_send(&mut b, 0, &data), Ok(ready));
        exchange(&mut a, &mut b);
    }
    a
}

#[test]
fn new_checks_and_resets_every_row() {
    let tally = Tally::default();
    let run = |sizes: Sizes| {
        let (n, _) = n_o(sizes);
        let ar = arenas(sizes, &tally);
        let config = sizes.config();
        let (c, t) = counted(&tally, move || Tcp::new(&config, ar, [1; 32]));
        assert!(t.is_some());
        (c, new_bound(n))
    };
    check("new", run(SMALL), run(LARGE));
}

#[test]
fn an_active_open_scans_the_rows_and_the_owed_ring() {
    let tally = Tally::default();
    let run = |sizes: Sizes, mtu: u32| {
        let (n, o) = n_o(sizes);
        let mut h = scanning_host(sizes, &tally);
        let (c, a) = counted(&tally, || {
            crate::common::on_device(&mut h, mtu, |h| h.host_call(1, open_active()))
        });
        let _ = named(a);
        (c, host_call_bound(n, o))
    };
    check("host_call (OpenActive)", run(SMALL, 0), run(LARGE, 0));
    check(
        "host_call (OpenActive, device MTU 1500)",
        run(SMALL, 1500),
        run(LARGE, 1500),
    );
}

/// Every row owes a reset for the ends, and the owed ring has a place for each.
#[test]
fn an_active_open_moves_every_reset_of_its_ends_to_the_owed_ring() {
    let tally = Tally::default();
    let run = |sizes: Sizes| {
        let (n, o) = n_o(sizes);
        let mut h = host(sizes, 1, &tally);
        for row in h.rows.0.iter_mut().flatten() {
            row.reset = row_reset(ends());
        }
        let (c, a) = counted(&tally, || h.host_call(1, open_active()));
        let _ = named(a);
        assert_eq!(h.owed_len, n);
        (c, host_call_bound(n, o))
    };
    check("host_call (OpenActive, resets)", run(SMALL), run(LARGE));
}

#[test]
fn set_cookie_key_sets_the_codecs() {
    let tally = Tally::default();
    let run = |sizes: Sizes| {
        let mut h = host(sizes, 1, &tally);
        let (c, ()) = counted(&tally, || {
            h.set_cookie_key(fictionet_core::CookieKey::new([11; 32]))
        });
        (c, SET_COOKIE_KEY_BOUND)
    };
    check("set_cookie_key", run(SMALL), run(LARGE));
}

#[test]
fn the_stream_calls_read_one_row() {
    let tally = Tally::default();
    type Counts = [(&'static str, usize, usize); 11];
    let run = |sizes: Sizes| -> Counts {
        let mut h = host(sizes, 1, &tally);
        let name = named(h.host_call(1, open_active()));
        let (send_room, _) = counted(&tally, || h.send_room(name).is_some());
        let (readable, _) = counted(&tally, || h.readable(name).0.len());
        let (status, _) = counted(&tally, || h.status(name));
        let (ready, _) = counted(&tally, || h.row_ready(0));
        let (state, _) = counted(&tally, || h.row_state(0));
        let (may_send, _) = counted(&tally, || h.row_may_send(0));
        let (takes_send, _) = counted(&tally, || h.row_takes_send(0));
        let (may_recv, _) = counted(&tally, || h.row_may_recv(0));
        let (can_send, _) = counted(&tally, || h.row_can_send(0));
        let (close, _) = counted(&tally, || h.close_at(2, 0));
        let mut g = host(sizes, 2, &tally);
        let _ = named(g.host_call(1, open_active()));
        let (abort, _) = counted(&tally, || g.abort_at(2, 0));
        [
            ("send_room", send_room, SEND_ROOM_BOUND),
            ("readable", readable, READABLE_BOUND),
            ("status", status, STATUS_BOUND),
            ("row_ready", ready, ROW_READY_BOUND),
            ("row_state", state, ROW_STATE_BOUND),
            ("row_may_send", may_send, ROW_MAY_SEND_BOUND),
            ("row_takes_send", takes_send, ROW_TAKES_SEND_BOUND),
            ("row_may_recv", may_recv, ROW_MAY_RECV_BOUND),
            ("row_can_send", can_send, ROW_CAN_SEND_BOUND),
            ("close_at", close, CLOSE_AT_BOUND),
            ("abort_at", abort, ABORT_AT_BOUND),
        ]
    };
    let (s, l) = (run(SMALL), run(LARGE));
    for ((name, c0, b0), (_, c1, b1)) in s.into_iter().zip(l) {
        check(name, (c0, b0), (c1, b1));
    }
}

#[test]
fn write_send_at_writes_the_data() {
    let tally = Tally::default();
    let run = |len: usize| {
        let mut h = established(0, &tally);
        let data = vec![0x33; len];
        let (c, r) = counted(&tally, || h.write_send_at(2, 0, &data));
        assert_eq!(r, Ok(len));
        (c, write_send_at_bound(len))
    };
    check("write_send_at", run(SHORT), run(LONG));
}

#[test]
fn read_recv_at_copies_into_the_buffer() {
    let tally = Tally::default();
    let run = |len: usize| {
        let mut h = established(2000, &tally);
        let mut out = vec![0; len];
        let (c, r) = counted(&tally, || h.read_recv_at(2, 0, &mut out));
        assert_eq!(r.map(|(n, _)| n), Ok(len));
        (c, read_recv_at_bound(len))
    };
    check("read_recv_at", run(SHORT), run(LONG));
}

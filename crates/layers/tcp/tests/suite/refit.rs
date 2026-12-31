//! Rows whose memory comes and goes (`Tcp::refit`): a row without memory
//! takes no OPEN, one that settled takes other memory, and a row that does not
//! settle keeps its own.

use crate::common::{A_TO_B, Opens, drain_reports, made_rows, row_send, settle};
use fictionet_core::Address;
use fictionet_interface_streams::tcp::{TcpBound, TcpError, TcpHostAnswer, TcpHostCall};
use fictionet_layer_tcp::{Bound, BufferSizes, Ends, Memory, RowMemory, Run, Tcp, runs_for};

const BYTES: usize = 4096;
const REFUSED: TcpHostAnswer = TcpHostAnswer::Refused(TcpError::InsufficientResources);

fn memory(receive: usize, send: usize) -> RowMemory<Vec<u8>, Vec<Run>> {
    RowMemory {
        receive: vec![0; receive],
        send: vec![0; send],
        early: vec![Run::EMPTY; runs_for(receive)],
        scoreboard: vec![Run::EMPTY; runs_for(send)],
        flights: vec![],
    }
}

/// Blocks without a place.
fn none() -> RowMemory<Vec<u8>, Vec<Run>> {
    RowMemory {
        early: vec![],
        scoreboard: vec![],
        ..memory(0, 0)
    }
}

fn sizes<M: Memory>(h: &Tcp<M>, at: usize) -> [usize; 2] {
    let BufferSizes {
        receive_bytes,
        send_bytes,
    } = h.buffer_sizes(at).expect("the place holds a row");
    [receive_bytes, send_bytes]
}

fn passive(row: usize) -> TcpHostCall {
    TcpHostCall::OpenPassive {
        row,
        local_port: 80,
        bound: TcpBound::Any,
    }
}

const fn active(row: usize) -> TcpHostCall {
    TcpHostCall::OpenActive {
        row,
        local_address: Address::v4(0x0a00_0001),
        local_port: 40000,
        remote_address: Address::v4(0x0a00_0002),
        remote_port: 80,
    }
}

#[test]
fn a_row_without_memory_takes_no_open() {
    let mut h = made_rows(1, BYTES, 1);
    assert!(h.refit(0, none()));
    assert_eq!(sizes(&h, 0), [0, 0]);
    for call in [active(0), passive(0)] {
        assert_eq!(h.host_call(1, call), REFUSED);
    }
    assert!(
        h.refit(0, memory(0, 1)),
        "one octet to send is memory enough"
    );
    assert!(matches!(
        h.host_call(1, passive(0)),
        TcpHostAnswer::Named(_)
    ));
}

#[test]
fn each_row_has_the_buffers_it_was_given() {
    let mut h = made_rows(2, BYTES, 1);
    let mut q = made_rows(1, BYTES, 2);
    assert!(h.refit(1, memory(700, 9000)));
    assert_eq!([sizes(&h, 0), sizes(&h, 1)], [[BYTES, BYTES], [700, 9000]]);
    h.listen(1, 80, Bound::Any).unwrap();
    let ends = Ends {
        network: A_TO_B,
        local_port: 10000,
        remote_port: 80,
    };
    q.connect(0, ends, 1).unwrap();
    settle(&mut q, &mut h, 1);
    assert_eq!(
        row_send(&mut q, 0, &[7; 800]).ok(),
        Some(800),
        "the sender has room for all of it"
    );
    settle(&mut q, &mut h, 2);
    assert_eq!(
        h.rows[1].readable().0.len(),
        700,
        "the window is 700 octets"
    );
}

#[test]
fn a_row_that_does_not_settle_keeps_its_memory() {
    let mut h = made_rows(2, BYTES, 1);
    let name = h.listen(0, 80, Bound::Any).unwrap();
    assert!(!h.refit(0, memory(8, 8)), "a LISTEN row took other memory");
    assert_eq!(sizes(&h, 0), [BYTES, BYTES]);
    assert!(h.status(name).is_some(), "the listener is as it was");
    assert!(!h.refit(2, memory(8, 8)), "there is no such place");

    let ends = Ends {
        network: A_TO_B,
        local_port: 10000,
        remote_port: 80,
    };
    let name = h.connect(1, ends, 1).unwrap();
    assert_eq!(
        h.host_call(2, TcpHostCall::Abort { name }),
        TcpHostAnswer::Taken
    );
    if h.rows[1].reports.pending {
        assert!(!h.refit(1, none()), "its reports are not read");
        assert_eq!(sizes(&h, 1), [BYTES, BYTES]);
    }
    drain_reports(&mut h);
    assert!(h.refit(1, none()));
    assert_eq!(sizes(&h, 1), [0, 0]);
}

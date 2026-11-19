//! Checks in-place stepping, reassembly, and ownership of real-size rows.

use fictionet_core::byte_stream::octets::Octets;
use fictionet_core::byte_stream::pipe::{First, Pipe, Second};
use fictionet_core::byte_stream::service::{Command, Event};
use fictionet_core::byte_stream::{Choice, OnConflict, OnOverflow};
use fictionet_core::rtt::TcpConfig;
use fictionet_core::{Down, FromIter, Time, Up};
use fictionet_engine_tcp_shape::*;
use std::sync::Arc;

type Buffer = Arc<[u8]>;
type Machine = Pipe<Buffer, 1>;
type Row = Connection<Machine, Buffer>;
type Rows = Connections<Machine, Buffer, 8>;
type Write = Down<First<Command<Buffer>>>;
type Read = Up<Second<Event<Buffer>>>;

const fn key(port: u16) -> FourTuple {
    FourTuple {
        local: [0; 16],
        remote: [1; 16],
        local_port: port,
        remote_port: 443,
    }
}

#[test]
fn real_rows_keep_ownership_and_reassembly_across_table_steps() {
    // Fixed tables are intentionally large. The stack allowance covers construction
    // temporaries in debug code; the reported size excludes those temporaries.
    std::thread::Builder::new()
        .stack_size(16 * 1024 * 1024)
        .spawn(|| {
            println!("tcb_bytes={}", size_of::<Tcb>());
            println!("row_bytes={}", size_of::<Row>());
            println!("eight_rows_bytes={}", size_of::<Rows>());
            println!(
                "receive_bytes={}",
                size_of::<fictionet_core::byte_stream::ReceiveBuffer<65536, 1024>>()
            );
            let cfg = TcpConfig::new(1, 1000, 1000, Some(60000)).unwrap();
            let mut rows = Rows::new();
            for port in 0..8 {
                let row = Connection::new(Pipe::new(4, 4, 4).unwrap(), &cfg);
                let mut candidate = Some((key(port), row));
                assert_eq!(rows.insert(&mut candidate), Some(usize::from(port)));
                assert!(candidate.is_none());
            }
            let extra = Connection::new(Pipe::new(4, 4, 4).unwrap(), &cfg);
            let mut candidate = Some((key(9), extra));
            assert_eq!(rows.insert(&mut candidate), None);
            let (refused_key, refused_row) = candidate.expect("full table retains the candidate");
            assert_eq!(refused_key.local_port, 9);
            assert_eq!(refused_row.receive.frontier(), 0);
            let bytes: Buffer = Arc::from([11u8, 12, 13, 14]);
            let other: Buffer = Arc::from([21u8, 22, 23, 24]);
            let mut input = FromIter(
                [
                    Down(First(Command::Write {
                        span: Octets::new(bytes.clone()),
                    })),
                    Down(First(Command::Write {
                        span: Octets::new(other),
                    })),
                ]
                .into_iter(),
            );
            assert!(rows.room::<Write>(3));
            assert_eq!(rows.step_row(3, Time(7), &mut input), Some(Time(7)));
            assert_eq!(input.0.len(), 1);
            assert!(!rows.room::<Write>(3));
            assert!(rows.holds::<Read>(3));
            assert!(!rows.holds::<Read>(2));
            assert_eq!(rows.step_row(3, Time(8), &mut input), None);
            assert_eq!(input.0.len(), 1);
            let Some(Up(Second(Event::Data {
                span: Octets::Range(range),
            }))) = rows.take::<Read>(3)
            else {
                panic!("range must survive the table step")
            };
            assert!(Arc::ptr_eq(range.buffer(), &bytes));
            assert_eq!(range.as_ref(), &[11, 12, 13, 14]);
            assert_eq!(rows.step_row(3, Time(9), &mut input), Some(Time(9)));
            assert_eq!(input.0.len(), 0);

            check_receive_and_timers(rows.rows.get_mut(3).unwrap());
            assert_eq!(rows.rows.get(2).unwrap().receive.frontier(), 0);
            let (_, removed) = rows.remove(3).unwrap();
            assert_eq!(removed.receive.frontier(), 65538);
            assert!(!rows.holds::<Read>(3));
            assert_eq!(range.as_ref(), &[11, 12, 13, 14]);
            assert_eq!(rows.insert(&mut Some((key(10), removed))), Some(3));
        })
        .unwrap()
        .join()
        .unwrap();
}

fn check_receive_and_timers(connection: &mut Row) {
    let choice = Choice {
        conflict: OnConflict::KeepFirst,
        overflow: OnOverflow::Trim,
    };
    let tail = vec![9u8; 65536 - 4];
    assert_eq!(connection.receive_bytes(choice, 4, &tail), Ok(()));
    assert_eq!(connection.receive.frontier(), 0);
    assert_eq!(connection.receive_bytes(choice, 0, &[1, 2, 3, 4]), Ok(()));
    assert_eq!(connection.receive.frontier(), 65536);
    let (read, wrap) = connection.receive.readable(65536);
    assert_eq!(read.len() + wrap.len(), 65536);
    assert_eq!(&read[..4], &[1, 2, 3, 4]);
    connection.receive.skip(65536);
    assert_eq!(connection.receive_bytes(choice, 65536, &[5, 6]), Ok(()));
    assert_eq!(connection.receive.readable(2), (&[5, 6][..], &[][..]));
    assert_eq!(connection.arm(11, Time(100)), Ok(()));
    assert_eq!(connection.arm(0, Time(50)), Ok(()));
    assert_eq!(connection.timers.pop_due(Time(50)), Some((0, Time(50))));
    assert_eq!(connection.timers.pop_due(Time(99)), None);
    assert_eq!(connection.timers.pop_due(Time(100)), Some((11, Time(100))));
}

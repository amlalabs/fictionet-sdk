//! (d) An `Each` inside a child of an `Each`: streams inside a connection.

use std::collections::BTreeMap;

use fictionet_core::{By, Cx, Driver, Each, Keys, Mem, Over, Size};

use crate::c_memory::MakeWorker;
use crate::machines::{Mux, Worker};
use crate::{T0, byte, run};

/// One connection: a `Worker` per stream over a `Mux` that reads the
/// stream's key from the second byte.
type Connection<M> = Over<Each<u8, Keys<M>, Worker>, Mux>;

fn stream(_key: &u8, _cx: &mut Cx<'_, '_>) -> Option<Worker> {
    Some(Worker::default())
}

fn connection(_key: &u8, _cx: &mut Cx<'_, '_>) -> Option<Connection<MakeWorker>> {
    let make: MakeWorker = stream;
    Some(Over::new(
        Each::new(Keys(make)).child_limit(2 * Size::Small.bytes()),
        Mux::new(1, 1),
    ))
}

/// Every stream of every connection gets back exactly what was sent to
/// it, in order, and each connection has its own table of streams. The
/// streams' accounts are small, so some of them wait for memory on the
/// way: "try again" finds them down a path of two keys.
#[test]
fn each_stream_of_each_connection_answers_its_own() {
    let root = Each::new(By {
        route: byte(0),
        make: connection,
    });
    println!("the world's type: {}", std::any::type_name_of_val(&root));
    let mut driver = Driver::new(root, Mem::heap(1 << 18));

    let mut sent: BTreeMap<(u8, u8), Vec<Vec<u8>>> = BTreeMap::new();
    let mut frames = Vec::new();
    for n in 0u8..90 {
        let (conn, stream) = (10 + n % 3, 20 + n % 4);
        let frame = vec![conn, stream, n, n.wrapping_mul(13)];
        sent.entry((conn, stream)).or_default().push(frame.clone());
        frames.push(frame);
    }
    let mut waited = false;
    let mut back = Vec::new();
    for burst in frames.chunks(30) {
        let (out, _) = crate::step(&mut driver, T0, burst);
        back.extend(out);
        waited |= driver.mem.waiting() + driver.mem.ready() > 0;
        back.extend(run(&mut driver, T0, &[]));
    }
    assert!(waited, "the test means some stream to wait for memory");

    let mut got: BTreeMap<(u8, u8), Vec<Vec<u8>>> = BTreeMap::new();
    for frame in back {
        got.entry((frame[0], frame[1])).or_default().push(frame);
    }
    assert_eq!(got, sent);
    assert_eq!(driver.root.len(), 3);
    for conn in 10..13 {
        let inner = &driver
            .root
            .get(&conn)
            .expect("the connection has a child")
            .upper;
        assert_eq!(inner.len(), 4);
        let outer = driver
            .root
            .account_of(&conn)
            .expect("the connection has an account");
        for stream in 20..24 {
            let account = inner
                .account_of(&stream)
                .expect("the stream has an account");
            assert_eq!(driver.mem.used(account), 0);
            assert!(driver.mem.used(outer) >= driver.mem.used(account));
        }
    }
}

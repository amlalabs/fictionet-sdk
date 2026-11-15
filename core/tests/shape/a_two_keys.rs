//! (a) Two keys under one `Each`, an echo under each.

use fictionet_core::{By, Cx, Driver, Each, Mem};

use crate::machines::Echo;
use crate::stack::CAP;
use crate::{T0, byte, of_key, run};

fn echo(_key: &u8, _cx: &mut Cx<'_, '_>) -> Option<Echo> {
    Some(Echo::default())
}

/// Bytes sent to one key come back from that key, all of them, in order,
/// and the other key's echo never sees them.
fn each_key_answers_its_own(mem: Mem<'_>) {
    let mut driver = Driver::new(
        Each::new(By {
            route: byte(0),
            make: echo,
        }),
        mem,
    );
    let sent: Vec<Vec<u8>> = (0u8..40)
        .map(|n| vec![3 + n % 2, n, n.wrapping_mul(7), 0xEE])
        .collect();
    let mut back = Vec::new();
    for burst in sent.chunks(5) {
        back.extend(run(&mut driver, T0, burst));
    }
    for key in [3, 4] {
        assert_eq!(of_key(&back, key), of_key(&sent, key));
        let child = driver.root.get(&key).expect("the key has a child");
        assert_eq!(child.seen as usize, of_key(&sent, key).len());
    }
    assert_eq!(driver.root.len(), 2);
    assert_eq!(
        driver.dropped + driver.root.dropped + driver.root.refused,
        0
    );
}

#[test]
fn on_the_heap() {
    each_key_answers_its_own(Mem::heap(1 << 16));
}

#[test]
fn on_fixed_memory() {
    let mut bytes = vec![0u8; 1 << 16];
    each_key_answers_its_own(Mem::fixed(&mut bytes));
}

/// On fixed memory the world's bytes are inside the memory it was given:
/// once that is full, frames are dropped and counted, and none is lost
/// without a count.
#[test]
fn fixed_memory_is_the_limit() {
    let mut bytes = vec![0u8; 4 * 128];
    let mut driver = Driver::new(
        Each::new(By {
            route: byte(0),
            make: echo,
        }),
        Mem::fixed(&mut bytes),
    );
    let sent: Vec<Vec<u8>> = (0u8..20).map(|n| vec![1, n]).collect();
    let back = run(&mut driver, T0, &sent);
    let dropped = (driver.dropped + driver.root.dropped) as usize;
    assert_eq!(back.len() + dropped, sent.len());
    assert!(
        dropped > 0,
        "four buffers cannot hold twenty frames and a table"
    );
    assert!(back.iter().all(|frame| sent.contains(frame)));
}

/// On a side that may lose things, a child takes what arrives or it is
/// given back to the memory and counted. An echo keeps a few frames until
/// they are pulled. A burst longer than that comes back as its first
/// frames, in order, and a count of the rest.
#[test]
fn what_a_child_does_not_take_is_dropped_and_counted() {
    let mut driver = Driver::new(
        Each::new(By {
            route: byte(0),
            make: echo,
        }),
        Mem::heap(1 << 16),
    );
    let sent: Vec<Vec<u8>> = (0u8..20).map(|n| vec![1, n]).collect();
    let back = run(&mut driver, T0, &sent);
    assert_eq!(back, sent[..CAP]);
    assert_eq!(driver.root.dropped as usize, sent.len() - CAP);
    assert_eq!(driver.dropped, 0);
    assert_eq!(
        driver.mem.held(driver.mem.root()),
        0,
        "what was dropped is not held"
    );
    assert_eq!(
        driver
            .root
            .account()
            .map(|account| driver.mem.held(account)),
        Some(0)
    );
}

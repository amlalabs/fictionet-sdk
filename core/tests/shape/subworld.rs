//! The same world twice: once flat, and once with a sub-world. In the
//! second, the outer `Each` is keyed by a protocol byte, and one arm of
//! its `Either` is a whole `Each` tree with an account of its own.

use fictionet_core::{Backing, Buffer, By, Chosen, Cx, Driver, Each, Either, Mem, Rise, Route};

use crate::machines::{Echo, Worker};
use crate::stack::Note;
use crate::{T0, byte, run};

/// The protocol that gets a sub-world.
const UDP: u8 = 17;
const TCP: u8 = 6;

fn echo(_key: &u8, _cx: &Cx) -> Option<Echo> {
    Some(Echo::default())
}

fn worker(_key: &u8, _cx: &Cx) -> Option<Worker> {
    Some(Worker::default())
}

/// Flat: one table, keyed by protocol and port, each child one of two.
#[derive(Clone, Copy)]
struct Pair;

impl Route<(u8, u8), Rise<Buffer, Note>> for Pair {
    fn route<B: Backing>(&self, mem: &Mem<B>, up: &Rise<Buffer, Note>) -> Option<(u8, u8)> {
        match up {
            Rise::Item(frame) => match mem.bytes(frame) {
                [protocol, port, ..] => Some((*protocol, *port)),
                _ => None,
            },
            Rise::Fact(_) => None,
        }
    }
}

fn flat_child(key: &(u8, u8), _cx: &Cx) -> Option<Either<Echo, Worker>> {
    match key.0 {
        UDP => Some(Either::A(Echo::default())),
        TCP => Some(Either::B(Worker::default())),
        _ => None,
    }
}

/// Nested: a table of protocols, and under each protocol a table of
/// ports. The UDP arm is a whole tree with its own account and limit.
macro_rules! nested {
    ($limit:expr) => {
        Each::new(By {
            route: byte(0),
            make: |protocol: &u8, _cx: &Cx| match *protocol {
                UDP => Some(Either::<_, _, Chosen>::A(
                    Each::new(By {
                        route: byte(1),
                        make: echo,
                    })
                    .limit($limit),
                )),
                TCP => Some(Either::B(Each::new(By {
                    route: byte(1),
                    make: worker,
                }))),
                _ => None,
            },
        })
    };
}

fn traffic() -> Vec<Vec<u8>> {
    (0u8..60)
        .map(|n| vec![[UDP, TCP, 99][usize::from(n % 3)], 50 + n % 4, n, 0x11])
        .collect()
}

/// The two worlds are the same world: the same frames in give the same
/// frames out, turn by turn. And both give the right frames: each one of
/// a known protocol comes back, and the unknown protocol's do not.
#[test]
fn flat_and_nested_agree() {
    let mut flat = Driver::new(
        Each::new(By {
            route: Pair,
            make: flat_child,
        }),
        Mem::heap(1 << 18),
    );
    let mut nested = Driver::new(nested!(usize::MAX), Mem::heap(1 << 18));
    let sent = traffic();
    let mut back = Vec::new();
    for burst in sent.chunks(6) {
        let ours = run(&mut flat, T0, burst);
        assert_eq!(run(&mut nested, T0, burst), ours);
        back.extend(ours);
    }
    let known: Vec<Vec<u8>> = sent
        .iter()
        .filter(|frame| frame[0] != 99)
        .cloned()
        .collect();
    back.sort();
    let mut expected = known.clone();
    expected.sort();
    assert_eq!(back, expected);
    for (protocol, port) in [(UDP, 50), (TCP, 51)] {
        let of = |all: &[Vec<u8>]| -> Vec<Vec<u8>> {
            all.iter()
                .filter(|frame| frame[..2] == [protocol, port])
                .cloned()
                .collect()
        };
        assert_eq!(of(&back).len(), of(&known).len());
    }
    assert_eq!(flat.root.refused, nested.root.refused);
    assert_eq!(nested.root.len(), 2);
}

/// The sub-world's account is its own. Its limit stops it and nothing
/// else: when a flood of new UDP ports fills it, the UDP tree declines
/// more ports and stays inside its limit, and TCP is served as before.
#[test]
fn the_sub_world_has_its_own_account() {
    let limit = 4096;
    let mut driver = Driver::new(nested!(limit), Mem::heap(1 << 20));
    let flood: Vec<Vec<u8>> = (0u8..200).map(|port| vec![UDP, port, 1]).collect();
    let back = run(&mut driver, T0, &flood);
    let Some(Either::A(udp)) = driver.root.get(&UDP) else {
        panic!("UDP is the first arm");
    };
    let account = udp.account().expect("the sub-world has an account");
    assert!(udp.refused > 0, "the flood did not fit");
    assert!(driver.mem.used(account) <= limit);
    assert_eq!(
        back.len() + udp.dropped as usize,
        flood.len(),
        "served or counted"
    );
    assert!(udp.len() < 200);

    let tcp: Vec<Vec<u8>> = (0u8..50).map(|n| vec![TCP, n % 5, n]).collect();
    let mut back = Vec::new();
    for burst in tcp.chunks(5) {
        back.extend(run(&mut driver, T0, burst));
    }
    back.sort();
    let mut expected = tcp.clone();
    expected.sort();
    assert_eq!(
        back, expected,
        "the other protocol has all the memory it needs"
    );
    let outer = driver.root.account_of(&UDP).expect("UDP has an account");
    assert!(driver.mem.used(outer) >= driver.mem.used(account));
    assert_ne!(Some(account), driver.root.account());
}

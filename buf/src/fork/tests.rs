use std::cell::RefCell;
use std::collections::{BTreeMap, VecDeque};
use std::sync::Arc;

use crate::{Arena, Fork, Id};

/// A struct with named fields forks each one: changing the fork leaves
/// the original as it was, and changing the original leaves the fork.
#[test]
fn a_forked_struct_is_independent_of_the_original() {
    #[derive(Fork, Debug, PartialEq)]
    struct Session {
        name: String,
        sent: Vec<u8>,
        peers: BTreeMap<u16, Option<Box<u32>>>,
        queue: VecDeque<(u8, char)>,
        notes: RefCell<Vec<String>>,
    }
    let mut original = Session {
        name: "a".into(),
        sent: vec![1, 2],
        peers: BTreeMap::from([(80, Some(Box::new(1))), (443, None)]),
        queue: VecDeque::from([(1, 'x')]),
        notes: RefCell::new(vec!["first".into()]),
    };
    let mut fork = original.fork();
    assert_eq!(fork, original);

    fork.name.push('b');
    fork.sent.push(3);
    **fork.peers.get_mut(&80).unwrap().as_mut().unwrap() = 9;
    fork.queue.pop_front();
    fork.notes.borrow_mut().push("fork".into());
    assert_eq!(original.name, "a");
    assert_eq!(original.sent, [1, 2]);
    assert_eq!(original.peers[&80].as_deref(), Some(&1));
    assert_eq!(original.queue.len(), 1);
    assert_eq!(original.notes.borrow().len(), 1);

    original.sent.clear();
    original.notes.borrow_mut().clear();
    assert_eq!(fork.sent, [1, 2, 3]);
    assert_eq!(fork.notes.borrow().len(), 2);
}

/// Tuple and unit structs fork too.
#[test]
fn tuple_and_unit_structs_fork() {
    #[derive(Fork, Debug, PartialEq)]
    struct Pair(Vec<u8>, u32);
    #[derive(Fork, Debug, PartialEq)]
    struct Marker;

    let original = Pair(vec![5], 6);
    let mut fork = original.fork();
    fork.0.push(7);
    fork.1 += 1;
    assert_eq!(original, Pair(vec![5], 6));
    assert_eq!(fork, Pair(vec![5, 7], 7));
    assert_eq!(Marker.fork(), Marker);
}

/// An enum forks the variant it holds, whatever its shape, and the fork
/// can be changed without changing the original.
#[test]
fn every_variant_of_an_enum_forks() {
    #[derive(Fork, Debug, PartialEq)]
    enum State {
        Idle,
        Reading(Vec<u8>, usize),
        Closing { reason: String, left: Option<u16> },
    }
    for original in [
        State::Idle,
        State::Reading(vec![1, 2, 3], 1),
        State::Closing {
            reason: "done".into(),
            left: Some(4),
        },
    ] {
        let mut fork = original.fork();
        assert_eq!(fork, original);
        match &mut fork {
            State::Idle => fork = State::Reading(Vec::new(), 0),
            State::Reading(bytes, at) => {
                bytes.clear();
                *at = 0;
            }
            State::Closing { reason, left } => {
                reason.clear();
                *left = None;
            }
        }
        assert_ne!(fork, original);
    }
}

/// A generic type forks when its parameters do: the derive bounds each
/// field type that names a parameter, so one that is not `Fork` refuses
/// the call, not the derive. A type that holds itself bounds the
/// parameters it names.
#[test]
fn generic_and_recursive_types_fork() {
    #[derive(Fork)]
    struct Pair<A, B> {
        first: A,
        rest: Vec<B>,
    }
    #[derive(Fork)]
    struct Node<T> {
        value: T,
        next: Option<Box<Node<T>>>,
    }

    let original = Pair {
        first: Arena::<u8>::new(),
        rest: vec![(1u8, 2u16)],
    };
    let mut fork = original.fork();
    let id = fork.first.insert(1);
    fork.rest.clear();
    assert_eq!(original.first.get(id), None);
    assert_eq!(original.rest, [(1, 2)]);

    let list = Node {
        value: vec![1u8],
        next: Some(Box::new(Node {
            value: vec![2u8],
            next: None,
        })),
    };
    let mut fork = list.fork();
    fork.next.as_mut().unwrap().value.push(3);
    assert_eq!(list.next.as_ref().unwrap().value, [2]);
    assert_eq!(fork.next.unwrap().value, [2, 3]);
}

/// A field that exists only in some builds is forked only in those.
#[test]
fn fields_under_cfg_fork_in_the_builds_they_exist_in() {
    #[derive(Fork)]
    struct Built {
        kept: Vec<u8>,
        #[cfg(any())]
        never: std::sync::atomic::AtomicU64,
    }
    let built = Built { kept: vec![1] };
    assert_eq!(built.fork().kept, [1]);
}

/// A field marked `#[fork(share)]` keeps one pointer: the fork and the
/// original point to the same allocation, and no bound is asked of what it
/// points to, which need not be `Fork` at all.
#[test]
fn a_shared_arc_keeps_one_pointer() {
    struct Config {
        name: &'static str,
    }
    #[derive(Fork)]
    struct Server<C> {
        #[fork(share)]
        config: Arc<C>,
        #[fork(share)]
        names: Arc<[String]>,
        served: u64,
    }
    let original = Server {
        config: Arc::new(Config { name: "zone" }),
        names: Arc::from(vec!["a".to_string()]),
        served: 3,
    };
    let mut fork = original.fork();
    fork.served += 1;
    assert!(Arc::ptr_eq(&original.config, &fork.config));
    assert!(Arc::ptr_eq(&original.names, &fork.names));
    assert_eq!(Arc::strong_count(&original.config), 2);
    assert_eq!(fork.config.name, "zone");
    assert_eq!(original.served, 3);
}

/// Ids fork to themselves and keep naming the same slot in a forked
/// arena; a struct holding both forks as one.
#[test]
fn ids_held_beside_their_arena_name_the_forked_values() {
    #[derive(Fork)]
    struct Table {
        rows: Arena<Vec<u8>>,
        first: Option<Id<Vec<u8>>>,
    }
    let mut table = Table {
        rows: Arena::new(),
        first: None,
    };
    table.first = Some(table.rows.insert(vec![1]));
    let mut fork = table.fork();
    let first = fork.first.unwrap();
    fork.rows.get_mut(first).unwrap().push(2);
    assert_eq!(table.rows.get(first), Some(&vec![1]));
    assert_eq!(fork.rows.get(first), Some(&vec![1, 2]));
}

/// Plain data from the shared list forks to an equal value.
#[test]
fn plain_values_fork_to_equal_values() {
    let at = std::time::Instant::now();
    assert_eq!(at.fork(), at);
    let addr: std::net::SocketAddr = "10.0.0.1:53".parse().unwrap();
    assert_eq!(addr.fork(), addr);
    assert_eq!(std::time::Duration::from_millis(5).fork().as_millis(), 5);
    assert_eq!((1u8, 'c', true, String::from("s")).fork().3, "s");
    assert_eq!([3u16; 4].fork(), [3; 4]);
}

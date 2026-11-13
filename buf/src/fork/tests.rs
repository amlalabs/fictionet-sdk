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
    }
    let mut original = Session {
        name: "a".into(),
        sent: vec![1, 2],
        peers: BTreeMap::from([(80, Some(Box::new(1))), (443, None)]),
        queue: VecDeque::from([(1, 'x')]),
    };
    let mut fork = original.fork();
    assert_eq!(fork, original);

    fork.name.push('b');
    fork.sent.push(3);
    **fork.peers.get_mut(&80).unwrap().as_mut().unwrap() = 9;
    fork.queue.pop_front();
    assert_eq!(original.name, "a");
    assert_eq!(original.sent, [1, 2]);
    assert_eq!(original.peers[&80].as_deref(), Some(&1));
    assert_eq!(original.queue.len(), 1);

    original.sent.clear();
    assert_eq!(fork.sent, [1, 2, 3]);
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

/// A fork of a range goes on from where the original stands: an inclusive
/// range run to its end forks to one that is empty too, and one part way
/// through yields the same rest.
#[test]
fn a_forked_range_goes_on_from_where_the_original_stands() {
    let mut done = 255u8..=255;
    assert_eq!(done.next(), Some(255));
    assert_eq!(done.fork().count(), 0);
    assert!(done.fork().is_empty());

    let mut part = 1u8..=4;
    part.next();
    assert!(part.fork().eq(2..=4));
    let mut half = 1u8..4;
    half.next();
    assert!(half.fork().eq(2..4));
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

/// Whether each of `steps` calls of `grow` made `value` allocate again,
/// read from its capacity before and after the call.
fn growth<T>(
    value: &mut T,
    steps: usize,
    capacity: impl Fn(&T) -> usize,
    grow: impl Fn(&mut T),
) -> Vec<bool> {
    (0..steps)
        .map(|_| {
            let before = capacity(value);
            grow(value);
            capacity(value) != before
        })
        .collect()
}

/// A vector, a deque, a string and a path with room beyond their length
/// fork into the same room, and the fork, given the same calls, allocates
/// again exactly when the original does.
#[test]
fn a_fork_keeps_its_originals_room_and_grows_when_it_would() {
    let mut bytes: Vec<u8> = Vec::with_capacity(64);
    bytes.extend(0..40);
    let mut fork = bytes.fork();
    assert_eq!(fork.capacity(), bytes.capacity());
    let push = |v: &mut Vec<u8>| v.push(1);
    assert_eq!(
        growth(&mut fork, 100, Vec::capacity, push),
        growth(&mut bytes, 100, Vec::capacity, push)
    );

    let mut queue: VecDeque<u16> = VecDeque::with_capacity(32);
    queue.extend(0..20);
    queue.pop_front();
    let mut fork = queue.fork();
    assert_eq!(fork.capacity(), queue.capacity());
    let push = |q: &mut VecDeque<u16>| q.push_back(1);
    assert_eq!(
        growth(&mut fork, 60, VecDeque::capacity, push),
        growth(&mut queue, 60, VecDeque::capacity, push)
    );

    let mut text = String::with_capacity(64);
    text.push_str("hello");
    let mut fork = text.fork();
    assert_eq!(fork.capacity(), text.capacity());
    assert_eq!(fork, text);
    let push = |s: &mut String| s.push('x');
    assert_eq!(
        growth(&mut fork, 100, String::capacity, push),
        growth(&mut text, 100, String::capacity, push)
    );

    let mut path = std::path::PathBuf::with_capacity(64);
    path.push("/srv/zone");
    let mut fork = path.fork();
    assert_eq!(fork.capacity(), path.capacity());
    assert_eq!(fork, path);
    let push = |p: &mut std::path::PathBuf| p.push("a");
    assert_eq!(
        growth(&mut fork, 40, std::path::PathBuf::capacity, push),
        growth(&mut path, 40, std::path::PathBuf::capacity, push)
    );
}

/// A container of containers keeps the room at every level.
#[test]
fn nested_containers_keep_their_room() {
    let mut rows: Vec<Vec<u8>> = Vec::with_capacity(8);
    rows.push(Vec::with_capacity(16));
    rows[0].push(1);
    let fork = rows.fork();
    assert_eq!(fork.capacity(), rows.capacity());
    assert_eq!(fork[0].capacity(), rows[0].capacity());
}

/// `'static` strings and bytes fork to the same reference, so a type
/// that names things with them derives `Fork`.
#[test]
fn static_strings_and_bytes_fork_to_the_same_reference() {
    #[derive(Fork)]
    struct Named {
        protocol: &'static str,
        magic: &'static [u8],
        seen: u32,
    }
    let named = Named {
        protocol: "dns",
        magic: b"\x00\x01",
        seen: 2,
    };
    let fork = named.fork();
    assert!(std::ptr::eq(fork.protocol, named.protocol));
    assert!(std::ptr::eq(fork.magic, named.magic));
    assert_eq!(fork.seen, named.seen);
}

//! What becomes of a set's memory when a layer refuses it.
//!
//! No program can show it: `build` comes there only with more rows or resets
//! than a computer holds. So these tests hand the layers less memory than
//! their limits ask for.
#![allow(clippy::expect_used)]

use std::alloc::Global;
use std::rc::Rc;

use fictionet_core::{IsnKey, UdpPortSource};
use fictionet_layer_udp::MIN_RECEIVE_BUFFER;
use fictionet_stack::sockets::layout::{SocketConfig, socket_layout};

use super::super::build::{SetKeys, set_of};
use super::super::heap::HeapOf;
use super::set_memory;

const HELD: SocketConfig = SocketConfig {
    id: 0,
    tcp: fictionet_layer_tcp::Config {
        connections: 2,
        receive_bytes: 64,
        send_bytes: 64,
        runs: 4,
        early_runs: 4,
        resets: 1,
    },
    udp: fictionet_layer_udp::Config {
        sockets: 2,
        entries: 1,
        payload_bytes: MIN_RECEIVE_BUFFER,
    },
};

/// Refuses a set for `asked` on memory for `HELD`, and checks that no block is
/// left. Each block holds a clone of its allocator.
fn all_goes_back(asked: &SocketConfig) {
    let allocator = Rc::new(Global);
    let mut heap = HeapOf(allocator.clone());
    let need = socket_layout(&HELD).expect("a layout");
    let memory = set_memory::<false, _, _, _>(&mut heap, HeapOf(allocator.clone()), &HELD, &need)
        .expect("memory");
    drop(heap);
    assert!(Rc::strong_count(&allocator) > 1);
    let keys = SetKeys {
        isn: IsnKey::new([1; 32]),
        cookie: None,
        udp_ports: UdpPortSource::new([2; 32]),
    };
    assert!(set_of(asked, memory, keys).is_none());
    assert_eq!(Rc::strong_count(&allocator), 1);
}

#[test]
fn memory_that_tcp_refuses_goes_back() {
    let mut asked = HELD;
    asked.tcp.resets += 1;
    all_goes_back(&asked);
}

#[test]
fn memory_that_udp_refuses_goes_back() {
    let mut asked = HELD;
    asked.udp.sockets += 1;
    all_goes_back(&asked);
}

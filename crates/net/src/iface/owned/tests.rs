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
use fictionet_stack::sockets::{SocketConfig, SocketLayout, TcpBuffers, UdpBuffers, socket_layout};

use super::super::build::{SetKeys, set_of};
use super::super::heap::HeapOf;
use super::set_memory;

const HELD: SocketConfig<'_> = SocketConfig {
    id: 0,
    resets: 1,
    tcp: &[(2, TcpBuffers::new().receive_bytes(64).send_bytes(64))],
    udp: &[(2, UdpBuffers::new().datagrams(1).bytes(MIN_RECEIVE_BUFFER))],
};

/// Refuses a set for `resets` places and `asked` sockets on memory for `HELD`, and checks that no block is
/// left. Each block holds a clone of its allocator.
fn all_goes_back(resets: usize, asked: SocketLayout) {
    let allocator = Rc::new(Global);
    let mut heap = HeapOf(allocator.clone());
    let need = socket_layout(&HELD).expect("a layout");
    let memory = set_memory::<false, _, _, _>(
        &mut heap,
        (HeapOf(allocator.clone()), HeapOf(allocator.clone())),
        &HELD,
        &need,
    )
    .expect("memory");
    drop(heap);
    assert!(Rc::strong_count(&allocator) > 1);
    let keys = SetKeys {
        isn: IsnKey::new([1; 32]),
        cookie: None,
        udp_ports: UdpPortSource::new([2; 32]),
    };
    let config = SocketConfig { resets, ..HELD };
    assert!(set_of(&config, &asked, memory, keys).is_none());
    assert_eq!(Rc::strong_count(&allocator), 1);
}

#[test]
fn memory_that_tcp_refuses_goes_back() {
    all_goes_back(2, SocketLayout { tcp: 2, udp: 2 });
}

#[test]
fn memory_that_udp_refuses_goes_back() {
    all_goes_back(1, SocketLayout { tcp: 2, udp: 3 });
}

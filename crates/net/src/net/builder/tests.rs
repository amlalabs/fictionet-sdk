//! What becomes of all the memory of a network when a layer refuses the
//! sockets' part.
//!
//! No program can show it: `build` comes there only with more rows than a
//! computer holds. So this test hands the network memory for fewer sockets
//! than its limits ask for.
#![allow(clippy::expect_used)]

use std::alloc::Global;
use std::rc::Rc;

use super::{HeapOf, owned_on};
use crate::address::HardwareAddress;
use crate::error::BuildError;
use crate::phy::{Loopback, Medium};
use crate::socket::tcp::TcpBuffers;
use crate::socket::udp::UdpBuffers;
use crate::{Limits, Net, Secrets};
use fictionet_core::Time;

/// Each block holds a clone of its allocator.
#[test]
fn memory_of_the_link_and_the_sockets_goes_back() {
    let allocator = Rc::new(Global);
    let (tcp, udp) = ([(1, TcpBuffers::new())], [(1, UdpBuffers::new())]);
    let fewer = Limits::new().tcp(&tcp).udp(&udp);
    let need = fewer.layout().expect("a layout");
    let mut heap = HeapOf(allocator.clone());
    let later = (
        HeapOf(allocator.clone()),
        (HeapOf(allocator.clone()), HeapOf(allocator.clone())),
    );
    let ((link, ip), sockets) =
        owned_on::<false, _, _, _>(&mut heap, later, &fewer.config(), &need).expect("memory");
    drop(heap);
    assert!(Rc::strong_count(&allocator) > 1);

    let secrets = Secrets {
        tcp_sequence_numbers: [1; 32],
        tcp_ports: [2; 32],
        udp_ports: [3; 32],
        ipv4_identifications: [4; 32],
        neighbor_times: [5; 32],
        duplicate_address_nonces: [6; 32],
    };
    let builder = Net::builder(HardwareAddress::Ip, secrets);
    let mut device = Loopback::new(Medium::Ip);
    let more = [(2, UdpBuffers::new())];
    let asked = fewer.udp(&more);
    let need = asked.layout().expect("a layout");
    let made = builder.on(
        (&asked, &need),
        (link, ip),
        sockets,
        &mut device,
        Time::ZERO,
    );
    assert!(matches!(made, Err(BuildError::ArenasRefused)));
    assert_eq!(Rc::strong_count(&allocator), 1);
}

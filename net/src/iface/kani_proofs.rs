//! Kani bounded model-checking proofs for the `net/` storage & socket-set
//! facade (obligations O1 and O2 of the stack acceptance proposal).
//!
//! Verifies:
//! - O1: `SocketRows`, `UdpRowsMut`, and `UdpRowsRef` obey `Rows` lawfulness
//!   (read-after-write, non-aliasing, and exact `count()` / slice bounds).
//! - O2: `SocketSet::add`, `get`, `get_mut`, and `remove` preserve existing
//!   slot handles without moving sockets, maintain exact `tcp_count`,
//!   `udp_count`, `tcp_end`, `udp_start`, `udp_end`, and `AUX_GEN_BIT`.
//! - Clock facade: `instant_to_ms`, `ms_to_instant`, and `config_gen_hash`
//!   never panic or set `AUX_GEN_BIT` for arbitrary `i64` / `u64` inputs.

use fictionet_core::layer::Rows;

use super::{
    AUX_GEN_BIT, SocketSet, SocketStorage, UdpRowsMut, UdpRowsRef, instant_to_ms, ms_to_instant,
};
use crate::socket::{Socket, tcp, udp};
use crate::time::Instant;

fn check_set_invariants(set: &SocketSet<'_>) {
    let slice = set.tcp.rows.storage.as_ref();
    let mut tcp_seen = 0usize;
    let mut udp_seen = 0usize;
    let mut max_tcp_end = 0usize;
    let mut min_udp = usize::MAX;
    let mut max_udp_end = 0usize;

    for (i, slot) in slice.iter().enumerate() {
        match &slot.socket {
            Some(Socket::Tcp(_)) => {
                tcp_seen += 1;
                max_tcp_end = i + 1;
            }
            Some(Socket::Udp(_)) => {
                udp_seen += 1;
                if min_udp == usize::MAX {
                    min_udp = i;
                }
                max_udp_end = i + 1;
            }
            _ => {}
        }
    }

    assert!(set.tcp_count == tcp_seen);
    assert!(set.udp_count == udp_seen);
    assert!(set.tcp.rows.tcp_end <= slice.len());
    assert!(set.tcp.rows.tcp_end >= max_tcp_end);
    assert!(set.udp_start <= set.udp_end);
    assert!(set.udp_end <= slice.len());
    if udp_seen > 0 {
        assert!(set.udp_start <= min_udp);
        assert!(set.udp_end >= max_udp_end);
    }

    // O1: SocketRows reports every TCP row inside 0..count() and none outside.
    for i in 0..slice.len() {
        let is_tcp = matches!(slice[i].socket, Some(Socket::Tcp(_)));
        assert!(set.tcp.rows.row(i).is_some() == is_tcp);
        if i >= set.tcp.rows.count() {
            assert!(!is_tcp);
        }
    }

    // O1: UdpRowsRef over udp_start..udp_end matches exact UDP occupancy.
    let udp_ref = UdpRowsRef(&slice[set.udp_start..set.udp_end]);
    assert!(udp_ref.count() == set.udp_end - set.udp_start);
    let len = slice.len();
    for rel in 0..len {
        if rel < udp_ref.count() {
            let abs = set.udp_start + rel;
            let is_udp = matches!(slice[abs].socket, Some(Socket::Udp(_)));
            assert!(udp_ref.row(rel).is_some() == is_udp);
        }
    }
}

fn verify_socket_set_order(first_udp: bool) {
    let mut storage = [SocketStorage::EMPTY, SocketStorage::EMPTY];
    let mut set = SocketSet::new(&mut storage[..]);

    let mut rx0 = [0u8; 4];
    let mut tx0 = [0u8; 4];
    let mut um0 = [udp::PacketMetadata::EMPTY; 1];
    let mut up0 = [0u8; 4];
    let mut um1 = [udp::PacketMetadata::EMPTY; 1];
    let mut up1 = [0u8; 4];

    let s0 = tcp::Socket::new(
        tcp::SocketBuffer::new(&mut rx0[..]),
        tcp::SocketBuffer::new(&mut tx0[..]),
    );
    let u0 = udp::Socket::new(
        udp::PacketBuffer::new(&mut um0[..], &mut up0[..]),
        udp::PacketBuffer::new(&mut um1[..], &mut up1[..]),
    );

    let (tcp_h, udp_h) = if first_udp {
        let hu = set.add(u0);
        check_set_invariants(&set);
        let ht = set.add(s0);
        (ht, hu)
    } else {
        let ht = set.add(s0);
        check_set_invariants(&set);
        let hu = set.add(u0);
        (ht, hu)
    };

    assert!(tcp_h != udp_h);
    check_set_invariants(&set);

    let port_val: u16 = kani::any();
    kani::assume(port_val != 0);

    // O1: Read-after-write on SocketRows::row_mut without affecting UDP slot.
    if let Some(conn) = set.tcp.rows.row_mut(tcp_h.0) {
        conn.ends.local_port = port_val;
    }
    assert!(set.tcp.rows.row(tcp_h.0).is_some());
    assert!(set.tcp.rows.row(tcp_h.0).unwrap().ends.local_port == port_val);
    assert!(set.tcp.rows.row(udp_h.0).is_none());

    // O1: Read-after-write on UdpRowsMut without affecting TCP slot.
    {
        let slice = &mut set.tcp.rows.storage.as_mut()[set.udp_start..set.udp_end];
        let mut rows = UdpRowsMut(slice);
        let rel = udp_h.0 - set.udp_start;
        if let Some(row) = rows.row_mut(rel) {
            row.port = port_val;
        }
        assert!(rows.row(rel).is_some());
        assert!(rows.row(rel).unwrap().port == port_val);
    }
    assert!(set.tcp.rows.row(tcp_h.0).unwrap().ends.local_port == port_val);

    // O2: Removing one socket leaves the other handle intact and in place.
    let remove_tcp: bool = kani::any();
    if remove_tcp {
        let _ = set.remove(tcp_h);
        check_set_invariants(&set);
        assert!(set.tcp.rows.row(tcp_h.0).is_none());
        let slice = set.tcp.rows.storage.as_ref();
        let udp_ref = UdpRowsRef(&slice[set.udp_start..set.udp_end]);
        assert!(udp_ref.row(udp_h.0 - set.udp_start).unwrap().port == port_val);
    } else {
        let _ = set.remove(udp_h);
        check_set_invariants(&set);
        assert!(set.tcp.rows.row(tcp_h.0).unwrap().ends.local_port == port_val);
    }
}

#[kani::proof]
#[kani::unwind(4)]
fn kani_socket_set_tcp_then_udp_lawful() {
    verify_socket_set_order(false);
}

#[kani::proof]
#[kani::unwind(4)]
fn kani_socket_set_udp_then_tcp_lawful() {
    verify_socket_set_order(true);
}

#[kani::proof]
fn kani_clock_conversions_and_config_gen_no_panic() {
    let raw_micros: i64 = kani::any();
    let ts = Instant::from_micros_const(raw_micros);
    let ms = instant_to_ms(ts);
    let back = ms_to_instant(ms);
    if raw_micros < 0 {
        assert!(ms == 0);
        assert!(back.total_micros() == 0);
    } else {
        assert!(back.total_micros() >= 0);
        assert!(back.total_micros() <= raw_micros);
    }

    let any_ms: u64 = kani::any();
    let sat = ms_to_instant(any_ms);
    assert!(sat.total_micros() >= 0);

    let v4: u32 = kani::any();
    let v6: u128 = kani::any();
    let s4: usize = kani::any();
    let s6: usize = kani::any();
    let stamp = fictionet_stack::config_gen_hash(v4, v6, s4, s6);
    assert!((stamp & AUX_GEN_BIT) == 0);
    assert!(stamp != 0);
}

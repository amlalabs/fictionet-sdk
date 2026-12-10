//! Kani bounded model-checking proofs for the `net/` storage & socket-set
//! facade: the storage laws of its rows (O1) and stable socket handles
//! (O2).
//!
//! Verifies:
//! - O1: `SocketRows`, `UdpRowsMut`, and `UdpRowsRef` obey `Rows` lawfulness
//!   (read-after-write, non-aliasing, and exact `count()` / slice bounds).
//! - O2: `SocketSet::add`, `get`, `get_mut`, and `remove` preserve existing
//!   slot handles and relative UDP row indices without moving sockets,
//!   including across `N = 3` interleaved add/remove with pending `send_error`.
//! - Clock facade: `instant_to_ms`, `ms_to_instant`, `clamp_micros`,
//!   `poll_delay_micros`, and `config_gen_hash` never panic or set
//!   `AUX_GEN_BIT` for arbitrary `i64` / `u64` inputs.

use fictionet_core::layer::Rows;
use fictionet_interface_datagrams::SendRefusal;
use fictionet_interface_streams::tcp::{TcpBound, TcpHostAnswer, TcpHostCall};
use fictionet_stack::AUX_GEN_BIT;
use fictionet_stack::facade::poll_delay_micros;

use super::{SocketSet, SocketStorage, UdpRowsMut, UdpRowsRef, instant_to_ms, ms_to_instant};
use crate::socket::{Socket, tcp, udp};
use crate::time::Instant;

fn check_set_invariants(set: &SocketSet<'_>) {
    let slice = set.tcp.slots().as_ref();
    let len = slice.len();
    let mut tcp_seen = 0usize;
    let mut udp_seen = 0usize;
    let mut max_tcp_end = 0usize;
    let mut min_udp = len;
    let mut max_udp_end = 0usize;

    for (i, slot) in slice.iter().enumerate() {
        match &slot.socket {
            Some(Socket::Tcp(socket)) => {
                if socket.shell().leaving {
                    assert!(set.tcp.pending);
                } else {
                    tcp_seen += 1;
                }
                max_tcp_end = i + 1;
            }
            Some(Socket::Udp(_)) => {
                udp_seen += 1;
                if i < min_udp {
                    min_udp = i;
                }
                max_udp_end = i + 1;
            }
            _ => {}
        }
    }

    assert!(set.bounds.tcp_count == tcp_seen);
    assert!(set.bounds.udp_count == udp_seen);
    assert!(set.tcp.host.memory().count() <= len);
    assert!(set.bounds.tcp_end <= len);
    assert!(set.bounds.tcp_end >= max_tcp_end);
    assert!(set.bounds.udp_start <= set.bounds.udp_end);
    assert!(set.bounds.udp_end <= len);
    if set.bounds.is_udp_reverse() {
        assert!(set.bounds.udp_end == len);
    }
    if udp_seen > 0 {
        assert!(set.bounds.udp_start <= min_udp);
        assert!(set.bounds.udp_end >= max_udp_end);
    }

    // O1: SocketRows reports every TCP row inside 0..count() and none
    // outside: the set is keyed, so every TCP socket's row is seated.
    for i in 0..len {
        let is_tcp = matches!(slice[i].socket, Some(Socket::Tcp(_)));
        assert!(set.tcp.host.memory().row(i).is_some() == is_tcp);
        if i >= set.tcp.host.memory().count() {
            assert!(!is_tcp);
        }
    }

    // O1: UdpRowsRef over udp_start..udp_end matches exact UDP occupancy in
    // the active layout direction (reverse for Borrowed, forward for Owned).
    let sub = &slice[set.bounds.udp_start..set.bounds.udp_end];
    let span = set.bounds.udp_span();
    if set.bounds.is_udp_reverse() {
        let udp_ref = UdpRowsRef::<true, false>(sub, &[]);
        assert!(udp_ref.count() == span);
        for rel in 0..len {
            if rel < span {
                let abs = set.bounds.udp_rel_to_abs(rel).unwrap();
                assert!(set.bounds.udp_abs_to_rel(abs) == Some(rel));
                let is_udp = matches!(slice[abs].socket, Some(Socket::Udp(_)));
                assert!(udp_ref.row(rel).is_some() == is_udp);
            } else {
                assert!(udp_ref.row(rel).is_none());
            }
        }
    } else {
        let udp_ref = UdpRowsRef::<false, false>(sub, &[]);
        assert!(udp_ref.count() == span);
        for rel in 0..len {
            if rel < span {
                let abs = set.bounds.udp_rel_to_abs(rel).unwrap();
                assert!(set.bounds.udp_abs_to_rel(abs) == Some(rel));
                let is_udp = matches!(slice[abs].socket, Some(Socket::Udp(_)));
                assert!(udp_ref.row(rel).is_some() == is_udp);
            } else {
                assert!(udp_ref.row(rel).is_none());
            }
        }
    }
}

/// Any value of the ISN function `F()` (core's `isn_hash`, RFC 6528):
/// the socket-set laws must hold whatever the keyed hash gives, so the
/// harnesses below take a symbolic value in place of SipHash.
fn any_isn_hash(
    _key: &[u8; 32],
    _local: &fictionet_core::Address,
    _local_port: u16,
    _remote: &fictionet_core::Address,
    _remote_port: u16,
) -> u32 {
    kani::any()
}

/// Any value of the timestamp offset hash (core's `ts_offset_hash`).
fn any_ts_offset_hash(
    _key: &[u8; 32],
    _local: &fictionet_core::Address,
    _local_port: u16,
    _remote: &fictionet_core::Address,
    _remote_port: u16,
) -> u32 {
    kani::any()
}

/// Any value of the ephemeral port hash (core's `port_hash`, RFC 6056).
fn any_port_hash(
    _key: &[u8; 32],
    _local: &fictionet_core::Address,
    _remote: &fictionet_core::Address,
    _remote_port: u16,
) -> u32 {
    kani::any()
}

/// Places in the early-run table of the socket-set harnesses' TCP sockets.
/// `tcp::Socket::new` gives `EARLY_RUNS` (256) and fills them one by one, a
/// loop past the harnesses' unwind bound; the harnesses hold no early text,
/// so the table's size changes nothing they check.
#[cfg(feature = "alloc")]
const SET_EARLY_RUNS: usize = 2;

/// A closed TCP socket on `rx` and `tx`, as `tcp::Socket::new` makes it but
/// with an early-run table of `SET_EARLY_RUNS` places.
#[cfg(feature = "alloc")]
fn small_tcp_socket<'a>(rx: &'a mut [u8], tx: &'a mut [u8]) -> tcp::Socket<'a> {
    tcp::Socket::with_early(
        tcp::SocketBuffer::new(rx),
        tcp::SocketBuffer::new(tx),
        alloc::vec![Run::EMPTY; SET_EARLY_RUNS],
    )
}

/// A closed TCP socket on `rx` and `tx`: without the `alloc` feature
/// `tcp::Socket::new`'s early-run table is already the few places kept in
/// the socket.
#[cfg(not(feature = "alloc"))]
fn small_tcp_socket<'a>(rx: &'a mut [u8], tx: &'a mut [u8]) -> tcp::Socket<'a> {
    tcp::Socket::new(tcp::SocketBuffer::new(rx), tcp::SocketBuffer::new(tx))
}

fn verify_socket_set_order(first_udp: bool) {
    let mut storage = [SocketStorage::EMPTY, SocketStorage::EMPTY];
    let mut set = SocketSet::new(&mut storage[..]);
    set.tcp.key([0; 32]);

    let mut rx0 = [0u8; 4];
    let mut tx0 = [0u8; 4];
    let mut um0 = [udp::PacketMetadata::EMPTY; 1];
    let mut up0 = [0u8; 4];
    let mut um1 = [udp::PacketMetadata::EMPTY; 1];
    let mut up1 = [0u8; 4];

    let s0 = small_tcp_socket(&mut rx0[..], &mut tx0[..]);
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
    let udp_rel_initial = set.bounds.udp_abs_to_rel(udp_h.0).unwrap();

    let port_val: u16 = kani::any();
    kani::assume(port_val != 0);

    // O1: Read-after-write on SocketRows::row_mut without affecting UDP
    // slot: a passive OPEN on port `port_val` writes the row
    // (`Tcp::host_call`), and STATUS reads it back (`Tcp::status`).
    let name = match set.tcp.host.host_call(
        0,
        TcpHostCall::OpenPassive {
            row: tcp_h.0,
            local_port: port_val,
            bound: TcpBound::Any,
        },
    ) {
        TcpHostAnswer::Named(name) => name,
        _ => panic!("a passive OPEN on a closed row is named"),
    };
    assert!(set.tcp.host.memory().row(tcp_h.0).is_some());
    assert!(set.tcp.host.status(name).unwrap().local_port == port_val);
    assert!(set.tcp.host.memory().row(udp_h.0).is_none());

    // O1: Read-after-write on UdpRowsMut without affecting TCP slot.
    {
        let slice = &mut set.tcp.slots_mut().as_mut()[set.bounds.udp_start..set.bounds.udp_end];
        let mut rows = UdpRowsMut::<true, false>(slice, &mut []);
        if let Some(row) = rows.row_mut(udp_rel_initial) {
            row.port = port_val;
        }
        assert!(rows.row(udp_rel_initial).is_some());
        assert!(rows.row(udp_rel_initial).unwrap().port == port_val);
    }
    assert!(set.tcp.host.status(name).unwrap().local_port == port_val);

    // O2: Removing one socket leaves the other handle and relative index intact.
    let remove_tcp: bool = kani::any();
    if remove_tcp {
        let _ = set.remove(tcp_h);
        check_set_invariants(&set);
        assert!(set.tcp.host.memory().row(tcp_h.0).is_none());
        assert!(set.bounds.udp_abs_to_rel(udp_h.0) == Some(udp_rel_initial));
        let slice = set.tcp.slots().as_ref();
        let udp_ref =
            UdpRowsRef::<true, false>(&slice[set.bounds.udp_start..set.bounds.udp_end], &[]);
        assert!(udp_ref.row(udp_rel_initial).unwrap().port == port_val);
    } else {
        let _ = set.remove(udp_h);
        check_set_invariants(&set);
        assert!(set.tcp.host.status(name).unwrap().local_port == port_val);
    }
}

#[kani::proof]
#[kani::unwind(4)]
#[kani::stub(fictionet_core::endpoints::isn_hash, any_isn_hash)]
#[kani::stub(fictionet_core::endpoints::ts_offset_hash, any_ts_offset_hash)]
#[kani::stub(fictionet_core::endpoints::port_hash, any_port_hash)]
fn kani_socket_set_tcp_then_udp_lawful() {
    verify_socket_set_order(false);
}

#[kani::proof]
#[kani::unwind(4)]
#[kani::stub(fictionet_core::endpoints::isn_hash, any_isn_hash)]
#[kani::stub(fictionet_core::endpoints::ts_offset_hash, any_ts_offset_hash)]
#[kani::stub(fictionet_core::endpoints::port_hash, any_port_hash)]
fn kani_socket_set_udp_then_tcp_lawful() {
    verify_socket_set_order(true);
}

/// Regression proof for the N = 3 `send_error` + TCP remove + UDP re-add bug:
/// verifies O1 bounds and O2 relative-index immutability when `send_error` is
/// pending across removals and insertions.
#[kani::proof]
#[kani::unwind(5)]
#[kani::stub(fictionet_core::endpoints::isn_hash, any_isn_hash)]
#[kani::stub(fictionet_core::endpoints::ts_offset_hash, any_ts_offset_hash)]
#[kani::stub(fictionet_core::endpoints::port_hash, any_port_hash)]
fn kani_socket_set_n3_send_error_and_readd_lawful() {
    let mut storage = [
        SocketStorage::EMPTY,
        SocketStorage::EMPTY,
        SocketStorage::EMPTY,
    ];
    let mut set = SocketSet::new(&mut storage[..]);
    set.tcp.key([0; 32]);

    let mut rx0 = [0u8; 4];
    let mut tx0 = [0u8; 4];
    let mut um0 = [udp::PacketMetadata::EMPTY; 1];
    let mut up0 = [0u8; 4];
    let mut um1 = [udp::PacketMetadata::EMPTY; 1];
    let mut up1 = [0u8; 4];
    let mut um2 = [udp::PacketMetadata::EMPTY; 1];
    let mut up2 = [0u8; 4];
    let mut um3 = [udp::PacketMetadata::EMPTY; 1];
    let mut up3 = [0u8; 4];

    let s0 = small_tcp_socket(&mut rx0[..], &mut tx0[..]);
    let mut u0 = udp::Socket::new(
        udp::PacketBuffer::new(&mut um0[..], &mut up0[..]),
        udp::PacketBuffer::new(&mut um1[..], &mut up1[..]),
    );
    let mut u1 = udp::Socket::new(
        udp::PacketBuffer::new(&mut um2[..], &mut up2[..]),
        udp::PacketBuffer::new(&mut um3[..], &mut up3[..]),
    );

    let p0: u16 = kani::any();
    let p1: u16 = kani::any();
    kani::assume(p0 != 0 && p1 != 0 && p0 != p1);
    u0.row.port = p0;
    u1.row.port = p1;

    let ht = set.add(s0);
    let hu0 = set.add(u0);
    check_set_invariants(&set);
    let rel0 = set.bounds.udp_abs_to_rel(hu0.0).unwrap();

    // Simulate a pending UDP send_error referencing `rel0` and a non-zero turn.
    let pending_err: bool = kani::any();
    if pending_err {
        set.udp.send_error = Some(SendRefusal::TooLarge);
        set.udp.send_error_at = rel0;
    }

    // Remove the TCP socket while send_error may be pending, then add a 2nd UDP.
    let _ = set.remove(ht);
    check_set_invariants(&set);
    assert!(set.bounds.udp_abs_to_rel(hu0.0) == Some(rel0));

    let hu1 = set.add(u1);
    assert!(hu1 != hu0);
    check_set_invariants(&set);

    // O2: Original UDP socket kept its exact relative row index and data;
    // the new UDP socket is visible at a distinct valid relative index.
    let rel1 = set.bounds.udp_abs_to_rel(hu1.0).unwrap();
    assert!(rel0 != rel1);
    assert!(set.bounds.udp_abs_to_rel(hu0.0) == Some(rel0));

    let slice = set.tcp.slots().as_ref();
    let udp_ref = UdpRowsRef::<true, false>(&slice[set.bounds.udp_start..set.bounds.udp_end], &[]);
    assert!(udp_ref.row(rel0).unwrap().port == p0);
    assert!(udp_ref.row(rel1).unwrap().port == p1);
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

#[kani::proof]
fn kani_poll_delay_micros_no_overflow() {
    let base_micros: i64 = kani::any();
    let wake_micros: i64 = kani::any();
    let delay = poll_delay_micros(base_micros, wake_micros);
    if wake_micros <= base_micros {
        assert!(delay == 0);
    } else {
        assert!(delay > 0);
    }
}

#[kani::proof]
fn kani_udp_rows_all_modes_no_panic() {
    let mut storage = [SocketStorage::EMPTY, SocketStorage::EMPTY];
    let len: usize = kani::any();
    kani::assume(len <= 2);
    let at: usize = kani::any();

    {
        let sub = &storage[..len];
        let r00 = UdpRowsRef::<false, false>(sub, &[]);
        let r10 = UdpRowsRef::<true, false>(sub, &[]);
        let r01 = UdpRowsRef::<false, true>(sub, &[]);
        let r11 = UdpRowsRef::<true, true>(sub, &[]);
        assert!(r00.count() == len);
        assert!(r10.count() == len);
        assert!(r01.count() == len);
        assert!(r11.count() == len);
        let _ = r00.row(at);
        let _ = r10.row(at);
        let _ = r01.row(at);
        let _ = r11.row(at);
        if at >= len {
            assert!(r00.row(at).is_none());
            assert!(r10.row(at).is_none());
            assert!(r01.row(at).is_none());
            assert!(r11.row(at).is_none());
        }
    }

    {
        let mut m00 = UdpRowsMut::<false, false>(&mut storage[..len], &mut []);
        let _ = m00.row(at);
        let _ = m00.row_mut(at);
    }
    {
        let mut m10 = UdpRowsMut::<true, false>(&mut storage[..len], &mut []);
        let _ = m10.row(at);
        let _ = m10.row_mut(at);
    }
    {
        let mut m01 = UdpRowsMut::<false, true>(&mut storage[..len], &mut []);
        let _ = m01.row(at);
        let _ = m01.row_mut(at);
    }
    {
        let mut m11 = UdpRowsMut::<true, true>(&mut storage[..len], &mut []);
        let _ = m11.row(at);
        let _ = m11.row_mut(at);
    }
}

#[kani::proof]
fn kani_wire_masks_and_ip_version_no_panic() {
    let prefix: u8 = kani::any();
    let m4 = crate::wire::mask4(prefix);
    let m6 = crate::wire::mask6(prefix);
    if prefix == 0 {
        assert!(m4 == 0);
        assert!(m6 == 0);
    }
    if prefix >= 32 {
        assert!(m4 == u32::MAX);
    }
    if prefix >= 128 {
        assert!(m6 == u128::MAX);
    }

    let bytes: [u8; 4] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= 4);
    let _ = crate::wire::IpVersion::of_packet(&bytes[..len]);
}

#[kani::proof]
#[kani::unwind(10)]
fn kani_ip_addrs_and_routes_no_panic() {
    use crate::iface::{IpAddrs, Route, Routes};
    use crate::wire::{IpAddress, IpCidr, Ipv4Address};

    let mut addrs = IpAddrs::new();
    let a0: u32 = kani::any();
    let p0: u8 = kani::any();
    kani::assume(p0 <= 32);
    let _ = addrs.push(IpCidr::new(IpAddress::Ipv4(Ipv4Address::from_bits(a0)), p0));
    let (_, n4, _, n6) = addrs.split_cidrs();
    assert!(n4 == 1 && n6 == 0);

    let mut routes = Routes::new();
    let gw: u32 = kani::any();
    let has_exp: bool = kani::any();
    let exp_us: i64 = kani::any();
    let mut route = Route::new_ipv4_gateway(Ipv4Address::from_bits(gw));
    if has_exp {
        route.expires_at = Some(Instant::from_micros_const(exp_us));
    }
    routes.update(|list| {
        let _ = list.push(route);
    });
    let _ = routes.routing(&addrs);
}

#[kani::proof]
#[kani::unwind(18)]
fn kani_const_lists_and_source_v4_no_panic() {
    use crate::iface::{
        Context, IFACE_MAX_ADDR_COUNT, IFACE_MAX_ROUTE_COUNT, IpAddrs, Route, Routes,
    };
    use crate::wire::{IpAddress, IpCidr, Ipv4Address};

    let mut addrs = IpAddrs::new();
    let count: usize = kani::any();
    kani::assume(count <= IFACE_MAX_ADDR_COUNT + 2);
    for _ in 0..count {
        let bits: u32 = kani::any();
        let prefix: u8 = kani::any();
        kani::assume(prefix <= 32);
        let _ = addrs.push(IpCidr::new(
            IpAddress::Ipv4(Ipv4Address::from_bits(bits)),
            prefix,
        ));
    }
    let cx = Context {
        now: Instant::ZERO,
        device_ip_mtu: 0,
        addrs,
        routes: Routes::new(),
        tcp_key: [0; 32],
        cookie_key: None,
        ports: fictionet_core::Stream::new([0; 32]),
        due: false,
        #[cfg(feature = "socket-dns")]
        dns_stream: fictionet_core::Stream::new([0; 32]),
        #[cfg(any(feature = "socket-dhcpv4", feature = "socket-dns"))]
        dhcp_stream: fictionet_core::Stream::new([0; 32]),
    };
    let dst = Ipv4Address::from_bits(kani::any());
    let _ = cx.get_source_address_ipv4(&dst);
    let _ = addrs.pop();

    let mut routes = Routes::new();
    let rcount: usize = kani::any();
    kani::assume(rcount <= IFACE_MAX_ROUTE_COUNT + 1);
    routes.update(|list| {
        for _ in 0..rcount {
            let _ = list.push(Route::new_ipv4_gateway(Ipv4Address::from_bits(kani::any())));
        }
        let _ = list.pop();
    });
}

#[cfg(feature = "socket-dhcpv4")]
#[kani::proof]
#[kani::unwind(7)]
fn kani_dhcp_dns_servers_push_no_panic() {
    use crate::socket::dhcpv4::{DHCP_MAX_DNS_SERVER_COUNT, DnsServers};
    use crate::wire::Ipv4Address;

    let mut list = DnsServers::new();
    let count: usize = kani::any();
    kani::assume(count <= DHCP_MAX_DNS_SERVER_COUNT + 2);
    for _ in 0..count {
        let _ = list.push(Ipv4Address::from_bits(kani::any()));
    }
    assert!(list.as_slice().len() == count.min(DHCP_MAX_DNS_SERVER_COUNT));
}

#[cfg(feature = "socket-dns")]
#[kani::proof]
#[kani::unwind(17)]
fn kani_dns_query_result_push_no_panic() {
    use crate::socket::dns::{DNS_MAX_RESULT_COUNT, QueryResult};
    use crate::wire::{IpAddress, Ipv4Address};

    let mut res = QueryResult::new();
    let count: usize = kani::any();
    kani::assume(count <= DNS_MAX_RESULT_COUNT + 2);
    for _ in 0..count {
        let _ = res.push(IpAddress::Ipv4(Ipv4Address::from_bits(kani::any())));
    }
    assert!(res.as_slice().len() == count.min(DNS_MAX_RESULT_COUNT));
    let mut seen = 0usize;
    for _ in res {
        seen += 1;
    }
    assert!(seen == count.min(DNS_MAX_RESULT_COUNT));
}

#[cfg(feature = "socket-dns")]
#[kani::proof]
#[kani::unwind(17)]
fn kani_dns_socket_update_servers_no_panic() {
    use crate::socket::dns::{DNS_MAX_SERVER_COUNT, Socket as DnsSocket};
    use crate::wire::{IpAddress, Ipv4Address};

    let servers = [
        IpAddress::Ipv4(Ipv4Address::from_bits(kani::any())),
        IpAddress::Ipv4(Ipv4Address::from_bits(kani::any())),
        IpAddress::Ipv4(Ipv4Address::from_bits(kani::any())),
        IpAddress::Ipv4(Ipv4Address::from_bits(kani::any())),
        IpAddress::Ipv4(Ipv4Address::from_bits(kani::any())),
        IpAddress::Ipv4(Ipv4Address::from_bits(kani::any())),
    ];
    let len: usize = kani::any();
    kani::assume(len <= servers.len());
    let mut slots: [Option<crate::socket::dns::DnsQuery>; 0] = [];
    let mut sock = DnsSocket::new(&servers[..len], &mut slots[..]);
    assert!(sock.servers().len() == len.min(DNS_MAX_SERVER_COUNT));
    let len2: usize = kani::any();
    kani::assume(len2 <= servers.len());
    sock.update_servers(&servers[..len2]);
    assert!(sock.servers().len() == len2.min(DNS_MAX_SERVER_COUNT));
}

// The storage laws of the run tables and the UDP views, clause by clause
// (`crate::storage::laws`; `SocketRows`'s are in `socket/tcp/rows.rs`).
// The bound is in each harness name: `lenN` elements, `slotsN` places in
// the set's storage, `keptK` sockets the set keeps.

use core::mem::ManuallyDrop;

use fictionet_layer_tcp::Run;

use super::{Service, ServiceSocket, UdpQueues};
use crate::socket::tcp::RunTable;
use crate::storage::laws::{
    Whole, rows_empty_write_back_keeps, rows_none_from_count, rows_row_mut_reads_row,
    rows_write_back_reads_back, shape, slice_lawful,
};

/// The buffers one slot's socket may take.
struct Bufs {
    rx: [u8; 1],
    tx: [u8; 1],
    rx_meta: [udp::PacketMetadata; 1],
    rx_payload: [u8; 1],
    tx_meta: [udp::PacketMetadata; 1],
    tx_payload: [u8; 1],
}

impl Bufs {
    const NEW: Self = Self {
        rx: [0; 1],
        tx: [0; 1],
        rx_meta: [udp::PacketMetadata::EMPTY; 1],
        rx_payload: [0; 1],
        tx_meta: [udp::PacketMetadata::EMPTY; 1],
        tx_payload: [0; 1],
    };
}

/// A UDP socket on `bufs` bound to a symbolic port.
fn udp_socket(bufs: &mut Bufs) -> udp::Socket<'_> {
    let mut socket = udp::Socket::new(
        udp::PacketBuffer::new(&mut bufs.rx_meta[..], &mut bufs.rx_payload[..]),
        udp::PacketBuffer::new(&mut bufs.tx_meta[..], &mut bufs.tx_payload[..]),
    );
    socket.row.port = kani::any();
    socket
}

// ---- `RunTable`: a TCP row's run tables ----

/// A run of symbolic positions.
#[allow(
    unsafe_code,
    reason = "a run is two u64 positions; every pair of octet patterns is one"
)]
fn any_run() -> Run {
    let positions: [u64; 2] = kani::any();
    // SAFETY: `Run` is two `u64` fields, so the octets of any two `u64`s
    // are a valid `Run`; `positions` is as large and as aligned.
    unsafe { core::ptr::read(positions.as_ptr().cast::<Run>()) }
}

#[cfg(feature = "alloc")]
#[kani::proof]
#[kani::unwind(17)]
fn run_table_len4_slice_lawful() {
    let runs = [any_run(), any_run(), any_run(), any_run()];
    let len: usize = kani::any_where(|n: &usize| *n <= 4);
    let mut table: RunTable = runs[..len].to_vec();
    let new = [any_run(), any_run(), any_run(), any_run()];
    slice_lawful(&mut table, &new);
}

#[cfg(not(feature = "alloc"))]
#[kani::proof]
#[kani::unwind(17)]
fn run_table_inline_slice_lawful() {
    let mut table: RunTable = core::array::from_fn(|_| any_run());
    let new: RunTable = core::array::from_fn(|_| any_run());
    slice_lawful(&mut table, &new);
}

// ---- `UdpRowsMut`, `UdpRowsRef`: the UDP layer's rows in the set ----

/// Places in the set's storage for the UDP harnesses.
const UDP_SLOTS: usize = 2;
/// Sockets the set keeps, for the UDP harnesses.
const KEPT: usize = 1;

/// What a slot shows the UDP rows: its kind (none, a UDP socket, another),
/// where its row is, and the row's port.
fn udp_slot(s: &SocketStorage<'_>) -> (u8, usize, u16) {
    match &s.socket {
        None => (0, 0, 0),
        Some(Socket::Udp(socket)) => (1, core::ptr::from_ref(&socket.row).addr(), socket.row.port),
        Some(_) => (2, 0, 0),
    }
}

/// What a kept socket shows the UDP rows: where its row is, the row's port,
/// and what it serves.
fn kept_slot(s: &ServiceSocket<'_>) -> (usize, u16, bool) {
    (
        core::ptr::from_ref(&s.socket.row).addr(),
        s.socket.row.port,
        s.service == Service::Free,
    )
}

/// A UDP row's port.
const fn port(row: &UdpQueues<'_>) -> u16 {
    row.port
}

/// The state of a UDP view: its slots and its kept sockets as the rows show
/// them.
type UdpWas = (
    (usize, usize, [(u8, usize, u16); UDP_SLOTS]),
    (usize, usize, [(usize, u16, bool); KEPT]),
);

impl<const REV: bool, const AUX: bool> Whole for UdpRowsMut<'_, '_, REV, AUX> {
    type Was = UdpWas;
    fn keep(&self) -> Self::Was {
        (
            shape(&*self.0, udp_slot, (0, 0, 0)),
            shape(&*self.1, kept_slot, (0, 0, false)),
        )
    }
}

impl<const REV: bool, const AUX: bool> Whole for UdpRowsRef<'_, '_, REV, AUX> {
    type Was = UdpWas;
    fn keep(&self) -> Self::Was {
        (
            shape(&*self.0, udp_slot, (0, 0, 0)),
            shape(&*self.1, kept_slot, (0, 0, false)),
        )
    }
}

/// A slot of a kind chosen symbolically: empty, a UDP socket or a TCP
/// socket.
fn any_udp_slot(bufs: &mut Bufs) -> SocketStorage<'_> {
    let kind: u8 = kani::any_where(|k: &u8| *k < 3);
    let socket = match kind {
        0 => return SocketStorage::EMPTY,
        1 => Socket::Udp(udp_socket(bufs)),
        _ => Socket::Tcp(tcp::Socket::new(
            tcp::SocketBuffer::new(&mut bufs.rx[..]),
            tcp::SocketBuffer::new(&mut bufs.tx[..]),
        )),
    };
    SocketStorage {
        socket: Some(socket),
    }
}

/// A UDP socket the set keeps.
fn any_kept(bufs: &mut Bufs) -> ServiceSocket<'_> {
    ServiceSocket {
        socket: udp_socket(bufs),
        service: Service::Free,
    }
}

/// `$slots`, `$kept`: up to `UDP_SLOTS` slots of kinds chosen symbolically
/// and up to `KEPT` kept UDP sockets, the counts symbolic. They are never
/// dropped: a slot's drop glue covers every kind of socket, and Kani cannot
/// bound the loops of the kinds never made.
macro_rules! udp_storage {
    ($slots:ident, $kept:ident) => {
        let mut b0 = Bufs::NEW;
        let mut b1 = Bufs::NEW;
        let mut k0 = Bufs::NEW;
        let mut storage = ManuallyDrop::new([any_udp_slot(&mut b0), any_udp_slot(&mut b1)]);
        let mut kept = ManuallyDrop::new([any_kept(&mut k0)]);
        let n: usize = kani::any_where(|n: &usize| *n <= UDP_SLOTS);
        let k: usize = kani::any_where(|k: &usize| *k <= KEPT);
        let $slots = &mut storage[..n];
        let $kept = &mut kept[..k];
    };
}

/// The four `RowsLawful` harnesses of `UdpRowsMut::<REV, AUX>`.
macro_rules! udp_rows_mut_lawful {
    ($rev:literal, $aux:literal, $reads:ident, $write:ident, $none:ident, $keeps:ident) => {
        #[kani::proof]
        fn $reads() {
            udp_storage!(slots, kept);
            let mut rows = UdpRowsMut::<$rev, $aux>(slots, kept);
            rows_row_mut_reads_row(&mut rows, kani::any());
        }

        #[kani::proof]
        fn $write() {
            let mut fresh = Bufs::NEW;
            udp_storage!(slots, kept);
            let new = udp_socket(&mut fresh).row;
            let mut rows = UdpRowsMut::<$rev, $aux>(slots, kept);
            rows_write_back_reads_back(&mut rows, kani::any(), kani::any(), new, port);
        }

        #[kani::proof]
        fn $none() {
            udp_storage!(slots, kept);
            let rows = UdpRowsMut::<$rev, $aux>(slots, kept);
            rows_none_from_count(&rows, kani::any());
        }

        #[kani::proof]
        fn $keeps() {
            udp_storage!(slots, kept);
            let mut rows = UdpRowsMut::<$rev, $aux>(slots, kept);
            rows_empty_write_back_keeps(&mut rows, kani::any());
        }
    };
}

/// The four `RowsLawful` harnesses of `UdpRowsRef::<REV, AUX>`. The view
/// reads only: its `row_mut` gives no row, so the first clause (`row` and
/// `row_mut` read the same row) fails wherever a UDP row is, and its
/// harness says so (`should_panic`, named `_fails`); the second clause
/// holds with no row ever written.
macro_rules! udp_rows_ref_lawful {
    ($rev:literal, $aux:literal, $reads:ident, $write:ident, $none:ident, $keeps:ident) => {
        #[kani::proof]
        #[kani::should_panic]
        fn $reads() {
            udp_storage!(slots, kept);
            let mut rows = UdpRowsRef::<$rev, $aux>(slots, kept);
            rows_row_mut_reads_row(&mut rows, kani::any());
        }

        #[kani::proof]
        fn $write() {
            let mut fresh = Bufs::NEW;
            udp_storage!(slots, kept);
            let new = udp_socket(&mut fresh).row;
            let mut rows = UdpRowsRef::<$rev, $aux>(slots, kept);
            rows_write_back_reads_back(&mut rows, kani::any(), kani::any(), new, port);
        }

        #[kani::proof]
        fn $none() {
            udp_storage!(slots, kept);
            let rows = UdpRowsRef::<$rev, $aux>(slots, kept);
            rows_none_from_count(&rows, kani::any());
        }

        #[kani::proof]
        fn $keeps() {
            udp_storage!(slots, kept);
            let mut rows = UdpRowsRef::<$rev, $aux>(slots, kept);
            rows_empty_write_back_keeps(&mut rows, kani::any());
        }
    };
}

udp_rows_mut_lawful!(
    false,
    false,
    udp_rows_mut_fwd_slots2_rows_row_mut_reads_row,
    udp_rows_mut_fwd_slots2_rows_write_back_reads_back,
    udp_rows_mut_fwd_slots2_rows_none_from_count,
    udp_rows_mut_fwd_slots2_rows_empty_write_back_keeps
);
udp_rows_mut_lawful!(
    true,
    false,
    udp_rows_mut_rev_slots2_rows_row_mut_reads_row,
    udp_rows_mut_rev_slots2_rows_write_back_reads_back,
    udp_rows_mut_rev_slots2_rows_none_from_count,
    udp_rows_mut_rev_slots2_rows_empty_write_back_keeps
);
udp_rows_mut_lawful!(
    false,
    true,
    udp_rows_mut_fwd_aux_slots2_kept1_rows_row_mut_reads_row,
    udp_rows_mut_fwd_aux_slots2_kept1_rows_write_back_reads_back,
    udp_rows_mut_fwd_aux_slots2_kept1_rows_none_from_count,
    udp_rows_mut_fwd_aux_slots2_kept1_rows_empty_write_back_keeps
);
udp_rows_mut_lawful!(
    true,
    true,
    udp_rows_mut_rev_aux_slots2_kept1_rows_row_mut_reads_row,
    udp_rows_mut_rev_aux_slots2_kept1_rows_write_back_reads_back,
    udp_rows_mut_rev_aux_slots2_kept1_rows_none_from_count,
    udp_rows_mut_rev_aux_slots2_kept1_rows_empty_write_back_keeps
);
udp_rows_ref_lawful!(
    false,
    false,
    udp_rows_ref_fwd_slots2_rows_row_mut_reads_row_fails,
    udp_rows_ref_fwd_slots2_rows_write_back_reads_back,
    udp_rows_ref_fwd_slots2_rows_none_from_count,
    udp_rows_ref_fwd_slots2_rows_empty_write_back_keeps
);
udp_rows_ref_lawful!(
    true,
    false,
    udp_rows_ref_rev_slots2_rows_row_mut_reads_row_fails,
    udp_rows_ref_rev_slots2_rows_write_back_reads_back,
    udp_rows_ref_rev_slots2_rows_none_from_count,
    udp_rows_ref_rev_slots2_rows_empty_write_back_keeps
);
udp_rows_ref_lawful!(
    false,
    true,
    udp_rows_ref_fwd_aux_slots2_kept1_rows_row_mut_reads_row_fails,
    udp_rows_ref_fwd_aux_slots2_kept1_rows_write_back_reads_back,
    udp_rows_ref_fwd_aux_slots2_kept1_rows_none_from_count,
    udp_rows_ref_fwd_aux_slots2_kept1_rows_empty_write_back_keeps
);
udp_rows_ref_lawful!(
    true,
    true,
    udp_rows_ref_rev_aux_slots2_kept1_rows_row_mut_reads_row_fails,
    udp_rows_ref_rev_aux_slots2_kept1_rows_write_back_reads_back,
    udp_rows_ref_rev_aux_slots2_kept1_rows_none_from_count,
    udp_rows_ref_rev_aux_slots2_kept1_rows_empty_write_back_keeps
);

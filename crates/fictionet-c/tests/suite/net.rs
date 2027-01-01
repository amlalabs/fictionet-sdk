//! A network's life through the C calls: its memory, making and
//! destroying it, polling, the interface, and the error messages.

use std::ffi::CStr;
use std::ptr;

use super::common::{
    Host, OK, Queue, Shared, TCP, UDP, Wire, c, config, groups, ipv4, limits, loopback,
};
use fictionet_c::types::{
    Cidr, Device, FAMILY_IPV4, FAMILY_IPV6, Ip, Limits, TcpBuffers, TcpGroup, UdpBuffers, UdpGroup,
};
use fictionet_c::*;

/// More TCP sockets than any memory holds.
const HUGE: &[TcpGroup] = &[TcpGroup {
    count: usize::MAX,
    ..TCP
}];
/// Queues shorter than a datagram.
const SHORT: &[UdpGroup] = &[UdpGroup {
    buffers: UdpBuffers {
        datagrams: 4,
        bytes: 10,
    },
    ..UDP
}];

/// The octets `limits` needs.
fn size_of(limits: &Limits) -> Result<usize, i32> {
    let mut size = 0;
    // SAFETY: both pointers are to live locals.
    match unsafe { fnet_layout(limits, &raw mut size) } {
        OK => Ok(size),
        e => Err(e),
    }
}

/// A device on a fresh loopback, and its queue and wire.
fn device() -> (Device, Shared<Wire>, Shared<Queue>) {
    let (w, q) = loopback();
    (w.device(), w, q)
}

/// `fnet_new` on `memory` with these settings.
fn make(
    memory: &mut [u8],
    cfg: &types::Config,
    limits: &Limits,
    device: &Device,
) -> (i32, *mut Net) {
    let mut net = ptr::null_mut();
    // SAFETY: every pointer is to a live local; the memory outlives the
    // network in each test.
    let r = unsafe {
        fnet_new(
            memory.as_mut_ptr(),
            memory.len(),
            cfg,
            limits,
            device,
            0,
            &raw mut net,
        )
    };
    (r, net)
}

#[test]
fn layout_grows_with_limits_and_refuses_bad_ones() {
    let none = Limits::default();
    let small = size_of(&none).unwrap();
    let more = size_of(&limits()).unwrap();
    assert!(more > small);
    let bad = groups(&[TCP], SHORT);
    assert_eq!(size_of(&bad), Err(c(Code::Layout)));
    for (packet_bytes, icmp_messages) in [(67, 0), (0, 3)] {
        let bad = Limits {
            packet_bytes,
            icmp_messages,
            ..limits()
        };
        assert_eq!(size_of(&bad), Err(c(Code::Layout)));
    }
    let huge = groups(HUGE, &[UDP]);
    assert_eq!(size_of(&huge), Err(c(Code::Layout)));
    unsafe {
        assert_eq!(fnet_layout(ptr::null(), &mut 0), c(Code::Null));
        assert_eq!(fnet_layout(&raw const none, ptr::null_mut()), c(Code::Null));
        let missing = Limits { tcp_len: 1, ..none };
        assert_eq!(fnet_layout(&raw const missing, &mut 0), c(Code::Null));
    }
}

/// 0 is the default of either: as many messages as `fictionet-net` keeps by
/// default, and packets of up to 1500.
#[test]
fn layout_follows_the_packets_and_the_messages() {
    let rust = fictionet_net::Limits::new();
    let messages = [4, 16]
        .into_iter()
        .find(|&count| rust == rust.icmp_messages(count))
        .unwrap();
    let of = |packet_bytes, icmp_messages| {
        let limits = Limits {
            packet_bytes,
            icmp_messages,
            ..Limits::default()
        };
        size_of(&limits).unwrap()
    };
    assert_eq!(of(0, 0), of(1500, messages));
    assert_eq!(of(0, 32) - of(0, 16), 2 * (of(0, 16) - of(0, 8)));
    assert!(of(0, 4) < of(0, 16) && of(0, 0) < of(9000, 0));
}

/// Longer queues cost what they cost in Rust: the network has as many places for
/// neighbors as there, whichever of the groups has the longest queue. A group of no
/// sockets has none.
#[test]
fn layout_follows_the_queues_of_the_sockets_there_are() {
    const LONG: UdpBuffers = UdpBuffers {
        datagrams: 1024,
        bytes: 4096,
    };
    const fn group(count: usize, buffers: UdpBuffers) -> UdpGroup {
        UdpGroup { count, buffers }
    }
    let (dev, _w, _q) = device();
    let short = UDP.buffers;
    let size = |udp: &[UdpGroup]| {
        let limits = Limits {
            udp: udp.as_ptr(),
            udp_len: udp.len(),
            ..groups(&[TCP], &[])
        };
        let c = size_of(&limits).unwrap();
        let mut memory = vec![0; c];
        let (r, mut net) = make(&mut memory, &config(1), &limits, &dev);
        assert_eq!(r, OK);
        // SAFETY: the network was just made.
        assert_eq!(unsafe { fnet_destroy(&raw mut net) }, OK);
        let udp: Vec<_> = udp
            .iter()
            .map(|g| {
                let buffers = fictionet_net::socket::udp::UdpBuffers::new()
                    .datagrams(g.buffers.datagrams)
                    .bytes(g.buffers.bytes);
                (g.count, buffers)
            })
            .collect();
        let tcp = fictionet_net::socket::tcp::TcpBuffers::new()
            .receive_bytes(TCP.buffers.receive_bytes)
            .send_bytes(TCP.buffers.send_bytes);
        let tcp = [(TCP.count, tcp)];
        let rust = fictionet_net::Limits::new().tcp(&tcp).udp(&udp);
        c - rust.memory_bytes()
    };
    for udp in [
        vec![group(0, LONG)],
        vec![group(2, LONG)],
        vec![group(2, short), group(0, LONG)],
        vec![group(0, LONG), group(1, short)],
        vec![group(2, short), group(3, LONG), group(0, LONG)],
        vec![group(2, short), group(1, LONG), group(2, LONG)],
    ] {
        // What C keeps beside Rust follows how many groups and sockets there are.
        let plain: Vec<_> = udp.iter().map(|g| group(g.count, short)).collect();
        assert_eq!(size(&udp), size(&plain));
    }
}

#[test]
fn new_on_any_alignment_and_destroy() {
    let (dev, _w, _q) = device();
    let size = size_of(&limits()).unwrap();
    let mut memory = vec![0u8; size + 1];
    // One octet in: memory of any alignment will do.
    let (r, mut net) = make(&mut memory[1..], &config(1), &limits(), &dev);
    assert_eq!(r, OK);
    assert!(!net.is_null());
    let kept = net;
    unsafe {
        assert_eq!(fnet_poll(net, &raw const dev, 0, ptr::null_mut()), OK);
        assert_eq!(fnet_destroy(&raw mut net), OK);
        assert!(net.is_null(), "destroy clears the pointer");
        assert_eq!(fnet_destroy(&raw mut net), c(Code::Null));
        assert_eq!(fnet_destroy(ptr::null_mut()), c(Code::Null));
        // A copy of the destroyed network's pointer is refused.
        let mut delay = 0;
        assert_eq!(fnet_poll_delay(kept, 0, &raw mut delay), c(Code::Argument));
    }
    // The memory serves another network.
    let (r, mut again) = make(&mut memory[1..], &config(1), &limits(), &dev);
    assert_eq!(r, OK);
    unsafe {
        assert_eq!(fnet_destroy(&raw mut again), OK);
    }
}

#[test]
fn new_refuses_what_it_cannot_take() {
    let (dev, _w, _q) = device();
    let l = limits();
    let size = size_of(&l).unwrap();
    let mut memory = vec![0u8; size];
    let short = make(&mut memory[..size - 1], &config(1), &l, &dev).0;
    assert_eq!(short, c(Code::Memory));
    let mut bad_medium = dev;
    bad_medium.medium = 9;
    assert_eq!(
        make(&mut memory, &config(1), &l, &bad_medium).0,
        c(Code::Argument)
    );
    let mut no_send = dev;
    no_send.send = None;
    assert_eq!(
        make(&mut memory, &config(1), &l, &no_send).0,
        c(Code::Argument)
    );
    let mut tiny_mtu = dev;
    tiny_mtu.mtu = 20;
    assert_eq!(
        make(&mut memory, &config(1), &l, &tiny_mtu).0,
        c(Code::Device)
    );
    // With more than one of them wrong, the device is told first, then the
    // limits, then the memory.
    let bad = groups(&[TCP], SHORT);
    for (packet_bytes, icmp_messages) in [(67, 0), (0, 3)] {
        let bad = Limits {
            packet_bytes,
            icmp_messages,
            ..limits()
        };
        assert_eq!(size_of(&bad), Err(c(Code::Layout)));
    }
    let huge = groups(HUGE, &[UDP]);
    for limits in [l, bad, huge] {
        let r = make(&mut memory[..1], &config(1), &limits, &tiny_mtu).0;
        assert_eq!(r, c(Code::Device));
    }
    for limits in [bad, huge] {
        let r = make(&mut memory[..1], &config(1), &limits, &dev).0;
        assert_eq!(r, c(Code::Layout));
    }
}

/// `fnet_layout` says what `fnet_new` takes, no octet more, whatever the
/// groups are.
#[test]
fn the_size_of_several_groups_is_exact() {
    const fn tcp(count: usize, receive_bytes: usize, send_bytes: usize) -> TcpGroup {
        TcpGroup {
            count,
            buffers: TcpBuffers {
                receive_bytes,
                send_bytes,
            },
        }
    }
    const fn udp(count: usize, datagrams: usize, bytes: usize) -> UdpGroup {
        UdpGroup {
            count,
            buffers: UdpBuffers { datagrams, bytes },
        }
    }
    const LIMITS: [Limits; 4] = [
        groups(&[tcp(1, 1, 2), tcp(3, 9000, 0), tcp(0, 77, 77)], &[]),
        groups(&[], &[udp(2, 100, 1500), udp(1, 1, 9000), udp(1, 3, 2000)]),
        groups(
            &[tcp(2, 65_536, 100), tcp(90, 10, 10)],
            &[udp(1, 1, 1500), udp(0, 200, 4000)],
        ),
        Limits {
            tcp_resets: 9,
            neighbors: 5,
            ..groups(&[tcp(1, 0, 0), tcp(1, 10, 10)], &[udp(1, 70, 1500)])
        },
    ];
    let (dev, _w, _q) = device();
    for limits in LIMITS {
        let size = size_of(&limits).unwrap();
        let mut memory = vec![0u8; size];
        let (r, mut net) = make(&mut memory, &config(1), &limits, &dev);
        assert_eq!(r, OK);
        assert_eq!(unsafe { fnet_destroy(&raw mut net) }, OK);
        let short = make(&mut memory[..size - 1], &config(1), &limits, &dev).0;
        assert_eq!(short, c(Code::Memory));
    }
}

#[test]
fn new_refuses_null_pointers() {
    let (dev, _w, _q) = device();
    let (l, cfg) = (limits(), config(1));
    let size = size_of(&l).unwrap();
    let mut memory = vec![0u8; size];
    let m = memory.as_mut_ptr();
    let mut net = ptr::null_mut();
    let null = c(Code::Null);
    unsafe {
        assert_eq!(
            fnet_new(
                ptr::null_mut(),
                size,
                &raw const cfg,
                &raw const l,
                &raw const dev,
                0,
                &raw mut net
            ),
            null
        );
        assert_eq!(
            fnet_new(
                m,
                size,
                ptr::null(),
                &raw const l,
                &raw const dev,
                0,
                &raw mut net
            ),
            null
        );
        assert_eq!(
            fnet_new(
                m,
                size,
                &raw const cfg,
                ptr::null(),
                &raw const dev,
                0,
                &raw mut net
            ),
            null
        );
        assert_eq!(
            fnet_new(
                m,
                size,
                &raw const cfg,
                &raw const l,
                ptr::null(),
                0,
                &raw mut net
            ),
            null
        );
        assert_eq!(
            fnet_new(
                m,
                size,
                &raw const cfg,
                &raw const l,
                &raw const dev,
                0,
                ptr::null_mut()
            ),
            null
        );
    }
    assert!(net.is_null(), "nothing written on a refusal");
}

#[test]
fn poll_and_delay() {
    let (mut h, _q) = Host::looped(1, &limits());
    let mut changed = 9;
    let mut delay = 0;
    unsafe {
        assert_eq!(
            fnet_poll(h.net, &raw const h.device, 0, &raw mut changed),
            OK
        );
        assert!(changed <= 1);
        assert_eq!(
            fnet_poll(h.net, ptr::null(), 0, ptr::null_mut()),
            c(Code::Null)
        );
        assert_eq!(
            fnet_poll(ptr::null_mut(), &raw const h.device, 0, ptr::null_mut()),
            c(Code::Null)
        );
        assert_eq!(fnet_poll_delay(h.net, 0, &raw mut delay), OK);
        assert!(delay >= -1);
        assert_eq!(fnet_poll_delay(h.net, 0, ptr::null_mut()), c(Code::Null));
    }
    assert_eq!(h.poll(1), OK);
}

/// An IPv6 address of the interface.
const V6: Ip = Ip {
    family: FAMILY_IPV6,
    bytes: [0xfd, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
};

/// `addr/prefix_len`.
const fn cidr(addr: Ip, prefix_len: u8) -> Cidr {
    Cidr { addr, prefix_len }
}

#[test]
fn a_ninth_address_is_an_address_error_and_keeps_the_old_list() {
    let (h, _q) = Host::looped(1, &limits());
    let v4 = |n| cidr(ipv4(10, 0, 0, n), 24);
    let v6 = |n| {
        let mut ip = V6;
        ip.bytes[15] = n;
        cidr(ip, 64)
    };
    let mut list = [
        v4(1),
        v4(2),
        v4(3),
        v4(4),
        v6(1),
        v6(2),
        v6(3),
        v6(4),
        v4(5),
    ];
    let local = super::common::endpoint(list[0].addr, 7000);
    let mut socket = types::UdpSocket::default();
    // SAFETY: all pointers are to live locals or the host's network.
    unsafe {
        assert_eq!(fnet_set_addresses(h.net, list.as_ptr(), 8), OK);
        list[0] = v4(6);
        let code = fnet_set_addresses(h.net, list.as_ptr(), list.len());
        assert_eq!(code, c(Code::Address));
        let bound = fnet_bind_udp(
            h.net,
            &raw const local,
            &UDP.buffers,
            ptr::null(),
            &raw mut socket,
        );
        assert_eq!(bound, OK, "the first address is still local");
    }
}

#[test]
fn addresses() {
    let (h, _q) = Host::looped(1, &limits());
    let good = [cidr(ipv4(10, 0, 0, 5), 24), cidr(V6, 64)];
    let unknown = cidr(
        Ip {
            family: 5,
            bytes: [0; 16],
        },
        8,
    );
    unsafe {
        assert_eq!(fnet_set_addresses(h.net, good.as_ptr(), 2), OK);
        let r = fnet_set_addresses(h.net, &cidr(ipv4(127, 0, 0, 1), 8), 1);
        assert_eq!(r, c(Code::Address));
        let r = fnet_set_addresses(h.net, &cidr(ipv4(10, 0, 0, 5), 33), 1);
        assert_eq!(r, c(Code::PrefixTooLong));
        assert_eq!(
            fnet_set_addresses(h.net, &raw const unknown, 1),
            c(Code::Argument)
        );
        assert_eq!(fnet_set_addresses(h.net, ptr::null(), 1), c(Code::Null));
        assert_eq!(
            fnet_set_addresses(h.net, ptr::null(), 0),
            OK,
            "no addresses at all"
        );
        assert_eq!(fnet_set_addresses(h.net, good.as_ptr(), 1), OK);
    }
}

#[test]
fn routes_and_groups() {
    let (h, _q) = Host::looped(1, &limits());
    let group = ipv4(224, 0, 0, 251);
    let mut joined = 0;
    unsafe {
        assert_eq!(fnet_set_default_route(h.net, &ipv4(10, 0, 0, 254)), OK);
        assert_eq!(fnet_set_default_route(h.net, &V6), OK);
        assert_eq!(fnet_set_default_route(h.net, ptr::null()), c(Code::Null));
        assert_eq!(fnet_remove_default_route(h.net, FAMILY_IPV4), OK);
        assert_eq!(fnet_remove_default_route(h.net, FAMILY_IPV6), OK);
        assert_eq!(fnet_remove_default_route(h.net, 3), c(Code::Argument));
        assert_eq!(
            fnet_join_multicast(h.net, &raw const group, &raw mut joined),
            OK
        );
        assert_eq!(joined, 1);
        assert_eq!(
            fnet_leave_multicast(h.net, &raw const group, ptr::null_mut()),
            OK
        );
        assert_eq!(
            fnet_leave_multicast(h.net, &raw const group, &raw mut joined),
            OK
        );
        assert_eq!(joined, 0, "no longer joined");
        let r = fnet_join_multicast(h.net, ptr::null(), &raw mut joined);
        assert_eq!(r, c(Code::Null));
    }
}

#[test]
fn every_code_has_a_message() {
    for code in c(Code::Busy)..=0 {
        let m = unsafe { CStr::from_ptr(fnet_error_message(code)) };
        assert!(!m.is_empty());
        assert_ne!(m, c"unknown error", "code {code}");
    }
    let m = unsafe { CStr::from_ptr(fnet_error_message(-1000)) };
    assert_eq!(m, c"unknown error");
    let m = unsafe { CStr::from_ptr(fnet_error_message(c(Code::Busy))) };
    assert_eq!(m, c"a buffer is out, or the network is polling");
    assert_eq!(FAMILY_IPV4, 4);
}

#[test]
fn a_loopback_gateway_is_refused_through_the_c_api() {
    let (h, _q) = Host::looped(1, &limits());
    let loopback6 = Ip {
        family: FAMILY_IPV6,
        bytes: 1u128.to_be_bytes(),
    };
    unsafe {
        assert_eq!(
            fnet_set_default_route(h.net, &ipv4(127, 0, 0, 1)),
            c(Code::Router)
        );
        assert_eq!(
            fnet_set_default_route(h.net, &raw const loopback6),
            c(Code::Router)
        );
    }
}

#[test]
fn accept_checks_the_listener_even_without_a_free_record() {
    let (wire, _q) = loopback();
    let h = Host::new(wire, 1, &Limits::default());
    let mut stream = types::TcpStream::default();
    // SAFETY: the network and output are live.
    let code = unsafe { fnet_accept(h.net, types::TcpListener::default(), &raw mut stream) };
    assert_eq!(code, c(Code::InvalidHandle));
}

#[test]
fn receive_rejects_an_impossible_capacity_before_looking_up_the_socket() {
    let (wire, _q) = loopback();
    let h = Host::new(wire, 1, &Limits::default());
    let mut byte = 0xa5;
    let mut n = 7;
    // SAFETY: a capacity past the slice limit is refused without opening the buffer.
    let code = unsafe {
        fnet_tcp_recv(
            h.net,
            types::TcpStream::default(),
            &raw mut byte,
            usize::MAX,
            &raw mut n,
        )
    };
    assert_eq!(code, c(Code::InvalidCount));
    assert_eq!((byte, n), (0xa5, 7));
}

#[test]
fn impossible_arrays_are_refused_before_the_first_element() {
    let (dev, wire, _q) = device();
    let h = Host::new(wire, 1, &Limits::default());
    let mut byte = 0;
    let mut other = ptr::null_mut();
    let cidr = Cidr {
        addr: ipv4(10, 0, 0, 2),
        prefix_len: 24,
    };
    let count = isize::MAX as usize / std::mem::size_of::<Cidr>() + 1;
    // SAFETY: neither count fits a slice, so neither pointer is used.
    unsafe {
        let r = fnet_new(
            &raw mut byte,
            usize::MAX,
            &config(1),
            &Limits::default(),
            &raw const dev,
            0,
            &raw mut other,
        );
        assert_eq!(r, c(Code::InvalidCount));
        assert!(other.is_null());
        assert_eq!(
            fnet_set_addresses(h.net, &raw const cidr, count),
            c(Code::InvalidCount)
        );
    }
}

#[test]
fn an_unaligned_network_is_refused_before_reading_it() {
    let (wire, _q) = loopback();
    let h = Host::new(wire, 1, &Limits::default());
    let unaligned = h.net.wrapping_byte_add(1);
    // SAFETY: the check uses the address alone.
    assert_eq!(unsafe { fnet_cancel(unaligned) }, c(Code::Argument));
}

#[test]
fn a_frame_too_long_for_a_slice_is_given_back_unread() {
    use std::ffi::c_void;
    unsafe extern "C" fn receive(_: *mut c_void, _: u64, len: *mut usize) -> *const u8 {
        // SAFETY: the call supplies a place for the length.
        unsafe { len.write(usize::MAX) };
        b"".as_ptr()
    }
    unsafe extern "C" fn release(user: *mut c_void) {
        // SAFETY: this device belongs to the test's wire.
        unsafe { (*user.cast::<Wire>()).reentered.push(1) };
    }
    let (wire, _q) = loopback();
    let mut h = Host::new(wire, 1, &Limits::default());
    h.device.receive = Some(receive);
    h.device.release = Some(release);
    assert_eq!(h.poll(0), OK);
    assert_eq!(h.wire.reentered, [1]);
}

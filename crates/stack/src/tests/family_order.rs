//! The fused transport paths ask IP before the link, as the layers do.
//!
//! In the joined stack a transport's unit goes to IP's `header` first,
//! and only a header IP answers `Now` goes to the link's (`Layer::header`
//! of the link refuses a family it cannot carry, `Never(LocalNetwork)`).
//! Each test drives the fused entrance and, on a second stack built the
//! same way, the layers one at a time in that order, and compares the
//! answers.

extern crate std;

use fictionet_core::Address;
use fictionet_core::layer::{Layer, Sending};
use fictionet_interface_datagrams_with_ports::{BindOutcome, BindRequest, SendRequest, ToUdp};
use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall};
use fictionet_layer_ip::{Cidr4, Cidr6, NO_CIDR4, NO_CIDR6};
use fictionet_layer_link::Medium as LinkMedium;
use fictionet_layer_tcp::{
    Arenas as TcpArenas, Config as TcpConfig, Conn, EARLY_RUNS, Memory as TcpMemory, NO_RESET,
    Owed as TcpOwed, RESETS, Run, Tcp, runs_for,
};
use fictionet_layer_udp::{
    Addresses, Arenas as UdpArenas, Bootstrap, Config as UdpConfig, HostConfig, MIN_RECEIVE_BUFFER,
    Memory as UdpMemory, Meta, Queue, Socket, SourceCheck, Udp, layout,
};
use std::{vec, vec::Vec};

use crate::{HostStack, IFACE_MAX_ADDR_COUNT, Routing, TcpIpStep, UdpIpStep};

struct Streams;
impl TcpMemory for Streams {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = [TcpOwed; RESETS];
}

type UdpRow = Socket<Vec<Meta>, Vec<u8>>;
struct Datagrams;
impl UdpMemory for Datagrams {
    type Meta = Vec<Meta>;
    type Payload = Vec<u8>;
    type Rows = Vec<UdpRow>;
    type Addresses = Addresses;
    const BOOTSTRAP: Bootstrap = Bootstrap::Off;
}

const BUF: usize = 8192;
const MAC: [u8; 6] = [2, 0, 0, 0, 0, 1];
const ME4: u32 = 0x0a00_0001;
const ME6: u128 = 0xfd00_0000_0000_0000_0000_0000_0000_0001;
const YOU6: u128 = 0xfd00_0000_0000_0000_0000_0000_0000_0002;
const PORT: u16 = 5000;

fn sources() -> fictionet_layer_link::Sources {
    fictionet_layer_link::Sources {
        nd: fictionet_core::NdSource::new([1; 32]),
        dad: fictionet_core::DadSource::new([2; 32]),
    }
}

/// A stack on `medium` holding `10.0.0.1/24` and, when `v6`, `fd00::1/64`,
/// with no route besides the prefixes, on a device of IP MTU `mtu`.
fn stack_mtu(medium: LinkMedium, v6: bool, mtu: usize) -> HostStack {
    let mut stack = HostStack::new(
        crate::host_arenas(),
        crate::ip_arenas(1500, 16),
        medium,
        MAC,
        mtu,
        sources(),
        fictionet_core::Ipv4IdKey::new([3; 32]),
        0,
    )
    .unwrap();
    let mut addrs4 = [NO_CIDR4; IFACE_MAX_ADDR_COUNT];
    addrs4[0] = Cidr4 {
        address: ME4,
        prefix: 24,
    };
    let mut addrs6 = [NO_CIDR6; IFACE_MAX_ADDR_COUNT];
    addrs6[0] = Cidr6 {
        address: ME6,
        prefix: 64,
    };
    assert!(stack.configure(&addrs4, 1, &addrs6, usize::from(v6), &Routing::NONE));
    let _ = stack.poll_maintenance_now(&mut crate::NoTransports);
    stack
}

fn tcp() -> Tcp<Streams> {
    let conn = Conn::closed(
        vec![0; BUF],
        vec![0; BUF],
        vec![Run::EMPTY; EARLY_RUNS],
        vec![Run::EMPTY; runs_for(BUF)],
    );
    let config = TcpConfig {
        connections: 1,
        receive_bytes: BUF,
        send_bytes: BUF,
        runs: runs_for(BUF),
        early_runs: EARLY_RUNS,
        resets: RESETS,
    };
    Tcp::new(
        &config,
        TcpArenas {
            rows: vec![conn],
            owed: [NO_RESET; RESETS],
        },
        [7; 32],
    )
    .unwrap()
}

/// A TCP host with an active open from `local` to `remote`, port 80.
fn tcp_opening(now: u64, local: Address, remote: Address) -> Tcp<Streams> {
    let mut tcp = tcp();
    let answer = tcp.host_call(
        now,
        TcpHostCall::OpenActive {
            row: 0,
            local_address: local,
            local_port: 40000,
            remote_address: remote,
            remote_port: 80,
        },
    );
    assert!(matches!(answer, TcpHostAnswer::Named(_)));
    tcp
}

/// A UDP layer with one socket bound to `PORT`, sending from `10.0.0.1` or
/// `fd00::1`.
fn udp(stack: &HostStack) -> Udp<Datagrams> {
    let config = UdpConfig {
        sockets: 1,
        entries: 4,
        payload_bytes: MIN_RECEIVE_BUFFER,
    };
    let need = layout(&config);
    let row = Socket {
        port: 0,
        waiting: 0,
        address: None,
        checked4: SourceCheck::Unchecked,
        checked6: SourceCheck::Unchecked,
        remote: None,
        bootstrap: Bootstrap::Off,
        rx: Queue::new(vec![Meta::EMPTY; need.entries], vec![0; need.payload_bytes]),
        tx: Queue::new(vec![Meta::EMPTY; need.entries], vec![0; need.payload_bytes]),
    };
    let _ = stack;
    let host = HostConfig {
        source4: ME4,
        source6: ME6,
        size4_max: 1500 - fictionet_layer_ip::HEADER4,
        size6_max: 1500 - fictionet_layer_ip::HEADER6,
        ephemeral_key: [0; 32],
    };
    let mut udp: Udp<Datagrams> = Udp::new(
        &config,
        &host,
        UdpArenas {
            rows: vec![row],
            addresses: Addresses::NONE,
        },
    )
    .unwrap();
    assert!(matches!(
        udp.rows[0].bind(&BindRequest {
            address: None,
            port: PORT,
            remote: None,
        }),
        BindOutcome::Bound(_)
    ));
    udp
}

/// Queues one datagram of `len` octets from `source` to `destination`.
fn udp_send(udp: &mut Udp<Datagrams>, now: u64, source: Address, destination: Address, len: usize) {
    let data = vec![0x5a; len];
    let mut scratch = [0u8; 16];
    let answer = udp.call(
        now,
        ToUdp::Send(SendRequest {
            src_port: PORT,
            source: Some(source),
            destination,
            dst_port: 4000,
            data: &data,
            options: &[],
            ttl: None,
            tos: None,
            dont_fragment: false,
            checksum_off: false,
        }),
        &mut scratch,
    );
    assert!(answer.is_some());
    assert!(udp.rows[0].tx.len == 1, "the datagram is queued");
}

/// What a prepare answered, as a `Sending` answers.
#[derive(Debug, PartialEq, Eq)]
enum Class {
    Now,
    Later,
    Never,
}

/// The layers' answer for the unit the transport prepares: IP's header,
/// then, for `Now`, the link's.
fn joined(stack: &mut HostStack, requested: &fictionet_layer_ip::Send) -> Class {
    match Layer::header(&mut stack.ip, requested) {
        Sending::Now(h) => match Layer::header(&mut stack.link, &h.requested) {
            Sending::Now(_) => Class::Now,
            Sending::Later => Class::Later,
            Sending::Never(_) => Class::Never,
        },
        Sending::Later => Class::Later,
        Sending::Never(_) => Class::Never,
    }
}

/// A bare IP link whose MTU (1000) is below IPv6's 1280 carries no IPv6
/// (RFC 8200 5): the link refuses the family, IP holds no IPv6 address.
fn bare_without_ipv6() -> HostStack {
    let stack = stack_mtu(LinkMedium::Ip, true, 1000);
    assert!(stack.link.ipv6_disabled());
    assert!(!stack.ip.host.holds6(ME6));
    stack
}

/// UDP: a datagram from `fd00::1`, which IP does not hold, to `fd00::2`
/// on a bare IP link without IPv6. IP answers its header first: `Later`
/// (the source is not assigned, RFC 4862 5.4). The fused path must answer
/// as the layers do, not refuse the datagram for the family before IP is
/// asked.
#[test]
fn udp_to_ipv6_on_a_link_without_ipv6_asks_ip_first() {
    let mut layers = bare_without_ipv6();
    let mut udp2 = udp(&layers);
    let now = layers.last_now();
    udp_send(&mut udp2, now, Address::v6(ME6), Address::v6(YOU6), 52);
    let unit = Layer::prepare(&mut udp2, now).expect("UDP owes the datagram");
    let want = joined(&mut layers, &unit.requested);

    let mut fused = bare_without_ipv6();
    let mut udp = udp(&fused);
    udp_send(&mut udp, now, Address::v6(ME6), Address::v6(YOU6), 52);
    let got = match fused.prepare_udp_ip(&mut udp) {
        UdpIpStep::Local(_) => panic!("nothing here goes to the host itself"),
        UdpIpStep::Emit(_) => Class::Now,
        // A unit that did not go: UDP was told it waits (`Later`), or it
        // keeps the refusal (`Never`).
        UdpIpStep::Retry if udp.deferred_at != u64::MAX => Class::Later,
        UdpIpStep::None | UdpIpStep::Retry => Class::Never,
    };
    assert_eq!(
        got, want,
        "the fused path answers {got:?}, the layers {want:?}"
    );
}

/// TCP, the same: a SYN from `fd00::1` to `fd00::2`.
#[test]
fn tcp_to_ipv6_on_a_link_without_ipv6_asks_ip_first() {
    let mut layers = bare_without_ipv6();
    let now = layers.last_now();
    let mut tcp2 = tcp_opening(now, Address::v6(ME6), Address::v6(YOU6));
    let unit = Layer::prepare(&mut tcp2, now).expect("TCP owes the SYN");
    let want = joined(&mut layers, &unit.requested);

    let mut fused = bare_without_ipv6();
    let mut tcp = tcp_opening(now, Address::v6(ME6), Address::v6(YOU6));
    let got = match fused.prepare_tcp_ip(&mut tcp) {
        TcpIpStep::Local(_) => panic!("nothing here goes to the host itself"),
        TcpIpStep::Emit(_) => Class::Now,
        // A segment that did not go: IP was asked to start what lets it go
        // (`Later`: IP's `want`), or TCP took the refusal (`Never`).
        TcpIpStep::Retry if fused.ip.host.want_wake != u64::MAX => Class::Later,
        TcpIpStep::None | TcpIpStep::Retry => Class::Never,
    };
    assert_eq!(
        got, want,
        "the fused path answers {got:?}, the layers {want:?}"
    );
}

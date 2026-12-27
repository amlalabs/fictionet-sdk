//! The open-API stack built the way `NetOpenStackInit` (crates/net/verification/NetProofs/Lemmas/TopCore.lean)
//! says, on the real Rust code: `Stack::new` for a medium, address, MTU and seed;
//! the MTU between IPv4's minimum reassembly size and ICMP's `MESSAGE_MAX`;
//! TCP's ISN key, its own secret; `Tcp::new` and `Udp::new` on lawful storage.
//! Two such stacks then run a TCP connection (handshake, data both ways, close
//! from each side) and a UDP exchange through the open API (`Tcp::host_call`,
//! `Udp::call`), with every frame passing through `Stack`'s link and IP layers.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

extern crate std;

use std::collections::VecDeque;
use std::{vec, vec::Vec};

use fictionet_core::Address;
use fictionet_core::layer::{Arrival, Layer, PairRefusal, Routed, Takes};
use fictionet_interface_datagrams_with_ports::{
    BindOutcome, BindRequest, FromUdp, SendOutcome, SendRequest, ToUdp,
};
use fictionet_interface_streams::tcp::{
    TcpBound, TcpError, TcpHostAnswer, TcpHostCall, TcpName, TcpState,
};
use fictionet_layer_ip::{Above, Cidr4, MESSAGE_MAX, NO_CIDR4, NO_CIDR6, Refusal};
use fictionet_layer_link::Medium;
use fictionet_layer_tcp::{
    Arenas as TcpArenas, Config as TcpConfig, Conn, Memory as TcpMemory, NO_RESET, Owed, RESETS,
    Run, Tcp, layout as tcp_layout, runs_for,
};
use fictionet_layer_udp::{
    Addresses, Arenas as UdpArenas, Bootstrap, Config as UdpConfig, HostConfig, MIN_RECEIVE_BUFFER,
    Memory as UdpMemory, Meta, Queue, Socket, SourceCheck, Udp, layout as udp_layout,
};
use fictionet_stack::{IFACE_MAX_ADDR_COUNT, Routing, Stack, TcpEthStep, UdpEthStep, Upper};

/// `FictionetSpec.Ip.ipv4MinReassembly` (rfc/ip/Ip/Spec/WireSpec.lean): the datagram
/// size every IPv4 host must reassemble (RFC 791 section 3.1).
const IPV4_MIN_REASSEMBLY: usize = 576;

struct TcpHeap;

impl TcpMemory for TcpHeap {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = Vec<Owed>;
}

type UdpRow = Socket<Vec<Meta>, Vec<u8>>;

struct UdpHeap;

impl UdpMemory for UdpHeap {
    type Meta = Vec<Meta>;
    type Payload = Vec<u8>;
    type Rows = Vec<UdpRow>;
    type Addresses = Addresses;
    const BOOTSTRAP: Bootstrap = Bootstrap::Off;
}

/// The transports above one stack: `tcp₀` and `udp₀` of `netStackOf st tcp₀ udp₀`.
struct Transports {
    tcp: Tcp<TcpHeap>,
    udp: Udp<UdpHeap>,
}

impl Upper for Transports {
    fn arrive<'a>(&mut self, now: u64, above: Above<'a>) -> Option<Refusal<'a>> {
        let number = above.protocol();
        if number == fictionet_layer_tcp::PROTOCOL {
            return match self.tcp.arrive(now, above) {
                Arrival::Refused(why) => Some(PairRefusal::Refused(why)),
                Arrival::Up(_) | Arrival::Held | Arrival::Done => None,
            };
        }
        if number == fictionet_layer_udp::PROTOCOL {
            return match self.udp.arrive(now, above) {
                Arrival::Refused(why) => Some(PairRefusal::Refused(why)),
                Arrival::Up(_) | Arrival::Held | Arrival::Done => None,
            };
        }
        Some(PairRefusal::Neither(above))
    }

    fn unblocked(&mut self) {
        self.tcp.unblocked();
        self.udp.unblocked();
    }
}

struct Node {
    stack: Stack,
    up: Transports,
    ip: u32,
}

/// A storage view is lawful when `AsRef` and `AsMut` give the same slice: one
/// start, one length (`Machines.Storage.SliceLawful`), so what is written
/// through one is read back through the other.
fn lawful<T, S: AsRef<[T]> + AsMut<[T]>>(s: &mut S) {
    let (start, len) = (s.as_ref().as_ptr(), s.as_ref().len());
    let view = s.as_mut();
    assert_eq!(view.as_mut_ptr().cast_const(), start);
    assert_eq!(view.len(), len);
}

const MTU: usize = 1500;
const TCP_BYTES: usize = 8192;

/// Builds one stack as `NetOpenStackInit` describes and checks each of its facts.
fn node(last: u8, seed: u64) -> Node {
    let address = [2, 0, 0, 0, 0, last];
    let ip = u32::from_be_bytes([10, 0, 0, last]);

    // stack_new: `Stack.new medium address mtu sources 0 = ok (some st)`.
    let mut nd = [3; 32];
    nd[..8].copy_from_slice(&seed.to_le_bytes());
    let mut dad = [6; 32];
    dad[..8].copy_from_slice(&seed.to_le_bytes());
    let mut stack = <Stack>::new(
        Medium::Ethernet,
        address,
        MTU,
        fictionet_layer_link::Sources {
            nd: fictionet_core::NdSource::new(nd),
            dad: fictionet_core::DadSource::new(dad),
        },
        fictionet_core::Ipv4IdKey::new([7; 32]),
        0,
    )
    .expect("Stack::new succeeds");
    let mut addrs4 = [NO_CIDR4; IFACE_MAX_ADDR_COUNT];
    addrs4[0] = Cidr4 {
        address: ip,
        prefix: 24,
    };
    assert!(stack.configure(
        &addrs4,
        1,
        &[NO_CIDR6; IFACE_MAX_ADDR_COUNT],
        0,
        &Routing::NONE,
    ));
    assert_eq!(stack.sources().0, ip);
    // mtu_lo, mtu_hi, on the MTU the stack's IP layer took.
    let mtu = stack.link_mtu().0 as usize;
    assert_eq!(mtu, MTU);
    assert!(IPV4_MIN_REASSEMBLY <= mtu);
    assert!(mtu <= MESSAGE_MAX);

    // key: TCP's ISN key, a secret of its own, not derived from `nd`.
    let mut key = [1; 32];
    key[..8].copy_from_slice(&seed.rotate_left(17).to_le_bytes());

    // tcp_new on lawful storage (tBuf, tRuns, tRows, tOwed).
    let config = TcpConfig {
        connections: 1,
        receive_bytes: TCP_BYTES,
        send_bytes: TCP_BYTES,
        runs: runs_for(TCP_BYTES),
        early_runs: fictionet_layer_tcp::EARLY_RUNS,
        resets: RESETS,
    };
    let need = tcp_layout(&config);
    let rows: Vec<Conn<Vec<u8>, Vec<Run>>> = (0..need.rows)
        .map(|_| {
            let mut receive = vec![0; need.receive_bytes];
            let mut send = vec![0; need.send_bytes];
            let mut sacked = vec![Run::EMPTY; need.runs];
            let mut early = vec![Run::EMPTY; need.early];
            lawful(&mut receive);
            lawful(&mut send);
            lawful(&mut sacked);
            lawful(&mut early);
            Conn::closed(receive, send, early, sacked)
        })
        .collect();
    let mut owed = vec![NO_RESET; need.owed];
    lawful(&mut owed);
    assert_eq!(rows.len(), need.rows);
    let tcp = Tcp::new(&config, TcpArenas { rows, owed }, key).expect("Tcp::new succeeds");

    // udp_new on lawful storage (meta, payload, rows).
    let ucfg = UdpConfig {
        sockets: 1,
        entries: 4,
        payload_bytes: MIN_RECEIVE_BUFFER,
    };
    let uneed = udp_layout(&ucfg);
    let mut urows: Vec<UdpRow> = (0..uneed.rows)
        .map(|_| Socket {
            port: 0,
            deferred: false,
            wait_v6: fictionet_layer_udp::WaitV6::None,
            address: None,
            checked4: SourceCheck::Unchecked,
            checked6: SourceCheck::Unchecked,
            remote: None,
            bootstrap: Bootstrap::Off,
            rx: Queue::new(
                vec![Meta::EMPTY; uneed.entries],
                vec![0; uneed.payload_bytes],
            ),
            tx: Queue::new(
                vec![Meta::EMPTY; uneed.entries],
                vec![0; uneed.payload_bytes],
            ),
        })
        .collect();
    for row in &mut urows {
        lawful(&mut row.rx.payload);
        lawful(&mut row.rx.meta);
        lawful(&mut row.tx.payload);
        lawful(&mut row.tx.meta);
    }
    assert_eq!(urows.len(), uneed.rows);
    let (size4_max, size6_max) = stack.sizes();
    // The key of UDP's ephemeral ports, a secret of its own.
    let mut ephemeral_key = [2; 32];
    ephemeral_key[..8].copy_from_slice(&seed.rotate_left(29).to_le_bytes());
    let host = HostConfig {
        source4: stack.sources().0,
        source6: stack.sources().1,
        size4_max,
        size6_max,
        ephemeral_key,
    };
    let udp = Udp::new(
        &ucfg,
        &host,
        UdpArenas {
            rows: urows,
            addresses: stack.addresses(),
        },
    )
    .expect("Udp::new succeeds");

    Node {
        stack,
        up: Transports { tcp, udp },
        ip,
    }
}

/// One transport frame of `n`'s onto `wire`: `Some(true)` when one went,
/// `Some(false)` when the unit did not go (`Retry`), `None` when the
/// transport had none.
fn tcp_frame(n: &mut Node, wire: &mut VecDeque<Vec<u8>>) -> Option<bool> {
    match n.stack.prepare_tcp_eth(&mut n.up.tcp) {
        TcpEthStep::None => None,
        TcpEthStep::Retry => Some(false),
        TcpEthStep::Emit(plan) => {
            let mut f = vec![0; plan.frame_len];
            n.stack.emit_tcp_eth(&mut n.up.tcp, &plan, &mut f);
            wire.push_back(f);
            Some(true)
        }
    }
}

fn udp_frame(n: &mut Node, wire: &mut VecDeque<Vec<u8>>) -> Option<bool> {
    match n.stack.prepare_udp_eth(&mut n.up.udp) {
        UdpEthStep::None => None,
        UdpEthStep::Retry => Some(false),
        UdpEthStep::Emit(plan) => {
            let mut f = vec![0; plan.frame_len];
            n.stack.emit_udp_eth(&mut n.up.udp, &plan, &mut f);
            wire.push_back(f);
            Some(true)
        }
    }
}

/// The link's or IP's own frame of `n`'s onto `wire`, if either has one.
fn lower_frame(n: &mut Node, wire: &mut VecDeque<Vec<u8>>) -> bool {
    let Some(step) = n.stack.prepare_lower() else {
        return false;
    };
    let mut f = vec![0; step.frame_len()];
    n.stack.emit_lower(&step, &mut f);
    wire.push_back(f);
    true
}

/// Every frame `n` owes, through link, IP, TCP and UDP, onto `wire`, in the
/// order of core's join: the link's and IP's own first, then the
/// transport whose turn it is, the other when it has none; after a unit
/// that did not go, only the link's and IP's own, then the end.
fn egress(n: &mut Node, wire: &mut VecDeque<Vec<u8>>) {
    for _ in 0..512 {
        if lower_frame(n, wire) {
            continue;
        }
        let went = if n.stack.tcp_first() {
            tcp_frame(n, wire).or_else(|| udp_frame(n, wire))
        } else {
            udp_frame(n, wire).or_else(|| tcp_frame(n, wire))
        };
        match went {
            Some(true) => {}
            Some(false) => {
                if !lower_frame(n, wire) {
                    return;
                }
            }
            None => return,
        }
    }
}

struct World {
    a: Node,
    b: Node,
    now: u64,
}

impl World {
    /// Moves frames both ways until neither side sends, then steps the clock
    /// 10 ms; repeats until `done` holds or two seconds pass.
    fn run_until(&mut self, mut done: impl FnMut(&mut World) -> bool) {
        let end = self.now + 2_000;
        loop {
            for _ in 0..1_000 {
                let mut ab = VecDeque::new();
                let mut ba = VecDeque::new();
                egress(&mut self.a, &mut ab);
                egress(&mut self.b, &mut ba);
                if ab.is_empty() && ba.is_empty() {
                    break;
                }
                for f in ab {
                    self.b.stack.deliver_frame(&mut self.b.up, &f);
                }
                for f in ba {
                    self.a.stack.deliver_frame(&mut self.a.up, &f);
                }
            }
            if done(self) {
                return;
            }
            assert!(self.now < end, "no progress by {} ms", self.now);
            self.now += 10;
            for n in [&mut self.a, &mut self.b] {
                n.stack.advance_clock(self.now);
                n.stack.poll_maintenance_now(&mut n.up);
            }
        }
    }
}

fn tcp_call(n: &mut Node, call: TcpHostCall) -> TcpHostAnswer {
    let now = n.stack.last_now();
    n.up.tcp.host_call(now, call)
}

fn status(n: &mut Node, name: TcpName) -> TcpState {
    match tcp_call(n, TcpHostCall::Status { name }) {
        TcpHostAnswer::Status(s) => s.state,
        other => panic!("STATUS answered {other:?}"),
    }
}

/// SEND of `data`, written in the send room first.
fn send(n: &mut Node, name: TcpName, data: &[u8]) -> TcpHostAnswer {
    let (first, second) = n.up.tcp.send_room(name).unwrap_or_default();
    let a = first.len().min(data.len());
    first[..a].copy_from_slice(&data[..a]);
    let b = second.len().min(data.len() - a);
    second[..b].copy_from_slice(&data[a..a + b]);
    tcp_call(
        n,
        TcpHostCall::SendWritten {
            name,
            count: data.len(),
            urgent: false,
        },
    )
}

/// RECEIVE of every octet ready, read where they lie.
fn receive(n: &mut Node, name: TcpName) -> Vec<u8> {
    let (first, second) = n.up.tcp.readable(name);
    let got = [first, second].concat();
    match tcp_call(
        n,
        TcpHostCall::ReceiveRead {
            name,
            count: got.len(),
        },
    ) {
        TcpHostAnswer::Received(len) => got[..len].to_vec(),
        other => panic!("RECEIVE answered {other:?}"),
    }
}

fn udp_bind(n: &mut Node, port: u16) -> usize {
    let now = n.stack.last_now();
    match n.up.udp.call(
        now,
        ToUdp::Bind(BindRequest {
            address: None,
            port,
            remote: None,
        }),
        &mut [],
    ) {
        Some(FromUdp::Bound {
            outcome: BindOutcome::Bound(_),
            handle: Some(h),
        }) => h,
        other => panic!("bind answered {other:?}"),
    }
}

fn udp_send(n: &mut Node, from: u16, to: u32, port: u16, data: &[u8]) {
    let now = n.stack.last_now();
    let answer = n.up.udp.call(
        now,
        ToUdp::Send(SendRequest {
            src_port: from,
            source: None,
            destination: Address::v4(to),
            dst_port: port,
            data,
            options: &[],
            ttl: None,
            tos: None,
            dont_fragment: false,
            checksum_off: false,
        }),
        &mut [],
    );
    assert!(
        matches!(answer, Some(FromUdp::Sent(SendOutcome::Sent { .. }))),
        "send answered {answer:?}"
    );
}

fn udp_receive(n: &mut Node, handle: usize) -> Option<Vec<u8>> {
    let now = n.stack.last_now();
    let mut out = vec![0; MIN_RECEIVE_BUFFER];
    match n.up.udp.call(now, ToUdp::Receive(handle), &mut out) {
        Some(FromUdp::Received {
            held: Some(held), ..
        }) => Some(out[..held.datagram.data].to_vec()),
        Some(FromUdp::Received { held: None, .. }) => None,
        other => panic!("receive answered {other:?}"),
    }
}

/// `hinit` of `net_meets_rfc_open` / `net_on_time_open`: the stack and both
/// transports built as `NetOpenStackInit` says, then a TCP connection driven
/// through SYN-RECEIVED to ESTABLISHED (`synRecvGoInputs`), data arriving on
/// a quiet connection (`dataQuietLeaf`), the peer's FIN (`peerFinLeaf`), the
/// close of both ends (`closeGoInputs`), the rows and resets the layer emits
/// and matches on arrival (`rowEmitMinimal`, `matchedArriveRecords`), and a
/// UDP exchange each way, all through the open API.
#[test]
fn open_stack_init_then_tcp_and_udp_through_the_open_api() {
    let a = node(1, 0x0123_4567_89ab_cdef);
    let b = node(2, 0xfedc_ba98_7654_3210);
    let (a_ip, b_ip) = (a.ip, b.ip);
    let mut w = World { a, b, now: 0 };

    // Passive OPEN on B, active OPEN from A.
    let TcpHostAnswer::Named(server) = tcp_call(
        &mut w.b,
        TcpHostCall::OpenPassive {
            row: 0,
            local_port: 80,
            bound: TcpBound::Any,
        },
    ) else {
        panic!("passive OPEN refused");
    };
    assert_eq!(status(&mut w.b, server), TcpState::Listen);
    let TcpHostAnswer::Named(client) = tcp_call(
        &mut w.a,
        TcpHostCall::OpenActive {
            row: 0,
            local_address: Address::v4(a_ip),
            local_port: 40_000,
            remote_address: Address::v4(b_ip),
            remote_port: 80,
        },
    ) else {
        panic!("active OPEN refused");
    };
    w.run_until(|w| {
        status(&mut w.a, client) == TcpState::Established
            && status(&mut w.b, server) == TcpState::Established
    });

    // Data each way.
    let request = b"GET / HTTP/1.0\r\n\r\n";
    assert_eq!(send(&mut w.a, client, request), TcpHostAnswer::Taken);
    let mut got = Vec::new();
    w.run_until(|w| {
        got.extend(receive(&mut w.b, server));
        got.len() >= request.len()
    });
    assert_eq!(got, request);
    let reply: Vec<u8> = (0..3000u32).map(|i| (i * 7) as u8).collect();
    assert_eq!(send(&mut w.b, server, &reply), TcpHostAnswer::Taken);
    let mut got = Vec::new();
    w.run_until(|w| {
        got.extend(receive(&mut w.a, client));
        got.len() >= reply.len()
    });
    assert_eq!(got, reply);

    // A closes; B sees the FIN, then closes too.
    assert_eq!(
        tcp_call(&mut w.a, TcpHostCall::Close { name: client }),
        TcpHostAnswer::Taken
    );
    w.run_until(|w| status(&mut w.b, server) == TcpState::CloseWait);
    assert_eq!(status(&mut w.a, client), TcpState::FinWait2);
    assert_eq!(
        tcp_call(&mut w.b, TcpHostCall::Close { name: server }),
        TcpHostAnswer::Taken
    );
    w.run_until(|w| {
        status(&mut w.a, client) == TcpState::TimeWait
            && matches!(
                tcp_call(&mut w.b, TcpHostCall::Status { name: server }),
                TcpHostAnswer::Refused(TcpError::ConnectionDoesNotExist)
            )
    });

    // UDP each way through the same stacks.
    let ua = udp_bind(&mut w.a, 5000);
    let ub = udp_bind(&mut w.b, 5001);
    udp_send(&mut w.a, 5000, b_ip, 5001, b"ping");
    let mut got = None;
    w.run_until(|w| {
        got = got.take().or_else(|| udp_receive(&mut w.b, ub));
        got.is_some()
    });
    assert_eq!(got.as_deref(), Some(&b"ping"[..]));
    udp_send(&mut w.b, 5001, a_ip, 5000, b"pong");
    let mut got = None;
    w.run_until(|w| {
        got = got.take().or_else(|| udp_receive(&mut w.a, ua));
        got.is_some()
    });
    assert_eq!(got.as_deref(), Some(&b"pong"[..]));
}

//! tcp-shape against smoltcp, per segment of 64, 1460 and 16384 octets.
//!
//! tcp-shape is not a TCP engine: it is the storage and hot paths a TCP
//! connection would keep. It has no segment parsing or building, no
//! checksums, no state machine, no sequence-number or window checks, no
//! acknowledgments and no IP. So no row here compares two TCPs. The rows
//! pair what tcp-shape has with the smoltcp work that comes closest:
//!
//! - `shape_receive` against `smoltcp_ring`: a segment's payload copied into
//!   the connection's receive buffer and read out to the application. Ours
//!   is the 64 KiB `ReceiveBuffer` (insert at a stream offset, out-of-order
//!   capable, then `readable` and `skip`); smoltcp's is the socket's
//!   `RingBuffer` (`enqueue_slice`, `dequeue_slice`), which holds in-order
//!   bytes only (smoltcp keeps out-of-order data in a separate `Assembler`,
//!   not in this row).
//! - `shape_segments` against `smoltcp_loopback`: the application's bytes
//!   from one connection's send queue to the other's application. Ours
//!   moves owned ranges through the send queue (`write`, `take_write`, no
//!   copy) and copies each into the peer's receive buffer, then reads them
//!   out. tcp-shape's send queue takes ranges of at most 1460 octets
//!   (`Connection::new` fixes it), so 16384 octets go as 12 ranges. smoltcp
//!   runs the whole of TCP and IPv4 over its `Loopback` device on one
//!   `Interface` (no Ethernet: `Medium::Ip`, MTU 65535, so 16384 octets go
//!   as one segment): `send_slice`, polls until the peer has the bytes and
//!   has acknowledged them, `recv_slice`. Everything smoltcp does here
//!   beyond copying bytes (segment building and parsing, checksums, the
//!   state machine, ACKs, the device's queue of packets) has no counterpart
//!   in ours.
//!
//! The kernel's TCP stack runs behind system calls and cannot be measured
//! in process like these; it is left out.
//!
//! smoltcp is 0.14.0 from crates.io (2026-08-17), the newest release at
//! least two weeks old, with only the features these rows use: std, IPv4,
//! the IP medium and TCP sockets, and no logging. The workspace's
//! `smoltcp/` is a fork of 0.14.0 rebuilt for whole-packet TCP with no
//! device or interface, so it is not what smoltcp users run.
//!
//! Every call checks that the bytes the application reads are the bytes it
//! sent (a full comparison, on both sides alike), and alternates between two
//! payloads so that a stale read cannot pass.

use std::sync::Arc;

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_core::byte_stream::octets::Octets;
use fictionet_core::byte_stream::{Choice, OnConflict, OnOverflow};
use fictionet_core::rtt::TcpConfig;
use fictionet_engine_tcp_shape::Connection;
use smoltcp::iface::{Config, Interface, SocketHandle, SocketSet};
use smoltcp::phy::{Loopback, Medium};
use smoltcp::socket::tcp;
use smoltcp::storage::RingBuffer;
use smoltcp::time::Instant;
use smoltcp::wire::{HardwareAddress, IpAddress, IpCidr};
use std::hint::black_box;

fn main() {
    fictionet_bench_support::main();
}

const SIZES: [usize; 3] = [64, 1460, 16384];

/// Two payloads of `size` octets that differ in every octet.
fn payloads(size: usize) -> [Vec<u8>; 2] {
    [
        (0_u8..251).cycle().take(size).collect(),
        (0_u8..251)
            .cycle()
            .take(size)
            .map(|byte| byte ^ 0xff)
            .collect(),
    ]
}

/// Checks a delivery: the whole payload arrived, octet for octet.
fn delivered(sent: &[u8], received: &[u8], count: usize) -> bool {
    count == sent.len() && received[..count] == *sent
}

type Buffer = Arc<[u8]>;
type Row = Connection<(), Buffer>;

const TRIM: Choice = Choice {
    conflict: OnConflict::KeepFirst,
    overflow: OnOverflow::Trim,
};

/// The largest range tcp-shape's send queue takes.
const SEGMENT: usize = 1460;

fn row() -> Box<Row> {
    let cfg = TcpConfig::new(1, 1000, 1000, Some(60000)).unwrap();
    Box::new(Connection::new((), &cfg))
}

/// Reads everything the receive buffer holds in order into `out`.
fn read_out(row: &mut Row, out: &mut [u8]) -> usize {
    let (first, second) = row.receive.readable(out.len() as u64);
    let count = first.len() + second.len();
    out[..first.len()].copy_from_slice(first);
    out[first.len()..count].copy_from_slice(second);
    row.receive.skip(count as u64);
    count
}

/// One segment's payload into the receive buffer at the stream's next
/// offset, then read out to the application.
fn shape_receive_one(row: &mut Row, offset: &mut u64, payload: &[u8], out: &mut [u8]) -> usize {
    if row
        .receive_bytes(TRIM, *offset, black_box(payload))
        .is_err()
    {
        panic!("the receive buffer refused a segment");
    }
    *offset += payload.len() as u64;
    read_out(row, out)
}

#[divan::bench(args = SIZES)]
fn shape_receive(bencher: Bencher<'_, '_>, size: usize) {
    let sent = payloads(size);
    let mut row = row();
    let mut offset = 0u64;
    let mut out = vec![0u8; size];
    let mut good = 0u64;
    let mut turn = 0usize;
    let calls = Bench::new(bencher)
        .steady_state()
        .case(size)
        .bytes(size)
        .run(|| {
            let payload = &sent[turn & 1];
            let count = shape_receive_one(&mut row, &mut offset, payload, &mut out);
            good += u64::from(delivered(payload, &out, count));
            turn += 1;
        });
    assert_eq!(good, calls, "every segment was read back whole");
}

/// The application's bytes as ranges of at most `SEGMENT` octets through
/// the sender's send queue, each copied into the receiver's buffer at its
/// offset, then read out.
fn shape_segments_one(
    sender: &mut Row,
    receiver: &mut Row,
    offset: &mut u64,
    payload: &Octets<Buffer>,
    out: &mut [u8],
) -> usize {
    let size = payload.len();
    let mut at = 0;
    while at < size {
        let end = (at + SEGMENT).min(size);
        assert!(
            sender.write(payload.part(at, end)).is_ok(),
            "the send queue refused a range"
        );
        at = end;
    }
    while let Some(segment) = sender.take_write() {
        let bytes = black_box(segment.bytes());
        assert!(
            receiver.receive_bytes(TRIM, *offset, bytes).is_ok(),
            "the receive buffer refused a segment"
        );
        *offset += bytes.len() as u64;
    }
    read_out(receiver, out)
}

#[divan::bench(args = SIZES)]
fn shape_segments(bencher: Bencher<'_, '_>, size: usize) {
    let sent = payloads(size);
    let owned: [Octets<Buffer>; 2] = [
        Octets::new(Arc::from(sent[0].as_slice())),
        Octets::new(Arc::from(sent[1].as_slice())),
    ];
    let (mut sender, mut receiver) = (row(), row());
    let mut offset = 0u64;
    let mut out = vec![0u8; size];
    let mut good = 0u64;
    let mut turn = 0usize;
    let calls = Bench::new(bencher)
        .steady_state()
        .case(size)
        .bytes(size)
        .run(|| {
            let i = turn & 1;
            let count =
                shape_segments_one(&mut sender, &mut receiver, &mut offset, &owned[i], &mut out);
            good += u64::from(delivered(&sent[i], &out, count));
            turn += 1;
        });
    assert_eq!(good, calls, "every write was read back whole");
}

/// The payload into a socket ring and out again.
fn ring_one(ring: &mut RingBuffer<'_, u8>, payload: &[u8], out: &mut [u8]) -> usize {
    let taken = ring.enqueue_slice(black_box(payload));
    assert_eq!(taken, payload.len(), "the ring had room");
    ring.dequeue_slice(out)
}

#[divan::bench(args = SIZES)]
fn smoltcp_ring(bencher: Bencher<'_, '_>, size: usize) {
    let sent = payloads(size);
    // The size of tcp-shape's receive buffer.
    let mut ring = RingBuffer::new(vec![0u8; 65536]);
    let mut out = vec![0u8; size];
    let mut good = 0u64;
    let mut turn = 0usize;
    let calls = Bench::new(bencher).case(size).bytes(size).run(|| {
        let payload = &sent[turn & 1];
        let count = ring_one(&mut ring, payload, &mut out);
        good += u64::from(delivered(payload, &out, count));
        turn += 1;
    });
    assert_eq!(good, calls, "every segment was read back whole");
}

/// Two connected TCP sockets on one interface over the loopback device.
struct Loop {
    iface: Interface,
    device: Loopback,
    sockets: SocketSet<'static>,
    client: SocketHandle,
    server: SocketHandle,
    /// Milliseconds; each poll moves the clock one on.
    now: i64,
}

const ADDRESS: IpAddress = IpAddress::v4(127, 0, 0, 1);
const PORT: u16 = 1234;

/// Polls so many times at most before a delivery counts as stuck.
const POLLS: usize = 64;

fn socket() -> tcp::Socket<'static> {
    let mut socket = tcp::Socket::new(
        tcp::SocketBuffer::new(vec![0; 65536]),
        tcp::SocketBuffer::new(vec![0; 65536]),
    );
    // Send each write at once and acknowledge each segment at once, so a
    // call is one exchange and the clock never has to wait.
    socket.set_nagle_enabled(false);
    socket.set_ack_delay(None);
    socket
}

impl Loop {
    fn new() -> Self {
        let mut device = Loopback::new(Medium::Ip);
        let config = Config::new(HardwareAddress::Ip);
        let mut iface = Interface::new(config, &mut device, Instant::from_millis(0));
        iface.update_ip_addrs(|addresses| {
            addresses.push(IpCidr::new(ADDRESS, 8)).unwrap();
        });
        let mut sockets = SocketSet::new(Vec::new());
        let server = sockets.add(socket());
        let client = sockets.add(socket());
        sockets
            .get_mut::<tcp::Socket<'_>>(server)
            .listen(PORT)
            .unwrap();
        sockets
            .get_mut::<tcp::Socket<'_>>(client)
            .connect(iface.context(), (ADDRESS, PORT), 49152)
            .unwrap();
        let mut world = Self {
            iface,
            device,
            sockets,
            client,
            server,
            now: 0,
        };
        for _ in 0..POLLS {
            world.poll();
        }
        let state = |handle| world.sockets.get::<tcp::Socket<'_>>(handle).state();
        assert_eq!(state(world.client), tcp::State::Established);
        assert_eq!(state(world.server), tcp::State::Established);
        world
    }

    fn poll(&mut self) {
        self.now += 1;
        self.iface.poll(
            Instant::from_millis(self.now),
            &mut self.device,
            &mut self.sockets,
        );
    }
}

/// One write from the client to the server's application, with the
/// server's acknowledgments back, so the next call starts from the same
/// state.
fn loopback_one(world: &mut Loop, payload: &[u8], out: &mut [u8]) -> usize {
    let client = world.sockets.get_mut::<tcp::Socket<'_>>(world.client);
    let queued = client.send_slice(black_box(payload)).unwrap();
    assert_eq!(queued, payload.len(), "the send buffer had room");
    let mut count = 0;
    let mut polls = 0;
    while count < payload.len() {
        world.poll();
        let server = world.sockets.get_mut::<tcp::Socket<'_>>(world.server);
        if server.can_recv() {
            count += server.recv_slice(&mut out[count..]).unwrap();
        }
        polls += 1;
        assert!(polls < POLLS, "the bytes did not arrive");
    }
    while world
        .sockets
        .get::<tcp::Socket<'_>>(world.client)
        .send_queue()
        > 0
    {
        world.poll();
        polls += 1;
        assert!(polls < POLLS, "the bytes were not acknowledged");
    }
    count
}

#[divan::bench(args = SIZES)]
fn smoltcp_loopback(bencher: Bencher<'_, '_>, size: usize) {
    let sent = payloads(size);
    let mut world = Loop::new();
    let mut out = vec![0u8; size];
    let mut good = 0u64;
    let mut turn = 0usize;
    let calls = Bench::new(bencher).case(size).bytes(size).run(|| {
        let payload = &sent[turn & 1];
        let count = loopback_one(&mut world, payload, &mut out);
        good += u64::from(delivered(payload, &out, count));
        turn += 1;
    });
    assert_eq!(good, calls, "every write was read back whole");
}

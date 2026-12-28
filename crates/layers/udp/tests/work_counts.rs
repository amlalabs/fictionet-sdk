//! The storage callbacks UDP's calls make, counted natively on two table
//! sizes, against the work bounds of `crates/stack/verification/work/StackWork/Udp`.
//! Each callback is one step of a call's counted run, so a call's
//! callbacks are at most its bound; a call that scans the rows makes one
//! more `row` (or `row_mut`) for each more row, which the bound's
//! coefficient of `n` covers.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::Cell;
use std::rc::Rc;

use fictionet_core::Address;
use fictionet_core::layer::{Arrival, Holds, Layer, Pulled, Rows, Takes};
use fictionet_interface_datagrams::{Datagram, Specific, Up, Upward};
use fictionet_interface_datagrams_with_ports::{BindRequest, ToUdp};
use fictionet_interface_packets::LinkCast;

use fictionet_layer_udp::{
    AddressList, Arenas, Bootstrap, Config, FromIp, HostConfig, Memory, Meta, Queue, Socket,
    SourceCheck, Udp, layout,
};

/// The callbacks of one layer's storage, and the row reads among them,
/// shared by every part of its storage.
#[derive(Default)]
struct Counts {
    calls: Cell<usize>,
    rows: Cell<usize>,
}

type Tally = Rc<Counts>;

fn hit(t: &Tally) {
    t.calls.set(t.calls.get() + 1);
}

fn hit_row(t: &Tally) {
    hit(t);
    t.rows.set(t.rows.get() + 1);
}

/// The callbacks, and the row reads among them, that `f` makes.
fn counted(t: &Tally, f: impl FnOnce()) -> (usize, usize) {
    t.calls.set(0);
    t.rows.set(0);
    f();
    (t.calls.get(), t.rows.get())
}

struct CountMeta(Vec<Meta>, Tally);
impl AsRef<[Meta]> for CountMeta {
    fn as_ref(&self) -> &[Meta] {
        hit(&self.1);
        &self.0
    }
}
impl AsMut<[Meta]> for CountMeta {
    fn as_mut(&mut self) -> &mut [Meta] {
        hit(&self.1);
        &mut self.0
    }
}

struct CountPayload(Vec<u8>, Tally);
impl AsRef<[u8]> for CountPayload {
    fn as_ref(&self) -> &[u8] {
        hit(&self.1);
        &self.0
    }
}
impl AsMut<[u8]> for CountPayload {
    fn as_mut(&mut self) -> &mut [u8] {
        hit(&self.1);
        &mut self.0
    }
}

type Row = Socket<CountMeta, CountPayload>;

struct CountRows(Vec<Row>, Tally);
impl Rows<Row> for CountRows {
    fn count(&self) -> usize {
        hit(&self.1);
        self.0.len()
    }
    fn row(&self, at: usize) -> Option<&Row> {
        hit_row(&self.1);
        self.0.get(at)
    }
    fn row_mut(&mut self, at: usize) -> Option<&mut Row> {
        hit_row(&self.1);
        self.0.get_mut(at)
    }
}

/// The host's address lists: `A` places a family, all empty.
struct CountAddresses(Vec<u32>, Vec<u128>, Tally);
impl AddressList for CountAddresses {
    fn ipv4(&self) -> &[u32] {
        hit(&self.2);
        &self.0
    }
    fn ipv6(&self) -> &[u128] {
        hit(&self.2);
        &self.1
    }
    fn any_ip(&self) -> bool {
        hit(&self.2);
        false
    }
}

struct Counting;
impl Memory for Counting {
    type Meta = CountMeta;
    type Payload = CountPayload;
    type Rows = CountRows;
    type Addresses = CountAddresses;
    const BOOTSTRAP: Bootstrap = Bootstrap::Off;
}

/// The address lists' length.
const A: usize = 4;

fn config(n: usize) -> Config {
    Config {
        sockets: n,
        entries: 4,
        payload_bytes: fictionet_layer_udp::MIN_RECEIVE_BUFFER,
    }
}

fn row(t: &Tally, n: usize) -> Row {
    let need = layout(&config(n));
    Socket {
        port: 0,
        waiting: 0,
        address: None,
        checked4: SourceCheck::Unchecked,
        checked6: SourceCheck::Unchecked,
        remote: None,
        bootstrap: Bootstrap::Off,
        rx: Queue::new(
            CountMeta(vec![Meta::EMPTY; need.entries], Rc::clone(t)),
            CountPayload(vec![0; need.payload_bytes], Rc::clone(t)),
        ),
        tx: Queue::new(
            CountMeta(vec![Meta::EMPTY; need.entries], Rc::clone(t)),
            CountPayload(vec![0; need.payload_bytes], Rc::clone(t)),
        ),
    }
}

const ME: u128 = 0x2001_0db8_0000_0000_0000_0000_0000_0001;

fn arenas(t: &Tally, n: usize) -> Arenas<Counting> {
    Arenas {
        rows: CountRows((0..n).map(|_| row(t, n)).collect(), Rc::clone(t)),
        addresses: CountAddresses(vec![0; A], vec![0; A], Rc::clone(t)),
    }
}

fn host() -> HostConfig {
    HostConfig {
        source4: 0,
        source6: ME,
        size4_max: 1480,
        size6_max: 1460,
        ephemeral_key: [0; 32],
    }
}

/// `n` rows, ports 1000.. on all but the last, port 53 on the last.
fn layer(t: &Tally, n: usize) -> Udp<Counting> {
    let mut u: Udp<Counting> = Udp::new(&config(n), &host(), arenas(t, n)).expect("the arenas fit");
    for (i, r) in u.rows.0.iter_mut().enumerate() {
        r.port = if i + 1 == n { 53 } else { 1000 + i as u16 };
    }
    u
}

// The bounds of `StackWork/Udp/Bounds.lean`, `E` the longest send queue.
fn wake_bound(n: usize) -> usize {
    2 * n + 3
}
fn unblocked_bound(n: usize) -> usize {
    2 * n + 3
}
fn set_sizes_bound(n: usize) -> usize {
    12 * n + 3
}
fn prepare_bound(n: usize) -> usize {
    8 * n + 60
}
fn emit_bound(n: usize, l: usize) -> usize {
    2 * n + 2 * l + 400
}
fn arrive_bound(n: usize, a: usize, l: usize) -> usize {
    6 * n + 3 * l + a + 300
}
fn pull_bound(n: usize, a: usize, e: usize) -> usize {
    12 * n + 3 * a + 200 + e * (a + 12)
}
fn check_sources_bound(n: usize, a: usize, e: usize) -> usize {
    n * (2 * a + 22 + e * (a + 12)) + 2 * a + 4
}
fn new_bound(n: usize, a: usize) -> usize {
    11 * n + 6 * a + 60
}
fn call_bound(n: usize, a: usize, e: usize, l: usize, o: usize) -> usize {
    64512 * (8 * n + 3) + 2 * n + 3 * a + 400 + e * (a + 12) + n * (14 + l) + l + 2 * o
}

/// The two table sizes each call is counted on.
const SIZES: [usize; 2] = [4, 32];

/// The callbacks at the two sizes: each within its bound, and the rows read
/// growing by `per_row` for each more row.
fn check(
    name: &str,
    bound: impl Fn(usize) -> usize,
    per_row: usize,
    f: impl Fn(usize) -> (usize, usize),
) {
    let [(c4, r4), (c32, r32)] = SIZES.map(&f);
    println!("{name}: n=4: {c4} callbacks ({r4} rows), n=32: {c32} callbacks ({r32} rows)");
    for (n, c) in [(4, c4), (32, c32)] {
        assert!(
            c <= bound(n),
            "{name}: {c} callbacks over the bound {} at n = {n}",
            bound(n)
        );
    }
    assert_eq!(r32 - r4, per_row * 28, "{name}: rows read for 28 more rows");
}

#[test]
fn wake_unblocked_prepare_pull_scan_the_rows_once() {
    check("wake", wake_bound, 1, |n| {
        let t = Tally::default();
        let u = layer(&t, n);
        counted(&t, || {
            let _ = u.wake();
        })
    });
    check("unblocked", unblocked_bound, 1, |n| {
        let t = Tally::default();
        let mut u = layer(&t, n);
        u.deferred_at = 7;
        counted(&t, || u.unblocked())
    });
    check("prepare", prepare_bound, 1, |n| {
        let t = Tally::default();
        let mut u = layer(&t, n);
        counted(&t, || {
            let _ = u.prepare(0);
        })
    });
    check(
        "pull",
        |n| pull_bound(n, A, 4),
        1,
        |n| {
            let t = Tally::default();
            let mut u = layer(&t, n);
            counted(&t, || {
                let _ = Takes::pull(&mut u, 0);
            })
        },
    );
    check("set_sizes", set_sizes_bound, 0, |n| {
        let t = Tally::default();
        let mut u = layer(&t, n);
        counted(&t, || u.set_sizes(1480, 1460))
    });
}

/// A full table in which the first and the last datagram wait for the hop
/// that failed: the pull hands up the first one's result and looks through
/// every other datagram for the next.
#[test]
fn a_pull_after_a_failed_lookup_reads_each_queued_datagram_once() {
    let entries = config(1).entries;
    check(
        "pull, a lookup failed",
        |n| n * (2 * entries + 2) + 12 * entries + 12,
        1,
        |n| {
            let t = Tally::default();
            let mut u = layer(&t, n);
            for r in &mut u.rows.0 {
                for _ in 0..entries {
                    let to = Address::V6((ME + 1).to_be_bytes());
                    let from = Address::V6(ME.to_be_bytes());
                    assert!(r.tx.push(from, to, 9, Meta::EMPTY.entry, &[7; 8]));
                }
            }
            for at in 0..n * entries {
                assert!(u.prepare(0).is_some());
                let ends = at == 0 || at + 1 == n * entries;
                u.waiting_for_v6(if ends { 7 } else { 8 });
                u.deferred(0);
            }
            u.failed_v6(0, 7);
            counted(&t, || {
                assert!(matches!(Takes::pull(&mut u, 0), Pulled::Up(_)));
            })
        },
    );
}

#[test]
fn emit_and_the_answering_calls_are_fixed() {
    check(
        "emit",
        |n| emit_bound(n, 64),
        0,
        |n| {
            let t = Tally::default();
            let mut u = layer(&t, n);
            let mut out = [0u8; 64];
            counted(&t, || u.emit(0, &mut out))
        },
    );
    check(
        "answers",
        |_| 7,
        0,
        |n| {
            let t = Tally::default();
            let mut u = layer(&t, n);
            // `header`, `want` and `wrap` take a `NoUnit`, which has no value:
            // nothing calls them.
            counted(&t, || {
                Holds::release(&mut u, 0, None);
                let _ = Takes::held(&u);
            })
        },
    );
}

/// A datagram to port 53 (the last row) from port 4000, 8 octets of data.
const P1: &str = "600000000030004020010db800000000000000000000000220010db800000000000000000000000111030000000000000000000000000000000000000000000000000000000000000fa000350010d7337061796c6f616421";

fn hex(s: &str) -> Vec<u8> {
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

#[test]
fn arrive_scans_the_rows_once() {
    let p1 = hex(P1);
    check(
        "arrive",
        |n| arrive_bound(n, A, p1.len()),
        1,
        |n| {
            let t = Tally::default();
            let mut u = layer(&t, n);
            let d = Datagram {
                endpoints: fictionet_interface_datagrams::DatagramEndpoints::V6 {
                    source: u128::from_be_bytes(p1[8..24].try_into().unwrap()),
                    destination: u128::from_be_bytes(p1[24..40].try_into().unwrap()),
                },
                traffic_class: 0,
                delivery: fictionet_interface_datagrams::DatagramDelivery::Unicast,
                source_class: fictionet_interface_datagrams::DatagramSource::Unicast,
                packet: &p1[..],
                start: 72,
                end: 88,
                specific: Specific::Destination,
                link: LinkCast::Unicast,
                reply_allowed: true,
                directed_broadcast: false,
                source_directed_broadcast: false,
                from_outside: true,
                source_anycast: false,
            };
            let below: FromIp<'_> = Up::Upward(Upward::Transport { protocol: 17, d });
            counted(&t, || {
                let a = u.arrive(0, below);
                assert!(matches!(a, Arrival::Done));
            })
        },
    );
}

#[test]
fn check_sources_new_and_bind_scan_the_rows() {
    check(
        "check_sources",
        |n| check_sources_bound(n, A, 4),
        1,
        |n| {
            let t = Tally::default();
            let mut u = layer(&t, n);
            counted(&t, || u.check_sources())
        },
    );
    check(
        "new",
        |n| new_bound(n, A),
        2,
        |n| {
            let t = Tally::default();
            let a = arenas(&t, n);
            counted(&t, || {
                let _ = Udp::<Counting>::new(&config(n), &host(), a);
            })
        },
    );
    check(
        "call bind",
        |n| call_bound(n, A, 4, 0, 8),
        1,
        |n| {
            let t = Tally::default();
            let mut u = layer(&t, n);
            let mut out = [0u8; 8];
            let req = ToUdp::Bind(BindRequest {
                address: None,
                port: 9,
                remote: None,
            });
            counted(&t, || {
                let _ = u.call(0, req, &mut out);
            })
        },
    );
    check(
        "call query",
        |n| call_bound(n, A, 4, 0, 8),
        0,
        |n| {
            let t = Tally::default();
            let mut u = layer(&t, n);
            let mut out = [0u8; 8];
            let req = ToUdp::Query(fictionet_interface_datagrams::Query::SrcAddr {
                remote: Address::V6([0; 16]),
                tos: 0,
            });
            counted(&t, || {
                let _ = u.call(0, req, &mut out);
            })
        },
    );
}

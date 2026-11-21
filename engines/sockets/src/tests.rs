extern crate std;

use std::cell::Cell;
use std::vec::Vec;

use fictionet_core::pool::{FreeList, Pool, Slot};
use fictionet_core::{Down, FromIter, Holds, Room, SM, Source, Time, Up};

use crate::{
    Address, CallError, Command, Endpoint, Event, FromTransport, Held, Link, Name, Record, Sockets,
    ToTransport, UdpCall, UdpDown, byte_stream, streams, udp,
};

/// An endpoint that says only whether it names a remote socket.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Ep(bool);

impl Endpoint for Ep {
    fn remote_specified(&self) -> bool {
        self.0
    }
}

type Bytes = &'static [u8];
type Rec = Record<Ep, u32>;
type Hel = Held<u8, u8>;
/// Two things can be held for connections not yet accepted.
const HELD: usize = 2;
/// The table of links: longer than the record pools here and than the
/// TCP slots the tests name.
const LINKS: usize = 64;
type Layer<const N: usize> = Sockets<
    FreeList<Rec, [Slot<Rec>; N]>,
    FreeList<Hel, [Slot<Hel>; HELD]>,
    [Link; LINKS],
    Ep,
    u32,
    u8,
    Bytes,
    Bytes,
    u8,
    u8,
    (),
    u8,
    u8,
>;
type Ev = Event<Ep, u32, u8, Bytes, Bytes, u8, u8, (), u8, u8>;
type Cmd = Command<Ep, u8, Bytes, Bytes, ()>;
type To = ToTransport<Ep, u8, Bytes, Bytes, ()>;
type From = FromTransport<u32, u8, Bytes, u8, u8, u8, u8>;
/// TCP's report here: a number, as TCP's own `Report` would be.
const REPORT: streams::Notice<u8, u8> = streams::Notice::Report(3);

fn layer<const N: usize>() -> Layer<N> {
    NEXT_SLOT.with(|n| n.set(40));
    Sockets::new(
        FreeList::new(core::array::from_fn(|_| Slot::empty())),
        FreeList::new(core::array::from_fn(|_| Slot::empty())),
        [Link::EMPTY; LINKS],
    )
}

std::thread_local! {
    /// The index of the next slot the tests, playing TCP, name: apart from
    /// the layer's own record names, so a mix-up of the two shows.
    static NEXT_SLOT: Cell<usize> = const { Cell::new(40) };
}

/// A TCP slot with index `index`, as TCP's pool names it.
fn tcp_slot(index: usize) -> Name {
    let mut pool: FreeList<(), Vec<Slot<()>>> =
        FreeList::new((0..=index).map(|_| Slot::empty()).collect());
    let mut last = None;
    for _ in 0..=index {
        last = pool.take(()).ok();
    }
    last.expect("a slot")
}

/// TCP names the slot of the oldest OPEN it has not answered.
fn name_next<const N: usize>(layer: &mut Layer<N>) -> Name {
    let index = NEXT_SLOT.with(|n| {
        let i = n.get();
        n.set(i + 1);
        i
    });
    let slot = tcp_slot(index);
    give(layer, FromTransport::Tcp(streams::Event::Named { slot }));
    slot
}

/// An active OPEN, named by TCP: the user's connection name and its TCP
/// slot.
fn active<const N: usize>(layer: &mut Layer<N>) -> (Name, Name) {
    call(
        layer,
        Command::Open {
            endpoint: Ep(true),
            receive: 1,
            send: 2,
        },
    );
    assert!(ups(layer).is_empty(), "the name comes with TCP's");
    let down = downs(layer);
    assert!(matches!(
        down[0],
        ToTransport::Tcp(streams::Command::Open {
            endpoint: Ep(true),
            receive: 1,
            send: 2
        })
    ));
    let slot = name_next(layer);
    let Event::Opening { connection } = one_up(layer) else {
        panic!("no name")
    };
    (connection, slot)
}

fn call<const N: usize>(layer: &mut Layer<N>, command: Cmd) {
    let _ = SM::<Down<Cmd>>::step(layer, Time(1), &mut FromIter([Down(command)].into_iter()));
}

fn give<const N: usize>(layer: &mut Layer<N>, item: From) {
    let _ = SM::<Up<From>>::step(layer, Time(1), &mut FromIter([Up(item)].into_iter()));
}

fn ups<const N: usize>(layer: &mut Layer<N>) -> Vec<Ev> {
    let mut out = Vec::new();
    while let Some(Up(event)) = Source::<Up<Ev>>::next(layer) {
        out.push(event);
    }
    out
}

fn downs<const N: usize>(layer: &mut Layer<N>) -> Vec<To> {
    let mut out = Vec::new();
    while let Some(Down(item)) = Source::<Down<To>>::next(layer) {
        out.push(item);
    }
    out
}

fn one_up<const N: usize>(layer: &mut Layer<N>) -> Ev {
    let mut all = ups(layer);
    assert_eq!(all.len(), 1);
    all.remove(0)
}

fn bound<const N: usize>(layer: &mut Layer<N>, backlog: u32) -> (Name, Name) {
    call(
        layer,
        Command::Bind {
            endpoint: Ep(false),
            backlog,
            receive: 1,
            send: 2,
        },
    );
    let Event::Bound { binding } = one_up(layer) else {
        panic!("not bound")
    };
    let mut down = downs(layer);
    assert_eq!(down.len(), 1);
    let ToTransport::Tcp(streams::Command::Listen {
        endpoint,
        receive,
        send,
    }) = down.remove(0)
    else {
        panic!("no listen")
    };
    assert_eq!((endpoint, receive, send), (Ep(false), 1, 2));
    let slot = name_next(layer);
    assert!(ups(layer).is_empty());
    (binding, slot)
}

fn opened<const N: usize>(layer: &mut Layer<N>, slot: Name, peer: u32) {
    give(
        layer,
        FromTransport::Tcp(streams::Event::Opened { slot, peer }),
    );
}

fn on<const N: usize>(layer: &mut Layer<N>, connection: Name, call: streams::Call<Bytes, ()>) {
    super::tests::call(layer, Command::Stream { connection, call });
}

fn refused(event: Ev) -> (Cmd, CallError) {
    let Event::Refused { command, error } = event else {
        panic!("not refused")
    };
    (command, error)
}

#[test]
fn a_passive_open_is_accepted_used_and_closed() {
    let mut layer = layer::<8>();
    let (binding, slot) = bound(&mut layer, 1);
    opened(&mut layer, slot, 7);
    assert!(
        matches!(one_up(&mut layer), Event::NewConnection { binding: b, peer: 7 } if b == binding)
    );
    call(&mut layer, Command::Accept { binding });
    let Event::Accepted {
        connection,
        peer: 7,
        ..
    } = one_up(&mut layer)
    else {
        panic!()
    };
    assert_eq!(Some(connection), layer.record_of(slot));
    give(
        &mut layer,
        FromTransport::Tcp(streams::Event::Stream {
            slot,
            notice: streams::Notice::Readable { ready: 2 },
        }),
    );
    let Event::Stream {
        connection: c,
        notice: streams::Notice::Readable { ready },
    } = one_up(&mut layer)
    else {
        panic!()
    };
    assert_eq!((c, ready), (connection, 2));
    call(
        &mut layer,
        Command::Stream {
            connection,
            call: streams::Call::Send {
                data: byte_stream::Octets::new(b"yo"),
                params: (),
            },
        },
    );
    on(&mut layer, connection, streams::Call::Close);
    let down = downs(&mut layer);
    assert_eq!(down.len(), 2);
    assert!(
        matches!(&down[1], ToTransport::Tcp(streams::Command::Stream { slot: s, call: streams::Call::Close }) if *s == slot)
    );
    give(
        &mut layer,
        FromTransport::Tcp(streams::Event::Closed {
            slot,
            receive: 1,
            send: 2,
        }),
    );
    assert!(
        matches!(one_up(&mut layer), Event::Closed { connection: c, receive: 1, send: 2 } if c == connection)
    );
    on(&mut layer, connection, streams::Call::Abort);
    assert_eq!(
        refused(one_up(&mut layer)).1,
        CallError::ConnectionDoesNotExist
    );
}

#[test]
fn an_accept_before_the_connection_answers_when_it_opens() {
    let mut layer = layer::<8>();
    let (binding, slot) = bound(&mut layer, 1);
    call(&mut layer, Command::Accept { binding });
    assert!(ups(&mut layer).is_empty());
    opened(&mut layer, slot, 3);
    let up = ups(&mut layer);
    assert_eq!(up.len(), 2);
    assert!(matches!(up[0], Event::NewConnection { peer: 3, .. }));
    assert!(
        matches!(up[1], Event::Accepted { connection, peer: 3, .. } if Some(connection) == layer.record_of(slot))
    );
}

#[test]
fn the_backlog_bounds_the_records_and_an_accept_frees_one() {
    let mut layer = layer::<8>();
    let (binding, first) = bound(&mut layer, 2);
    call(
        &mut layer,
        Command::Listen {
            binding,
            receive: 3,
            send: 4,
        },
    );
    let ToTransport::Tcp(streams::Command::Listen { .. }) = downs(&mut layer).remove(0) else {
        panic!()
    };
    let second = name_next(&mut layer);
    call(
        &mut layer,
        Command::Listen {
            binding,
            receive: 5,
            send: 6,
        },
    );
    let (command, error) = refused(one_up(&mut layer));
    assert_eq!(error, CallError::InsufficientResources);
    assert!(matches!(
        command,
        Command::Listen {
            receive: 5,
            send: 6,
            ..
        }
    ));
    opened(&mut layer, second, 1);
    opened(&mut layer, first, 2);
    assert_eq!(ups(&mut layer).len(), 2);
    call(&mut layer, Command::Accept { binding });
    assert!(
        matches!(one_up(&mut layer), Event::Accepted { connection, peer: 1, .. } if Some(connection) == layer.record_of(second))
    );
    call(
        &mut layer,
        Command::Listen {
            binding,
            receive: 5,
            send: 6,
        },
    );
    assert!(ups(&mut layer).is_empty());
    assert_eq!(downs(&mut layer).len(), 1);
}

#[test]
fn an_active_open_and_the_calls_closing_refuses() {
    let mut layer = layer::<8>();
    call(
        &mut layer,
        Command::Open {
            endpoint: Ep(false),
            receive: 1,
            send: 2,
        },
    );
    assert_eq!(
        refused(one_up(&mut layer)).1,
        CallError::RemoteSocketUnspecified
    );
    let (connection, slot) = active(&mut layer);
    opened(&mut layer, slot, 9);
    assert!(matches!(one_up(&mut layer), Event::Opened { peer: 9, .. }));
    on(&mut layer, connection, streams::Call::Close);
    call(
        &mut layer,
        Command::Stream {
            connection,
            call: streams::Call::Send {
                data: byte_stream::Octets::new(b"late"),
                params: (),
            },
        },
    );
    assert_eq!(refused(one_up(&mut layer)).1, CallError::ConnectionClosing);
    // RECEIVE after CLOSE: "CLOSE means "I have no more to send" but does
    // not mean "I will not receive any more"" (RFC 9293 3.9.1.4).
    on(&mut layer, connection, streams::Call::Receive { count: 2 });
    assert!(ups(&mut layer).is_empty());
    on(&mut layer, connection, streams::Call::Close);
    assert_eq!(refused(one_up(&mut layer)).1, CallError::ConnectionClosing);
    on(&mut layer, connection, streams::Call::Abort);
    on(&mut layer, connection, streams::Call::Abort);
    assert_eq!(
        refused(one_up(&mut layer)).1,
        CallError::ConnectionDoesNotExist
    );
    let down = downs(&mut layer);
    assert_eq!(down.len(), 3);
    assert!(matches!(
        down[1],
        ToTransport::Tcp(streams::Command::Stream {
            slot: s,
            call: streams::Call::Receive { count: 2 }
        }) if s == slot
    ));
}

#[test]
fn unbind_refuses_queued_accepts_and_releases_every_record() {
    let mut layer = layer::<8>();
    let (binding, first) = bound(&mut layer, 3);
    call(
        &mut layer,
        Command::Listen {
            binding,
            receive: 3,
            send: 4,
        },
    );
    let ToTransport::Tcp(streams::Command::Listen { .. }) = downs(&mut layer).remove(0) else {
        panic!()
    };
    let second = name_next(&mut layer);
    opened(&mut layer, second, 1);
    let _ = ups(&mut layer);
    call(&mut layer, Command::Unbind { binding });
    let down = downs(&mut layer);
    assert_eq!(down.len(), 2);
    assert!(
        matches!(down[0], ToTransport::Tcp(streams::Command::Stream { slot, call: streams::Call::Close }) if slot == first)
    );
    assert!(
        matches!(down[1], ToTransport::Tcp(streams::Command::Stream { slot, call: streams::Call::Abort }) if slot == second)
    );
    give(
        &mut layer,
        FromTransport::Tcp(streams::Event::Closed {
            slot: first,
            receive: 1,
            send: 2,
        }),
    );
    give(
        &mut layer,
        FromTransport::Tcp(streams::Event::Closed {
            slot: second,
            receive: 3,
            send: 4,
        }),
    );
    let up = ups(&mut layer);
    assert!(matches!(
        up[0],
        Event::Released {
            receive: 1,
            send: 2,
            ..
        }
    ));
    assert!(matches!(
        up[1],
        Event::Released {
            receive: 3,
            send: 4,
            ..
        }
    ));
    call(&mut layer, Command::Accept { binding });
    assert_eq!(
        refused(one_up(&mut layer)).1,
        CallError::ConnectionDoesNotExist
    );
}

#[test]
fn unbind_answers_a_queued_accept_with_closing() {
    let mut layer = layer::<8>();
    let (binding, _) = bound(&mut layer, 1);
    call(&mut layer, Command::Accept { binding });
    call(&mut layer, Command::Unbind { binding });
    let (command, error) = refused(one_up(&mut layer));
    assert_eq!(error, CallError::Closing);
    assert!(matches!(command, Command::Accept { binding: b } if b == binding));
}

#[test]
fn a_full_pool_refuses_and_hands_the_buffers_back() {
    let mut layer = layer::<1>();
    call(
        &mut layer,
        Command::Bind {
            endpoint: Ep(false),
            backlog: 1,
            receive: 5,
            send: 6,
        },
    );
    let (command, error) = refused(one_up(&mut layer));
    assert_eq!(error, CallError::InsufficientResources);
    assert!(matches!(
        command,
        Command::Bind {
            receive: 5,
            send: 6,
            ..
        }
    ));
    call(
        &mut layer,
        Command::Bind {
            endpoint: Ep(false),
            backlog: 0,
            receive: 5,
            send: 6,
        },
    );
    assert_eq!(
        refused(one_up(&mut layer)).1,
        CallError::InsufficientResources
    );
}

#[test]
fn a_stale_name_never_reaches_the_next_connection() {
    let mut layer = layer::<1>();
    let (old, old_slot) = active(&mut layer);
    on(&mut layer, old, streams::Call::Abort);
    give(
        &mut layer,
        FromTransport::Tcp(streams::Event::Closed {
            slot: old_slot,
            receive: 1,
            send: 2,
        }),
    );
    let _ = (ups(&mut layer), downs(&mut layer));
    let (new, _) = active(&mut layer);
    assert_ne!(old, new);
    on(&mut layer, old, streams::Call::Close);
    assert_eq!(
        refused(one_up(&mut layer)).1,
        CallError::ConnectionDoesNotExist
    );
}

fn accept_one<const N: usize>(layer: &mut Layer<N>, binding: Name) -> (Name, Vec<Ev>) {
    call(layer, Command::Accept { binding });
    let mut up = ups(layer);
    assert!(!up.is_empty());
    let Event::Accepted { connection, .. } = up.remove(0) else {
        panic!("not accepted")
    };
    (connection, up)
}

fn report(slot: Name, notice: streams::Notice<u8, u8>) -> From {
    FromTransport::Tcp(streams::Event::Stream { slot, notice })
}

#[test]
fn what_tcp_tells_of_an_unaccepted_connection_is_held_and_comes_up_after_accept() {
    let mut layer = layer::<8>();
    let (binding, slot) = bound(&mut layer, 1);
    opened(&mut layer, slot, 7);
    let _ = ups(&mut layer);
    give(&mut layer, report(slot, REPORT));
    give(
        &mut layer,
        FromTransport::Tcp(streams::Event::Writable { slot, room: 9 }),
    );
    assert!(ups(&mut layer).is_empty());
    let item = report(slot, REPORT);
    assert!(!Room::<Up<From>>::room_for(&layer, &Up(item)));
    let (connection, up) = accept_one(&mut layer, binding);
    assert_eq!(up.len(), 2);
    assert!(
        matches!(up[0], Event::Stream { connection: c, notice: streams::Notice::Report(3) } if c == connection)
    );
    assert!(matches!(up[1], Event::Writable { connection: c, room: 9 } if c == connection));
    let item = report(slot, REPORT);
    assert!(Room::<Up<From>>::room_for(&layer, &Up(item)));
}

#[test]
fn an_unaccepted_connection_never_holds_up_another() {
    let mut layer = layer::<8>();
    let (waiting_binding, waiting) = bound(&mut layer, 1);
    let (other_binding, other) = bound(&mut layer, 1);
    opened(&mut layer, waiting, 1);
    opened(&mut layer, other, 2);
    let _ = ups(&mut layer);
    let (connection, _) = accept_one(&mut layer, other_binding);
    give(&mut layer, report(waiting, REPORT));
    give(&mut layer, report(other, REPORT));
    assert!(matches!(one_up(&mut layer), Event::Stream { connection: c, .. } if c == connection));
    assert_eq!(accept_one(&mut layer, waiting_binding).1.len(), 1);
}

#[test]
fn unbind_drops_what_was_held_and_frees_its_room() {
    let mut layer = layer::<8>();
    let (binding, slot) = bound(&mut layer, 1);
    opened(&mut layer, slot, 7);
    give(&mut layer, report(slot, REPORT));
    give(&mut layer, report(slot, REPORT));
    let _ = (ups(&mut layer), downs(&mut layer));
    assert!(!Room::<Up<From>>::room_for(
        &layer,
        &Up(report(slot, REPORT))
    ));
    call(&mut layer, Command::Unbind { binding });
    assert!(matches!(
        downs(&mut layer)[0],
        ToTransport::Tcp(streams::Command::Stream {
            call: streams::Call::Abort,
            ..
        })
    ));
    let (other_binding, other) = bound(&mut layer, 1);
    opened(&mut layer, other, 3);
    give(&mut layer, report(other, REPORT));
    let _ = ups(&mut layer);
    assert_eq!(accept_one(&mut layer, other_binding).1.len(), 1);
}

#[test]
fn status_and_room_to_write_reach_the_connection() {
    let mut layer = layer::<8>();
    let (connection, tcp) = active(&mut layer);
    call(&mut layer, Command::Status { connection });
    assert!(
        matches!(downs(&mut layer)[0], ToTransport::Tcp(streams::Command::Status { slot }) if slot == tcp)
    );
    give(
        &mut layer,
        FromTransport::Tcp(streams::Event::Status { slot: tcp, info: 4 }),
    );
    assert!(
        matches!(one_up(&mut layer), Event::Status { connection: c, info: 4 } if c == connection)
    );
    give(
        &mut layer,
        FromTransport::Tcp(streams::Event::Writable {
            slot: tcp,
            room: 100,
        }),
    );
    assert!(
        matches!(one_up(&mut layer), Event::Writable { connection: c, room: 100 } if c == connection)
    );
    on(&mut layer, connection, streams::Call::Abort);
    call(&mut layer, Command::Status { connection });
    assert_eq!(
        refused(one_up(&mut layer)).1,
        CallError::ConnectionDoesNotExist
    );
}

/// RFC 9293 3.9.1.1 and 3.10.1: TCP names the slot of each OPEN, in order,
/// or answers that it has no room. A LISTEN record TCP refuses comes back
/// with its buffers and frees its place in the backlog
/// (`Step.refusedListen`); an active OPEN TCP refuses is refused with
/// "error: insufficient resources", its buffers in it, and the user never
/// had its name (`Step.refusedOpen`).
#[test]
fn tcp_names_each_open_in_order_or_refuses_it() {
    let mut layer = layer::<8>();
    call(
        &mut layer,
        Command::Bind {
            endpoint: Ep(false),
            backlog: 1,
            receive: 1,
            send: 2,
        },
    );
    let Event::Bound { binding } = one_up(&mut layer) else {
        panic!()
    };
    let _ = downs(&mut layer);
    call(
        &mut layer,
        Command::Open {
            endpoint: Ep(true),
            receive: 3,
            send: 4,
        },
    );
    let _ = downs(&mut layer);
    give(
        &mut layer,
        FromTransport::Tcp(streams::Event::Refused {
            receive: 1,
            send: 2,
        }),
    );
    assert!(
        matches!(one_up(&mut layer), Event::Released { binding: b, receive: 1, send: 2 } if b == binding)
    );
    give(
        &mut layer,
        FromTransport::Tcp(streams::Event::Refused {
            receive: 3,
            send: 4,
        }),
    );
    let (command, error) = refused(one_up(&mut layer));
    assert_eq!(error, CallError::InsufficientResources);
    assert!(matches!(
        command,
        Command::Open {
            receive: 3,
            send: 4,
            ..
        }
    ));
    // The refused record freed its place: one more fits the backlog of one.
    call(
        &mut layer,
        Command::Listen {
            binding,
            receive: 5,
            send: 6,
        },
    );
    assert!(ups(&mut layer).is_empty());
    assert_eq!(downs(&mut layer).len(), 1);
}

/// RFC 9293 3.10.4, LISTEN STATE: a LISTEN record TCP names after its
/// binding was unbound is closed, and its buffers come back as TCP closes
/// it (`Step.namedReleasing`, `Step.releasedRecord`).
#[test]
fn a_listen_record_named_after_its_unbind_is_closed() {
    let mut layer = layer::<8>();
    call(
        &mut layer,
        Command::Bind {
            endpoint: Ep(false),
            backlog: 1,
            receive: 5,
            send: 6,
        },
    );
    let Event::Bound { binding } = one_up(&mut layer) else {
        panic!()
    };
    let _ = downs(&mut layer);
    call(&mut layer, Command::Unbind { binding });
    let _ = (ups(&mut layer), downs(&mut layer));
    let slot = name_next(&mut layer);
    assert!(matches!(
        downs(&mut layer)[..],
        [ToTransport::Tcp(streams::Command::Stream {
            slot: s,
            call: streams::Call::Close
        })] if s == slot
    ));
    give(
        &mut layer,
        FromTransport::Tcp(streams::Event::Closed {
            slot,
            receive: 5,
            send: 6,
        }),
    );
    assert!(matches!(
        one_up(&mut layer),
        Event::Released {
            receive: 5,
            send: 6,
            ..
        }
    ));
}

const PORT: udp::ReceivePort = udp::ReceivePort {
    address: None,
    port: 53,
    remote: None,
};

const REQUEST: udp::BindRequest = udp::BindRequest {
    address: None,
    port: 53,
    remote: None,
};

fn datagram() -> udp::StepResult<Bytes, u8> {
    udp::StepResult::Arrival(udp::ArrivalResult::Lost {
        port: PORT,
        d: udp::Delivered {
            src_port: Some(9),
            dst_port: 53,
            data: b"q",
            addrs: udp::IpAddrs {
                src: Address::V4(1),
                dst: Address::V4(2),
            },
            checksummed: true,
            specific_destination: None,
        },
    })
}

fn send_request() -> udp::SendRequest<Bytes> {
    udp::SendRequest {
        src_port: 53,
        source: None,
        destination: Address::V4(1),
        dst_port: 9,
        data: b"a",
        options: b"",
        ttl: None,
        tos: None,
        checksum_off: false,
    }
}

fn udp_port<const N: usize>(layer: &mut Layer<N>) -> Name {
    call(layer, Command::UdpBind { request: REQUEST });
    let Event::UdpBound { port } = one_up(layer) else {
        panic!("not bound")
    };
    assert!(matches!(
        downs(layer)[0],
        ToTransport::Udp(UdpDown::Bind(_))
    ));
    port
}

#[test]
fn a_udp_port_is_bound_takes_datagrams_answers_sends_and_closes() {
    let mut layer = layer::<4>();
    let port = udp_port(&mut layer);
    give(
        &mut layer,
        FromTransport::Udp(udp::StepResult::Bind(udp::BindOutcome::Bound(PORT))),
    );
    assert!(
        matches!(one_up(&mut layer), Event::Udp { port: p, result: udp::StepResult::Bind(_) } if p == port)
    );
    give(&mut layer, FromTransport::Udp(datagram()));
    assert!(
        matches!(one_up(&mut layer), Event::Udp { port: p, result: udp::StepResult::Arrival(_) } if p == port)
    );
    call(
        &mut layer,
        Command::Udp {
            port,
            call: UdpCall::Send(send_request()),
        },
    );
    assert!(matches!(
        downs(&mut layer)[0],
        ToTransport::Udp(UdpDown::Send(_))
    ));
    let refused_send = udp::SendOutcome::Refused(udp::SendRefusal::DoesNotFit);
    give(
        &mut layer,
        FromTransport::Udp(udp::StepResult::Send(refused_send)),
    );
    assert!(
        matches!(one_up(&mut layer), Event::Udp { port: p, result: udp::StepResult::Send(_) } if p == port)
    );
    call(&mut layer, Command::UdpClose { port });
    assert!(matches!(downs(&mut layer)[0], ToTransport::Udp(UdpDown::Close(p)) if p.port == 53));
    call(
        &mut layer,
        Command::Udp {
            port,
            call: UdpCall::Send(send_request()),
        },
    );
    assert_eq!(
        refused(one_up(&mut layer)).1,
        CallError::ConnectionDoesNotExist
    );
    give(&mut layer, FromTransport::Udp(udp::StepResult::Closed));
    assert!(matches!(one_up(&mut layer), Event::UdpClosed { port: p } if p == port));
    give(&mut layer, FromTransport::Udp(datagram()));
    assert!(ups(&mut layer).is_empty());
}

#[test]
fn a_port_closed_before_its_bind_is_answered_is_closed_after() {
    let mut layer = layer::<4>();
    let port = udp_port(&mut layer);
    call(&mut layer, Command::UdpClose { port });
    assert!(downs(&mut layer).is_empty());
    give(
        &mut layer,
        FromTransport::Udp(udp::StepResult::Bind(udp::BindOutcome::Bound(PORT))),
    );
    assert_eq!(ups(&mut layer).len(), 1);
    assert!(matches!(
        downs(&mut layer)[0],
        ToTransport::Udp(UdpDown::Close(_))
    ));
    give(&mut layer, FromTransport::Udp(udp::StepResult::Closed));
    assert!(matches!(one_up(&mut layer), Event::UdpClosed { port: p } if p == port));
}

#[test]
fn a_refused_port_closes_at_once() {
    let mut layer = layer::<4>();
    let port = udp_port(&mut layer);
    let refusal = udp::BindOutcome::Refused(udp::BindRefusal::InUse);
    give(
        &mut layer,
        FromTransport::Udp(udp::StepResult::Bind(refusal)),
    );
    let _ = ups(&mut layer);
    call(&mut layer, Command::UdpClose { port });
    assert!(matches!(one_up(&mut layer), Event::UdpClosed { port: p } if p == port));
    assert!(downs(&mut layer).is_empty());
}

#[test]
fn full_outputs_push_back_on_both_sides() {
    let mut layer = layer::<16>();
    for _ in 0..8 {
        call(&mut layer, Command::UdpBind { request: REQUEST });
    }
    assert!(Holds::<Up<Ev>>::holds(&layer));
    assert!(!Room::<Down<Cmd>>::room(&layer));
    assert_eq!(ups(&mut layer).len(), 3);
    assert!(Room::<Down<Cmd>>::room(&layer));
}

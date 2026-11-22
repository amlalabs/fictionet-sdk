extern crate std;

use std::cell::{Cell, RefCell};
use std::vec::Vec;

use fictionet_core::pool::{FreeList, Pool, Slot};
use fictionet_core::{Down, FromIter, Holds, Room, SM, Source, Time, Up};

use crate::{
    Call, CallError, Command, Endpoint, Event, Fixed, FromUdp, Link, Name, Opening, Sockets,
    TcpCommand, TcpEvent, TcpOpening, ToUdp, sockets, streams, udp,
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
/// Two things can be held for connections not yet accepted.
const HELD: usize = 2;
/// The table of links: longer than the record pools here and than the
/// TCP slots the tests name.
const LINKS: usize = 64;
/// The memory: `N` records, as arrays.
type Mem<const N: usize> = Fixed<Ep, u32, u8, (), (), u8, u8, u8, Bytes, u8, N, HELD, LINKS>;
type Layer<const N: usize> = Sockets<Mem<N>>;
type Ev = Event<Mem<8>>;
type Cmd = Command<Mem<8>>;
type Opn = Opening<Mem<8>>;
type To = TcpCommand<Mem<8>>;
type ToOpen = TcpOpening<Mem<8>>;
type From = TcpEvent<Mem<8>>;
type ToU = ToUdp<Mem<8>>;
type FromU = FromUdp<Mem<8>>;
/// TCP's report here: a number, as TCP's own `Report` would be.
const REPORT: streams::Notice<u8, u8> = streams::Notice::Report(3);

fn layer<const N: usize>() -> Layer<N> {
    NEXT_SLOT.with(|n| n.set(40));
    TAKEN.with(|taken| taken.borrow_mut().clear());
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
    /// The calls TCP, as the tests play it, took at once, oldest first, as
    /// the commands they would have been.
    static TAKEN: RefCell<Vec<To>> = const { RefCell::new(Vec::new()) };
}

/// STATUS's answer from TCP as the tests play it.
const INFO: u8 = 4;

/// TCP as the tests play it for the calls made at once: it takes every
/// call, answers STATUS with `INFO`, and keeps each call it took (`TAKEN`).
struct Playing;

impl streams::Calls<Name, (), (), u8, u8> for Playing {
    fn takes(&self, _: &Name, _: &streams::Call<()>) -> bool {
        true
    }

    fn call(
        &mut self,
        _: Time,
        slot: &Name,
        call: streams::Call<()>,
    ) -> streams::Called<streams::Call<()>, u8> {
        let slot = *slot;
        TAKEN.with(|taken| {
            taken
                .borrow_mut()
                .push(streams::Command::Stream { slot, call });
        });
        streams::Called::Taken
    }

    fn set(&mut self, _: Time, slot: &Name, settings: ()) -> streams::Called<(), u8> {
        let slot = *slot;
        TAKEN.with(|taken| {
            taken
                .borrow_mut()
                .push(streams::Command::Set { slot, settings });
        });
        streams::Called::Taken
    }

    fn status(&mut self, _: Time, slot: &Name) -> Result<u8, u8> {
        let slot = *slot;
        TAKEN.with(|taken| taken.borrow_mut().push(streams::Command::Status { slot }));
        Ok(INFO)
    }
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
    give(layer, streams::Event::Named { slot });
    slot
}

/// An active OPEN, named by TCP: the user's connection name and its TCP
/// slot.
fn active<const N: usize>(layer: &mut Layer<N>) -> (Name, Name) {
    opening(
        layer,
        sockets::Opening::Open {
            endpoint: Ep(true),
            receive: 1,
            send: 2,
        },
    );
    assert!(ups(layer).is_empty(), "the name comes with TCP's");
    let down = openings(layer);
    assert!(matches!(
        down[0],
        streams::Opening::Open {
            endpoint: Ep(true),
            receive: 1,
            send: 2
        }
    ));
    let slot = name_next(layer);
    let sockets::Event::Opening { connection } = one_up(layer) else {
        panic!("no name")
    };
    (connection, slot)
}

fn opening<const N: usize>(layer: &mut Layer<N>, opening: Opn) {
    let _ = SM::<Down<Opn>>::step(layer, Time(1), &mut FromIter([Down(opening)].into_iter()));
}

fn call<const N: usize>(layer: &mut Layer<N>, command: Cmd) {
    assert!(layer.call(&mut Playing, Time(1), command).is_none());
}

fn give<const N: usize>(layer: &mut Layer<N>, item: From) {
    let _ = SM::<Up<From>>::step(layer, Time(1), &mut FromIter([Up(item)].into_iter()));
}

fn ups<const N: usize>(layer: &mut Layer<N>) -> Vec<Event<Mem<N>>> {
    let mut out = Vec::new();
    while let Some(Up(event)) = Source::<Up<Event<Mem<N>>>>::next(layer) {
        out.push(event);
    }
    out
}

fn openings<const N: usize>(layer: &mut Layer<N>) -> Vec<ToOpen> {
    let mut out = Vec::new();
    while let Some(Down(item)) = Source::<Down<ToOpen>>::next(layer) {
        out.push(item);
    }
    out
}

/// What TCP was given: the calls it took at once, then the commands the
/// layer gives it of its own.
fn downs<const N: usize>(layer: &mut Layer<N>) -> Vec<To> {
    let mut out = TAKEN.with(|taken| taken.borrow_mut().split_off(0));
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
    opening(
        layer,
        sockets::Opening::Bind {
            endpoint: Ep(false),
            backlog,
            receive: 1,
            send: 2,
        },
    );
    let sockets::Event::Bound { binding } = one_up(layer) else {
        panic!("not bound")
    };
    let mut down = openings(layer);
    assert_eq!(down.len(), 1);
    let streams::Opening::Listen {
        endpoint,
        receive,
        send,
    } = down.remove(0)
    else {
        panic!("no listen")
    };
    assert_eq!((endpoint, receive, send), (Ep(false), 1, 2));
    let slot = name_next(layer);
    assert!(ups(layer).is_empty());
    (binding, slot)
}

fn opened<const N: usize>(layer: &mut Layer<N>, slot: Name, peer: u32) {
    give(layer, streams::Event::Opened { slot, peer });
}

fn on<const N: usize>(layer: &mut Layer<N>, connection: Name, call: Call<Mem<8>>) {
    super::tests::call(layer, sockets::Command::Stream { connection, call });
}

fn refused_opening(event: &Ev) -> (sockets::Asked, u8, u8, CallError) {
    let sockets::Event::RefusedOpening {
        asked,
        receive,
        send,
        error,
    } = *event
    else {
        panic!("no opening refused")
    };
    (asked, receive, send, error)
}

fn refused(event: Ev) -> (Cmd, CallError) {
    let sockets::Event::Refused { command, error } = event else {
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
        matches!(one_up(&mut layer), sockets::Event::NewConnection { binding: b, peer: 7 } if b == binding)
    );
    call(&mut layer, sockets::Command::Accept { binding });
    let sockets::Event::Accepted {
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
        streams::Event::Stream {
            slot,
            notice: streams::Notice::Readable { ready: 2 },
        },
    );
    let sockets::Event::Stream {
        connection: c,
        notice: streams::Notice::Readable { ready },
    } = one_up(&mut layer)
    else {
        panic!()
    };
    assert_eq!((c, ready), (connection, 2));
    call(
        &mut layer,
        sockets::Command::Stream {
            connection,
            call: streams::Call::Send {
                count: 2,
                params: (),
            },
        },
    );
    on(&mut layer, connection, streams::Call::Close);
    let down = downs(&mut layer);
    assert_eq!(down.len(), 2);
    assert!(
        matches!(&down[1], streams::Command::Stream { slot: s, call: streams::Call::Close } if *s == slot)
    );
    give(
        &mut layer,
        streams::Event::Closed {
            slot,
            receive: 1,
            send: 2,
        },
    );
    assert!(
        matches!(one_up(&mut layer), sockets::Event::Closed { connection: c, receive: 1, send: 2 } if c == connection)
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
    call(&mut layer, sockets::Command::Accept { binding });
    assert!(ups(&mut layer).is_empty());
    opened(&mut layer, slot, 3);
    let up = ups(&mut layer);
    assert_eq!(up.len(), 2);
    assert!(matches!(
        up[0],
        sockets::Event::NewConnection { peer: 3, .. }
    ));
    assert!(
        matches!(up[1], sockets::Event::Accepted { connection, peer: 3, .. } if Some(connection) == layer.record_of(slot))
    );
}

#[test]
fn the_backlog_bounds_the_records_and_an_accept_frees_one() {
    let mut layer = layer::<8>();
    let (binding, first) = bound(&mut layer, 2);
    opening(
        &mut layer,
        sockets::Opening::Listen {
            binding,
            receive: 3,
            send: 4,
        },
    );
    let streams::Opening::Listen { .. } = openings(&mut layer).remove(0) else {
        panic!()
    };
    let second = name_next(&mut layer);
    opening(
        &mut layer,
        sockets::Opening::Listen {
            binding,
            receive: 5,
            send: 6,
        },
    );
    let (asked, receive, send, error) = refused_opening(&one_up(&mut layer));
    assert_eq!(error, CallError::InsufficientResources);
    assert!(matches!(asked, sockets::Asked::Listen { binding: b } if b == binding));
    assert_eq!((receive, send), (5, 6));
    opened(&mut layer, second, 1);
    opened(&mut layer, first, 2);
    assert_eq!(ups(&mut layer).len(), 2);
    call(&mut layer, sockets::Command::Accept { binding });
    assert!(
        matches!(one_up(&mut layer), sockets::Event::Accepted { connection, peer: 1, .. } if Some(connection) == layer.record_of(second))
    );
    opening(
        &mut layer,
        sockets::Opening::Listen {
            binding,
            receive: 5,
            send: 6,
        },
    );
    assert!(ups(&mut layer).is_empty());
    assert_eq!(openings(&mut layer).len(), 1);
}

#[test]
fn an_active_open_and_the_calls_closing_refuses() {
    let mut layer = layer::<8>();
    opening(
        &mut layer,
        sockets::Opening::Open {
            endpoint: Ep(false),
            receive: 1,
            send: 2,
        },
    );
    assert_eq!(
        refused_opening(&one_up(&mut layer)).3,
        CallError::RemoteSocketUnspecified
    );
    let (connection, slot) = active(&mut layer);
    opened(&mut layer, slot, 9);
    assert!(matches!(
        one_up(&mut layer),
        sockets::Event::Opened { peer: 9, .. }
    ));
    on(&mut layer, connection, streams::Call::Close);
    call(
        &mut layer,
        sockets::Command::Stream {
            connection,
            call: streams::Call::Send {
                count: 4,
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
        streams::Command::Stream {
            slot: s,
            call: streams::Call::Receive { count: 2 }
        } if s == slot
    ));
}

#[test]
fn unbind_refuses_queued_accepts_and_releases_every_record() {
    let mut layer = layer::<8>();
    let (binding, first) = bound(&mut layer, 3);
    opening(
        &mut layer,
        sockets::Opening::Listen {
            binding,
            receive: 3,
            send: 4,
        },
    );
    let streams::Opening::Listen { .. } = openings(&mut layer).remove(0) else {
        panic!()
    };
    let second = name_next(&mut layer);
    opened(&mut layer, second, 1);
    let _ = ups(&mut layer);
    call(&mut layer, sockets::Command::Unbind { binding });
    let down = downs(&mut layer);
    assert_eq!(down.len(), 2);
    assert!(
        matches!(down[0], streams::Command::Stream { slot, call: streams::Call::Close } if slot == first)
    );
    assert!(
        matches!(down[1], streams::Command::Stream { slot, call: streams::Call::Abort } if slot == second)
    );
    give(
        &mut layer,
        streams::Event::Closed {
            slot: first,
            receive: 1,
            send: 2,
        },
    );
    give(
        &mut layer,
        streams::Event::Closed {
            slot: second,
            receive: 3,
            send: 4,
        },
    );
    let up = ups(&mut layer);
    assert!(matches!(
        up[0],
        sockets::Event::Released {
            receive: 1,
            send: 2,
            ..
        }
    ));
    assert!(matches!(
        up[1],
        sockets::Event::Released {
            receive: 3,
            send: 4,
            ..
        }
    ));
    call(&mut layer, sockets::Command::Accept { binding });
    assert_eq!(
        refused(one_up(&mut layer)).1,
        CallError::ConnectionDoesNotExist
    );
}

#[test]
fn unbind_answers_a_queued_accept_with_closing() {
    let mut layer = layer::<8>();
    let (binding, _) = bound(&mut layer, 1);
    call(&mut layer, sockets::Command::Accept { binding });
    call(&mut layer, sockets::Command::Unbind { binding });
    let (command, error) = refused(one_up(&mut layer));
    assert_eq!(error, CallError::Closing);
    assert!(matches!(command, sockets::Command::Accept { binding: b } if b == binding));
}

#[test]
fn a_full_pool_refuses_and_hands_the_buffers_back() {
    let mut layer = layer::<1>();
    opening(
        &mut layer,
        sockets::Opening::Bind {
            endpoint: Ep(false),
            backlog: 1,
            receive: 5,
            send: 6,
        },
    );
    let (asked, receive, send, error) = refused_opening(&one_up(&mut layer));
    assert_eq!(error, CallError::InsufficientResources);
    assert!(matches!(asked, sockets::Asked::Bind));
    assert_eq!((receive, send), (5, 6));
    opening(
        &mut layer,
        sockets::Opening::Bind {
            endpoint: Ep(false),
            backlog: 0,
            receive: 5,
            send: 6,
        },
    );
    assert_eq!(
        refused_opening(&one_up(&mut layer)).3,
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
        streams::Event::Closed {
            slot: old_slot,
            receive: 1,
            send: 2,
        },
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
    call(layer, sockets::Command::Accept { binding });
    let mut up = ups(layer);
    assert!(!up.is_empty());
    let sockets::Event::Accepted { connection, .. } = up.remove(0) else {
        panic!("not accepted")
    };
    (connection, up)
}

fn report(slot: Name, notice: streams::Notice<u8, u8>) -> From {
    streams::Event::Stream { slot, notice }
}

#[test]
fn what_tcp_tells_of_an_unaccepted_connection_is_held_and_comes_up_after_accept() {
    let mut layer = layer::<8>();
    let (binding, slot) = bound(&mut layer, 1);
    opened(&mut layer, slot, 7);
    let _ = ups(&mut layer);
    give(&mut layer, report(slot, REPORT));
    give(&mut layer, streams::Event::Writable { slot, room: 9 });
    assert!(ups(&mut layer).is_empty());
    let item = report(slot, REPORT);
    assert!(!Room::<Up<From>>::room_for(&layer, &Up(item)));
    let (connection, up) = accept_one(&mut layer, binding);
    assert_eq!(up.len(), 2);
    assert!(
        matches!(up[0], sockets::Event::Stream { connection: c, notice: streams::Notice::Report(3) } if c == connection)
    );
    assert!(
        matches!(up[1], sockets::Event::Writable { connection: c, room: 9 } if c == connection)
    );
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
    assert!(
        matches!(one_up(&mut layer), sockets::Event::Stream { connection: c, .. } if c == connection)
    );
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
    call(&mut layer, sockets::Command::Unbind { binding });
    assert!(matches!(
        downs(&mut layer)[0],
        streams::Command::Stream {
            call: streams::Call::Abort,
            ..
        }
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
    call(&mut layer, sockets::Command::Status { connection });
    assert!(matches!(downs(&mut layer)[0], streams::Command::Status { slot } if slot == tcp));
    assert!(
        matches!(one_up(&mut layer), sockets::Event::Status { connection: c, info: INFO } if c == connection)
    );
    give(
        &mut layer,
        streams::Event::Writable {
            slot: tcp,
            room: 100,
        },
    );
    assert!(
        matches!(one_up(&mut layer), sockets::Event::Writable { connection: c, room: 100 } if c == connection)
    );
    on(&mut layer, connection, streams::Call::Abort);
    call(&mut layer, sockets::Command::Status { connection });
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
    opening(
        &mut layer,
        sockets::Opening::Bind {
            endpoint: Ep(false),
            backlog: 1,
            receive: 1,
            send: 2,
        },
    );
    let sockets::Event::Bound { binding } = one_up(&mut layer) else {
        panic!()
    };
    let _ = (openings(&mut layer), downs(&mut layer));
    opening(
        &mut layer,
        sockets::Opening::Open {
            endpoint: Ep(true),
            receive: 3,
            send: 4,
        },
    );
    let _ = (openings(&mut layer), downs(&mut layer));
    give(
        &mut layer,
        streams::Event::Refused {
            receive: 1,
            send: 2,
        },
    );
    assert!(
        matches!(one_up(&mut layer), sockets::Event::Released { binding: b, receive: 1, send: 2 } if b == binding)
    );
    give(
        &mut layer,
        streams::Event::Refused {
            receive: 3,
            send: 4,
        },
    );
    let (asked, receive, send, error) = refused_opening(&one_up(&mut layer));
    assert_eq!(error, CallError::InsufficientResources);
    assert!(matches!(asked, sockets::Asked::Open));
    assert_eq!((receive, send), (3, 4));
    // The refused record freed its place: one more fits the backlog of one.
    opening(
        &mut layer,
        sockets::Opening::Listen {
            binding,
            receive: 5,
            send: 6,
        },
    );
    assert!(ups(&mut layer).is_empty());
    assert_eq!(openings(&mut layer).len(), 1);
}

/// RFC 9293 3.10.4, LISTEN STATE: a LISTEN record TCP names after its
/// binding was unbound is closed, and its buffers come back as TCP closes
/// it (`Step.namedReleasing`, `Step.releasedRecord`).
#[test]
fn a_listen_record_named_after_its_unbind_is_closed() {
    let mut layer = layer::<8>();
    opening(
        &mut layer,
        sockets::Opening::Bind {
            endpoint: Ep(false),
            backlog: 1,
            receive: 5,
            send: 6,
        },
    );
    let sockets::Event::Bound { binding } = one_up(&mut layer) else {
        panic!()
    };
    let _ = (openings(&mut layer), downs(&mut layer));
    call(&mut layer, sockets::Command::Unbind { binding });
    let _ = (ups(&mut layer), downs(&mut layer));
    let slot = name_next(&mut layer);
    assert!(matches!(
        downs(&mut layer)[..],
        [streams::Command::Stream {
            slot: s,
            call: streams::Call::Close
        }] if s == slot
    ));
    give(
        &mut layer,
        streams::Event::Closed {
            slot,
            receive: 5,
            send: 6,
        },
    );
    assert!(matches!(
        one_up(&mut layer),
        sockets::Event::Released {
            receive: 5,
            send: 6,
            ..
        }
    ));
}

const REQUEST: udp::BindRequest = udp::BindRequest {
    address: None,
    port: 53,
    remote: None,
};

/// A UDP call, dropped when the layer has no room for it.
fn udp_call<const N: usize>(layer: &mut Layer<N>, call: ToU) {
    let _ = layer.call(&mut Playing, Time(1), sockets::Command::Udp(call));
}

#[allow(
    clippy::large_types_passed_by_value,
    reason = "The item is handed to the layer, which takes it by value."
)]
fn udp_give<const N: usize>(layer: &mut Layer<N>, item: FromU) {
    let _ = SM::<Up<FromU>>::step(layer, Time(1), &mut FromIter([Up(item)].into_iter()));
}

fn udp_downs<const N: usize>(layer: &mut Layer<N>) -> Vec<ToU> {
    let mut out = Vec::new();
    while let Some(Down(item)) = Source::<Down<ToU>>::next(layer) {
        out.push(item);
    }
    out
}

#[test]
fn udp_calls_and_what_udp_gives_pass_unchanged_named_by_udps_handles() {
    let mut layer = layer::<4>();
    udp_call(&mut layer, udp::ToUdp::Bind(REQUEST));
    assert!(ups(&mut layer).is_empty());
    assert!(matches!(udp_downs(&mut layer)[..], [udp::ToUdp::Bind(request)] if request.port == 53));
    let handle = tcp_slot(5);
    let bound = udp::FromUdp::Bound {
        outcome: udp::BindOutcome::Bound(udp::ReceivePort {
            address: None,
            port: 53,
            remote: None,
        }),
        handle: Some(handle),
    };
    udp_give(&mut layer, bound);
    assert!(matches!(
        one_up(&mut layer),
        sockets::Event::Udp(udp::FromUdp::Bound { handle: Some(h), .. }) if h == handle
    ));
    udp_call(&mut layer, udp::ToUdp::Close(handle));
    assert!(matches!(udp_downs(&mut layer)[..], [udp::ToUdp::Close(h)] if h == handle));
    udp_give(&mut layer, udp::FromUdp::Closed(handle));
    assert!(
        matches!(one_up(&mut layer), sockets::Event::Udp(udp::FromUdp::Closed(h)) if h == handle)
    );
}

#[test]
fn full_outputs_push_back_on_both_sides() {
    let mut layer = layer::<16>();
    for _ in 0..8 {
        udp_call(&mut layer, udp::ToUdp::Bind(REQUEST));
    }
    assert!(Holds::<Down<ToU>>::holds(&layer));
    assert!(!layer.call_room());
    assert_eq!(udp_downs(&mut layer).len(), 4);
    assert!(layer.call_room());
}

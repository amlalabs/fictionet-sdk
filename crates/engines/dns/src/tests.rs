//! Properties of the engine, checked against the spec's rules on generated
//! inputs: admission, credit, connection loss and the output queue.

use crate::*;

type Engine = Dns<8, 2, 4, 8, 8, 2, 2>;

fn config() -> Config<2, 2> {
    Config {
        work_limit: 1,
        max_retained: 8,
        max_lookups: 6,
        udp_receive: 1232,
        udp_minimum: 2000,
        no_history: 5000,
        retry_limit: 4,
        tcp_wait: 10000,
        server_idle: 5000,
        sources: [endpoint(1, 50000), endpoint(2, 50000)],
        source_count: 1,
        excluded: [5000, 0],
        excluded_count: 1,
        unicast: [address(1), address(2)],
        unicast_count: 2,
    }
}

fn address(last: u8) -> Address {
    let mut addr = [0; 16];
    addr[0] = 192;
    addr[1] = 0;
    addr[2] = 2;
    addr[3] = last;
    Address { addr, wide: false }
}

fn address_of(endpoint: Endpoint) -> Address {
    Address {
        addr: endpoint.addr,
        wide: endpoint.wide,
    }
}

fn endpoint(last: u8, port: u16) -> Endpoint {
    let mut addr = [0; 16];
    addr[0] = 192;
    addr[1] = 0;
    addr[2] = 2;
    addr[3] = last;
    Endpoint {
        addr,
        wide: false,
        port,
    }
}

fn name(labels: &[&[u8]]) -> Name {
    let mut wire = std::vec::Vec::new();
    for label in labels {
        wire.push(label.len() as u8);
        wire.extend_from_slice(label);
    }
    wire.push(0);
    Name::from_wire(&wire).expect("name fits")
}

fn request(handle: u64, deadline: u64) -> Lookup<2> {
    Lookup {
        handle,
        question: Question {
            name: name(&[b"www", b"example"]),
            qtype: 1,
            qclass: 1,
        },
        servers: [endpoint(53, 53), endpoint(54, 53)],
        server_count: 2,
        sources: [crate::Address::ZERO; 2],
        deadline,
        tcp_first: false,
        edns: EdnsMode::Optional,
    }
}

fn drain(engine: &mut Engine) -> std::vec::Vec<Output> {
    let mut out = std::vec::Vec::new();
    while let Some(o) = engine.step(Input::Drain) {
        out.push(o);
    }
    out
}

#[test]
fn names_are_valid_exactly_when_labels_fit() {
    assert!(Name::ROOT.valid());
    assert!(name(&[b"a", b"bc"]).valid());
    let long = [b'x'; 63];
    assert!(name(&[&long]).valid());
    let too_long = [b'x'; 64];
    assert!(!name(&[&too_long]).valid());
    // Four 63-octet labels and the root are 257 octets: no wire form.
    assert!(Name::from_wire(&[0u8; 256]).is_none());
    // Missing root, or octets after it.
    assert!(!Name::from_wire(&[1, b'a']).expect("fits").valid());
    assert!(!Name::from_wire(&[0, 0]).expect("fits").valid());
    assert!(!Name::from_wire(&[]).expect("fits").valid());
}

/// `max_lookups` bounds the outstanding lookups apart from the credits:
/// the table must hold that many, and a lookup past it is busy while
/// credit remains.
#[test]
fn max_lookups_bounds_the_table_and_admission() {
    let one = Config {
        max_lookups: 1,
        ..config()
    };
    assert!(Dns::<1, 2, 4, 8, 8, 2, 2>::new(one).is_some());
    let two = Config {
        max_lookups: 2,
        ..config()
    };
    assert!(Dns::<1, 2, 4, 8, 8, 2, 2>::new(two).is_none());
    let none = Config {
        max_lookups: 0,
        ..config()
    };
    assert!(Engine::new(none).is_none());
    let mut engine = Dns::<1, 2, 4, 8, 8, 2, 2>::new(one).expect("valid config");
    assert!(engine.step(Input::Lookup(request(1, 1000))).is_none());
    assert_eq!(engine.lookups(), 1);
    assert!(engine.credit_room());
    assert!(matches!(
        engine.step(Input::Lookup(request(2, 1000))),
        Some(Output::Failed {
            handle: 2,
            why: Failure::Busy
        })
    ));
}

/// A source is a bound endpoint (`Config.Valid`): `new` refuses a source
/// row with port 0, in either position, and ignores rows past the count.
#[test]
fn new_refuses_a_source_with_port_zero() {
    for (first, second) in [(0, 50000), (50000, 0)] {
        let config = Config {
            sources: [endpoint(1, first), endpoint(2, second)],
            source_count: 2,
            ..config()
        };
        assert!(Engine::new(config).is_none());
    }
    let unused = Config {
        sources: [endpoint(1, 50000), endpoint(2, 0)],
        source_count: 1,
        ..config()
    };
    assert!(Engine::new(unused).is_some());
}

/// `Config.Valid` on the unicast table: `new` refuses a source whose
/// address is not one of the host's unicast addresses.
#[test]
fn new_refuses_a_source_outside_the_unicast_addresses() {
    let foreign = Config {
        sources: [endpoint(3, 50000), endpoint(2, 50000)],
        ..config()
    };
    assert!(Engine::new(foreign).is_none());
}

/// Runs `body` on a thread with room on its stack for an engine at the
/// spec's default sizes (about 14 MB, built by value by `Dns::new`).
fn with_big_stack(body: fn()) {
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(body)
        .expect("thread")
        .join()
        .expect("no panic");
}

type Defaults = Dns<256, 4, 128, 65536, 65536, 2, 2>;

/// The spec's default budgets (`Config`: 128 units of work, 65536 retained
/// credits, 256 lookups, a 4096-octet UDP offer) fit tables of 256 lookups
/// with 128 transmissions each, and 65536 queued outputs, connections and
/// opens; one more lookup than the table holds, or more in-flight
/// transmissions than the ports from 1024 up, does not.
#[test]
fn the_spec_defaults_build_an_engine() {
    with_big_stack(|| {
        let defaults = Config {
            work_limit: 128,
            max_retained: 65536,
            max_lookups: 256,
            udp_receive: 4096,
            udp_minimum: 2000,
            no_history: 5000,
            retry_limit: 4,
            tcp_wait: 10000,
            server_idle: 5000,
            excluded: [0, 0],
            excluded_count: 0,
            ..config()
        };
        let engine = Defaults::new(defaults).expect("the defaults fit");
        assert!(engine.lookup_room());
        let more = Config {
            max_lookups: 257,
            ..defaults
        };
        assert!(Defaults::new(more).is_none());
        // 504 lookups of 128 transmissions are 64512 ports: one too many.
        let ports = Config {
            max_lookups: 504,
            ..defaults
        };
        assert!(Dns::<504, 1, 128, 65536, 65536, 2, 2>::new(ports).is_none());
        let fits = Config {
            max_lookups: 503,
            ..defaults
        };
        assert!(Dns::<504, 1, 128, 65536, 65536, 2, 2>::new(fits).is_some());
    });
}

#[test]
fn admission_follows_the_room_test() {
    let mut engine = Engine::new(config()).expect("valid config");
    for handle in 0..8 {
        let room = engine.lookup_room();
        let before = engine.lookups();
        let answer = engine.step(Input::Lookup(request(handle, 1000)));
        if room {
            assert!(answer.is_none());
            assert_eq!(engine.lookups(), before + 1);
        } else {
            assert!(matches!(
                answer,
                Some(Output::Failed {
                    why: Failure::Busy,
                    ..
                })
            ));
            assert_eq!(engine.lookups(), before);
        }
    }
}

#[test]
fn a_new_engine_holds_nothing() {
    let engine = Engine::new(config()).expect("valid config");
    assert_eq!(engine.retained(), 0);
    assert_eq!(engine.lookups(), 0);
    assert!(engine.lookup_room());
    assert!(
        Engine::new(Config {
            work_limit: 0,
            ..config()
        })
        .is_none()
    );
    assert!(
        Engine::new(Config {
            max_retained: 9,
            ..config()
        })
        .is_none()
    );
}

#[test]
fn lookups_reserve_credit_and_refuse_when_none_is_left() {
    let mut engine = Engine::new(config()).expect("valid config");
    // Each lookup reserves 2 * work_limit + 1 = 3 of 8 credits.
    for handle in 0..2 {
        assert!(engine.step(Input::Lookup(request(handle, 100))).is_none());
        assert_eq!(engine.retained(), 3 * (handle + 1));
    }
    assert_eq!(engine.lookups(), 2);
    let refused = engine.step(Input::Lookup(request(9, 100)));
    assert!(matches!(
        refused,
        Some(Output::Failed {
            handle: 9,
            why: Failure::Busy
        })
    ));
    assert_eq!(engine.lookups(), 2);
    // A handle in use is ignored, whatever room there is.
    assert!(engine.step(Input::Lookup(request(0, 100))).is_none());
    assert_eq!(engine.retained(), 6);
}

#[test]
fn invalid_and_expired_lookups_fail_without_being_kept() {
    let mut engine = Engine::new(config()).expect("valid config");
    let mut duplicate = request(1, 100);
    duplicate.servers[1] = duplicate.servers[0];
    let mut no_servers = request(2, 100);
    no_servers.server_count = 0;
    let mut transfer = request(3, 100);
    transfer.question.qtype = 252;
    let expired = request(4, 0);
    for bad in [duplicate, no_servers, transfer] {
        assert!(engine.step(Input::Lookup(bad)).is_none());
    }
    assert!(engine.step(Input::Lookup(expired)).is_none());
    assert_eq!(engine.lookups(), 0);
    let out = drain(&mut engine);
    assert_eq!(out.len(), 4);
    for (o, handle) in out.iter().zip(1..) {
        match o {
            Output::Failed { handle: h, why } => {
                assert_eq!(*h, handle);
                if handle == 4 {
                    assert!(matches!(why, Failure::Timeout));
                } else {
                    assert!(matches!(why, Failure::BadRequest));
                }
            }
            _ => panic!("only failures"),
        }
    }
    assert_eq!(engine.retained(), 0);
}

#[test]
fn connections_open_close_and_abort() {
    let mut engine = Engine::new(config()).expect("valid config");
    let client = endpoint(1, 40000);
    for key in 0..3u64 {
        let connection = Connection {
            key,
            local: client,
            remote: endpoint(53 + key as u8, 53),
            client: true,
            activity: 0,
        };
        assert!(engine.step(Input::Established(connection)).is_none());
    }
    assert_eq!(engine.connections(), 3);
    assert!(engine.step(Input::Closed { key: 1 }).is_none());
    assert_eq!(engine.connections(), 2);
    assert!(!engine.has_connection(1));
    assert!(engine.has_connection(0) && engine.has_connection(2));
    // Aborting a connection that is gone does nothing; a live one closes.
    assert!(engine.step(Input::AbortConnection { key: 1 }).is_none());
    assert_eq!(engine.queued(), 0);
    assert!(engine.step(Input::AbortConnection { key: 2 }).is_none());
    assert_eq!(engine.connections(), 1);
    let out = drain(&mut engine);
    assert!(matches!(out.as_slice(), [Output::Close { key: 2 }]));
}

#[test]
fn the_queue_drains_in_order_and_partial_reads_change_nothing() {
    let mut engine = Engine::new(config()).expect("valid config");
    for handle in 10..14 {
        let mut bad = request(handle, 100);
        bad.server_count = 0;
        engine.step(Input::Lookup(bad));
        engine.step(Input::PartialRead { key: handle });
    }
    let handles: std::vec::Vec<u64> = drain(&mut engine)
        .iter()
        .map(|o| match o {
            Output::Failed { handle, .. } => *handle,
            _ => u64::MAX,
        })
        .collect();
    assert_eq!(handles, [10, 11, 12, 13]);
    assert!(engine.step(Input::Drain).is_none());
}

#[test]
fn one_entropy_draw_is_held_until_used() {
    let mut engine = Engine::new(config()).expect("valid config");
    engine.step(Input::Entropy {
        id: 7,
        port: 5000,
        case: [0; 32],
    });
    engine.step(Input::Entropy {
        id: 8,
        port: 6000,
        case: [0; 32],
    });
    assert!(matches!(
        engine.draw,
        Some(Draw {
            id: 7,
            port: 5000,
            ..
        })
    ));
}

#[test]
fn a_lost_connection_reschedules_only_its_transmissions() {
    let mut engine = Engine::new(config()).expect("valid config");
    engine.step(Input::Lookup(request(1, 100)));
    let slot = engine.lookups.slot(0);
    let row = &mut engine.lookups.rows[slot];
    row.attempts[0] = Attempt {
        route: Route::Tcp { key: 5 },
        id: 1,
        opt: None,
        sent: 0,
        case: [0; 32],
    };
    row.attempts[1] = Attempt {
        route: Route::Tcp { key: 6 },
        id: 2,
        opt: None,
        sent: 0,
        case: [0; 32],
    };
    row.attempt_count = 2;
    row.next = 50;
    engine.step(Input::Closed { key: 7 });
    assert_eq!(engine.lookups.rows[engine.lookups.slot(0)].attempt_count, 2);
    assert_eq!(engine.lookups.rows[engine.lookups.slot(0)].next, 50);
    engine.step(Input::Closed { key: 5 });
    assert_eq!(engine.lookups.rows[engine.lookups.slot(0)].attempt_count, 1);
    assert!(
        engine.lookups.rows[engine.lookups.slot(0)].attempts[0]
            .route
            .is_tcp(6)
    );
    assert_eq!(
        engine.lookups.rows[engine.lookups.slot(0)].next,
        engine.now()
    );
}

fn two_sends() -> Engine {
    Engine::new(Config {
        work_limit: 2,
        max_retained: 8,
        ..config()
    })
    .expect("valid config")
}

#[test]
fn a_due_udp_lookup_waits_for_a_draw_and_sends_with_it() {
    let mut engine = two_sends();
    engine.step(Input::Lookup(request(1, 100_000)));
    engine.step(Input::Tick { elapsed_ms: 0 });
    assert_eq!(engine.queued(), 0);
    assert_eq!(engine.lookups.rows[engine.lookups.slot(0)].remaining, 2);
    engine.step(Input::Entropy {
        id: 77,
        port: 40000,
        case: [0; 32],
    });
    engine.step(Input::Tick { elapsed_ms: 0 });
    assert!(engine.draw.is_none());
    let out = drain(&mut engine);
    let source = config().sources[0];
    match out.as_slice() {
        [Output::Query { route, id, opt, .. }] => {
            assert_eq!(*id, 77);
            assert_eq!(*opt, Some(1232));
            match route {
                Route::Udp { local, remote } => {
                    assert_eq!(local.port, 40000);
                    assert!(local.same_addr(&source));
                    assert!(remote.same(&request(1, 0).servers[0]));
                }
                Route::Tcp { .. } => panic!("UDP first"),
            }
        }
        _ => panic!("one query"),
    }
    let row = &engine.lookups.rows[engine.lookups.slot(0)];
    assert_eq!(row.remaining, 1);
    assert_eq!(row.attempt_count, 1);
    assert_eq!(row.sent_count, 1);
    // RFC 1035 section 7.2: no sooner than 1.5 times the assumed RTT.
    assert!(row.next >= 7500);
    // Not due yet: nothing more is sent, even with a draw.
    engine.step(Input::Entropy {
        id: 78,
        port: 40001,
        case: [0; 32],
    });
    engine.step(Input::Tick { elapsed_ms: 10 });
    assert_eq!(engine.queued(), 0);
    // Due: the other server is next in the round.
    engine.step(Input::Tick { elapsed_ms: 7500 });
    match drain(&mut engine).as_slice() {
        [Output::Query { route, id: 78, .. }] => match route {
            Route::Udp { remote, .. } => assert!(remote.same(&request(1, 0).servers[1])),
            Route::Tcp { .. } => panic!("UDP"),
        },
        _ => panic!("one query"),
    }
}

#[test]
fn queries_name_their_lookup_and_a_cancel_takes_back_only_its_own() {
    let mut engine = Engine::new(config()).expect("valid config");
    engine.step(Input::Lookup(request(1, 100_000)));
    engine.step(Input::Lookup(request(2, 100_000)));
    for (id, port) in [(70, 40000), (71, 40001)] {
        engine.step(Input::Entropy {
            id,
            port,
            case: [0; 32],
        });
        engine.step(Input::Tick { elapsed_ms: 0 });
    }
    // Two queued queries and two lookups with one credit each left.
    assert_eq!(engine.queued(), 2);
    assert_eq!(engine.retained(), 4);
    // Lookup 1 is cancelled while both its query and lookup 2's are queued:
    // its query and its credit go, lookup 2's stay.
    assert!(engine.step(Input::Cancel { handle: 1 }).is_none());
    assert_eq!(engine.lookups(), 1);
    assert_eq!(engine.handle_at(0), Some(2));
    assert_eq!(engine.handle_at(1), None);
    assert_eq!(engine.retained(), 2);
    match drain(&mut engine).as_slice() {
        [
            Output::Query {
                handle: 2, id: 71, ..
            },
        ] => {}
        _ => panic!("only lookup 2's query"),
    }
    // Lookup 2 runs out of work and its result is queued; nothing is ever
    // queued for lookup 1.
    for (id, port) in [(72, 40002), (73, 40003)] {
        engine.step(Input::Entropy {
            id,
            port,
            case: [0; 32],
        });
        engine.step(Input::Tick { elapsed_ms: 7500 });
    }
    assert_eq!(engine.lookups(), 0);
    assert_eq!(engine.queued(), 1);
    // A cancel takes back a queued result too.
    engine.step(Input::Cancel { handle: 2 });
    assert_eq!(engine.queued(), 0);
    assert_eq!(engine.retained(), 0);
    assert!(drain(&mut engine).is_empty());
}

#[test]
fn an_unusable_or_taken_draw_is_used_up_unsent() {
    let mut engine = two_sends();
    engine.step(Input::Lookup(request(1, 100_000)));
    // Port 5000 is excluded, port 80 is below 1024.
    for port in [5000, 80] {
        engine.step(Input::Entropy {
            id: 1,
            port,
            case: [0; 32],
        });
        engine.step(Input::Tick { elapsed_ms: 0 });
        assert!(engine.draw.is_none());
        assert_eq!(engine.queued(), 0);
        assert_eq!(engine.lookups.rows[engine.lookups.slot(0)].remaining, 2);
    }
    // A port another lookup has in flight is taken.
    engine.step(Input::Entropy {
        id: 1,
        port: 2000,
        case: [0; 32],
    });
    engine.step(Input::Tick { elapsed_ms: 0 });
    assert_eq!(drain(&mut engine).len(), 1);
    engine.step(Input::Lookup(request(2, 100_000)));
    engine.step(Input::Entropy {
        id: 2,
        port: 2000,
        case: [0; 32],
    });
    engine.step(Input::Tick { elapsed_ms: 0 });
    assert!(engine.draw.is_none());
    assert_eq!(engine.queued(), 0);
}

#[test]
fn deadlines_and_used_up_work_finish_lookups() {
    let mut engine = Engine::new(config()).expect("valid config");
    engine.step(Input::Lookup(request(1, 100_000)));
    engine.step(Input::Lookup(request(2, 1000)));
    engine.step(Input::Entropy {
        id: 5,
        port: 3000,
        case: [0; 32],
    });
    // Lookup 1 sends its one unit of work; lookup 2 waits for a draw.
    engine.step(Input::Tick { elapsed_ms: 0 });
    assert_eq!(drain(&mut engine).len(), 1);
    // Lookup 1's query is in flight until `next` (7500 ms): an early tick
    // must wait for its reply instead of exhausting it immediately.
    engine.step(Input::Tick { elapsed_ms: 200 });
    assert_eq!(drain(&mut engine).len(), 0);
    // Lookup 2 times out at t = 1000 ms while lookup 1 is still waiting.
    engine.step(Input::Tick { elapsed_ms: 800 });
    let out = drain(&mut engine);
    assert!(matches!(
        out.as_slice(),
        [Output::Failed {
            handle: 2,
            why: Failure::Timeout
        }]
    ));
    // Once lookup 1's retry wait elapses (t = 7500 ms) with no work left,
    // it finishes as exhausted.
    engine.step(Input::Tick { elapsed_ms: 6500 });
    let out = drain(&mut engine);
    assert!(matches!(
        out.as_slice(),
        [Output::Failed {
            handle: 1,
            why: Failure::Exhausted
        }]
    ));
    assert_eq!(engine.retained(), 0);
}

#[test]
fn tcp_lookups_share_one_open_and_send_on_the_connection() {
    let mut engine = two_sends();
    let mut first = request(1, 100_000);
    first.tcp_first = true;
    first.server_count = 1;
    let mut second = request(2, 100_000);
    second.tcp_first = true;
    second.server_count = 1;
    engine.step(Input::Lookup(first));
    engine.step(Input::Lookup(second));
    engine.step(Input::Tick { elapsed_ms: 0 });
    let out = drain(&mut engine);
    assert!(matches!(out.as_slice(), [Output::Connect { .. }]));
    assert_eq!(engine.opening(), 1);
    let (local, remote) = match out[0] {
        Output::Connect { local, remote } => (local, remote),
        _ => panic!("connect"),
    };
    engine.step(Input::Established(Connection {
        key: 9,
        local,
        remote,
        client: true,
        activity: engine.now(),
    }));
    assert_eq!(engine.opening(), 0);
    engine.step(Input::Entropy {
        id: 3,
        port: 0,
        case: [0; 32],
    });
    engine.step(Input::Tick { elapsed_ms: 0 });
    assert!(matches!(
        drain(&mut engine).as_slice(),
        [Output::Query {
            route: Route::Tcp { key: 9 },
            id: 3,
            ..
        }]
    ));
    // Lookup 1 used its two units of work (the open and the send), but its
    // TCP query is still in flight until `tcp_wait` (10000 ms).
    engine.step(Input::Tick { elapsed_ms: 1 });
    assert!(drain(&mut engine).is_empty());
    assert_eq!(engine.lookups(), 1);
    assert_eq!(engine.connections(), 1);
    // Once `tcp_wait` elapses without a reply, lookup 1 finishes as
    // exhausted and its now-idle TCP connection closes.
    engine.step(Input::Tick { elapsed_ms: 9999 });
    assert!(matches!(
        drain(&mut engine).as_slice(),
        [
            Output::Failed {
                handle: 1,
                why: Failure::Exhausted
            },
            Output::Close { key: 9 }
        ]
    ));
}

#[test]
fn work_limit_4_waits_for_in_flight_tcp_reply() {
    // Reproduces the app-over-stream scenario with `work_limit = 4`:
    // 1) UDP send (work 4 -> 3)
    // 2) TC reply -> `retry_tcp` (work 3 -> 2)
    // 3) TCP connect (`start_open`, work 2 -> 1)
    // 4) TCP query send (work 1 -> 0, `next = now + tcp_wait`)
    // Intermediate ticks before `tcp_wait` must NOT exhaust the lookup while
    // the TCP reply is in flight.
    type Engine4 = Dns<2, 2, 4, 16, 16, 2, 2>;
    let mut cfg = config();
    cfg.work_limit = 4;
    cfg.max_retained = 16;
    cfg.max_lookups = 2;
    let mut engine = Engine4::new(cfg).expect("valid config");
    let drain4 = |eng: &mut Engine4| -> std::vec::Vec<Output> {
        let mut out = std::vec::Vec::new();
        while let Some(item) = eng.step(Input::Drain) {
            out.push(item);
        }
        out
    };
    let mut req = request(1, 100_000);
    req.server_count = 1;
    engine.step(Input::Lookup(req));
    engine.step(Input::Entropy {
        id: 11,
        port: 40011,
        case: [0; 32],
    });
    engine.step(Input::Tick { elapsed_ms: 0 });
    assert!(matches!(
        drain4(&mut engine).as_slice(),
        [Output::Query {
            route: Route::Udp { .. },
            id: 11,
            ..
        }]
    ));
    // Truncated UDP reply triggers TCP fallback (work 3 -> 2).
    let slot = engine.lookups.slot(0);
    engine.retry_tcp(slot, 0);
    // Next tick opens TCP connection (work 2 -> 1).
    engine.step(Input::Tick { elapsed_ms: 10 });
    let out = drain4(&mut engine);
    let (local, remote) = match out.as_slice() {
        [Output::Connect { local, remote }] => (*local, *remote),
        _ => panic!("expected TCP connect"),
    };
    engine.step(Input::Established(Connection {
        key: 42,
        local,
        remote,
        client: true,
        activity: engine.now(),
    }));
    engine.step(Input::Entropy {
        id: 12,
        port: 0,
        case: [0; 32],
    });
    // Next tick sends the TCP query (work 1 -> 0, next = 20 + 10000 = 10020).
    engine.step(Input::Tick { elapsed_ms: 10 });
    assert!(matches!(
        drain4(&mut engine).as_slice(),
        [Output::Query {
            route: Route::Tcp { key: 42 },
            id: 12,
            ..
        }]
    ));
    assert_eq!(engine.lookups.rows[slot].remaining, 0);
    // While the TCP reply is in flight, ticking 100 ms must keep both the
    // lookup and its TCP connection alive and still match the incoming reply.
    engine.step(Input::Tick { elapsed_ms: 100 });
    assert!(drain4(&mut engine).is_empty());
    assert_eq!(engine.lookups(), 1);
    assert_eq!(engine.connections(), 1);
    let reply_bytes = [0u8, 12, 0x80, 0x00, 0, 0, 0, 0, 0, 0, 0, 0];
    let reply_msg = crate::message::Message {
        octets: Received(reply_bytes.to_vec()),
        question_at: 12,
        question_end: 12,
        records: [crate::message::Record::ZERO; 1],
        answers: 0,
        authorities: 0,
        additionals: 0,
    };
    assert_eq!(engine.reply_lookup(&Route::Tcp { key: 42 }, &reply_msg), 0);
    // If no reply arrives before `tcp_wait` (10000 ms from send at t=20),
    // the lookup exhausts at t = 10020 and the connection closes.
    engine.step(Input::Tick { elapsed_ms: 9899 });
    assert!(drain4(&mut engine).is_empty());
    assert_eq!(engine.lookups(), 1);
    engine.step(Input::Tick { elapsed_ms: 1 });
    assert!(matches!(
        drain4(&mut engine).as_slice(),
        [
            Output::Failed {
                handle: 1,
                why: Failure::Exhausted
            },
            Output::Close { key: 42 }
        ]
    ));
}

#[test]
fn idle_client_connections_close_on_the_next_tick() {
    let mut engine = Engine::new(config()).expect("valid config");
    engine.step(Input::Established(Connection {
        key: 4,
        local: endpoint(1, 40000),
        remote: endpoint(53, 53),
        client: false,
        activity: 0,
    }));
    engine.step(Input::Established(Connection {
        key: 5,
        local: endpoint(1, 40001),
        remote: endpoint(53, 53),
        client: true,
        activity: 0,
    }));
    engine.step(Input::Tick { elapsed_ms: 1 });
    assert!(matches!(
        drain(&mut engine).as_slice(),
        [Output::Close { key: 5 }]
    ));
    // The server connection waits out its idle time.
    engine.step(Input::Tick { elapsed_ms: 5000 });
    assert!(matches!(
        drain(&mut engine).as_slice(),
        [Output::Close { key: 4 }]
    ));
    assert_eq!(engine.connections(), 0);
}

/// A connection to a server that a TCP lookup asks next is not idle: the
/// lookup waits for a draw to send on it (RFC 7766 section 6.2.1). It
/// closes once the lookup has ended.
#[test]
fn a_connection_a_lookup_waits_to_use_stays_open() {
    let mut engine = Engine::new(config()).expect("valid config");
    for (handle, server) in [(1, 53), (2, 54)] {
        let mut lookup = request(handle, 9000);
        lookup.tcp_first = true;
        lookup.server_count = 1;
        lookup.servers[0] = endpoint(server, 53);
        engine.step(Input::Lookup(lookup));
        engine.step(Input::Established(Connection {
            key: handle,
            local: endpoint(1, 40000 + handle as u16),
            remote: endpoint(server, 53),
            client: true,
            activity: 0,
        }));
    }
    // One draw: lookup 1 sends, lookup 2 waits with its connection open.
    engine.step(Input::Entropy {
        id: 7,
        port: 40000,
        case: [0; 32],
    });
    engine.step(Input::Tick { elapsed_ms: 1 });
    assert!(matches!(
        drain(&mut engine).as_slice(),
        [Output::Query { handle: 1, .. }]
    ));
    engine.step(Input::Entropy {
        id: 8,
        port: 40000,
        case: [0; 32],
    });
    engine.step(Input::Tick { elapsed_ms: 1 });
    assert!(matches!(
        drain(&mut engine).as_slice(),
        [Output::Query {
            handle: 2,
            route: Route::Tcp { key: 2 },
            ..
        }]
    ));
    engine.step(Input::Tick { elapsed_ms: 9000 });
    let closed = drain(&mut engine);
    for key in [1, 2] {
        assert!(
            closed
                .iter()
                .any(|o| matches!(o, Output::Close { key: k } if *k == key))
        );
    }
}

/// A drained query carries its question: it stays the question it was
/// sent with after its lookup expires and a new lookup takes the slot.
#[test]
fn a_drained_query_keeps_its_question_after_its_slot_is_reused() {
    let mut engine = two_sends();
    engine.step(Input::Lookup(request(1, 100)));
    let slot = engine.lookups.slot(0);
    engine.step(Input::Entropy {
        id: 7,
        port: 40000,
        case: [0; 32],
    });
    engine.step(Input::Tick { elapsed_ms: 0 });
    let mut sent = drain(&mut engine);
    assert_eq!(sent.len(), 1);
    let held = sent.remove(0);
    assert!(matches!(held, Output::Query { .. }));
    engine.step(Input::Tick { elapsed_ms: 100 });
    assert!(matches!(
        drain(&mut engine).as_slice(),
        [Output::Failed {
            handle: 1,
            why: Failure::Timeout
        }]
    ));
    let mut other = request(2, 100_000);
    other.question.name = name(&[b"other", b"test"]);
    other.question.qtype = 28;
    engine.step(Input::Lookup(other));
    assert_eq!(engine.lookups.slot(0), slot);
    engine.step(Input::Entropy {
        id: 8,
        port: 40001,
        case: [0; 32],
    });
    engine.step(Input::Tick { elapsed_ms: 0 });
    match drain(&mut engine).as_slice() {
        [Output::Query { question, .. }] => {
            assert_eq!(question.name.bytes(), other.question.name.bytes());
            assert_eq!(question.qtype, 28);
        }
        _ => panic!("one query"),
    }
    match held {
        Output::Query { id, question, .. } => {
            assert_eq!(id, 7);
            assert_eq!(question.name.bytes(), name(&[b"www", b"example"]).bytes());
            assert_eq!(question.qtype, 1);
        }
        _ => panic!("a query"),
    }
}

fn endpoint6(last: u8, port: u16) -> Endpoint {
    let mut addr = [0; 16];
    addr[0] = 0x20;
    addr[1] = 0x01;
    addr[2] = 0x0d;
    addr[3] = 0xb8;
    addr[15] = last;
    Endpoint {
        addr,
        wide: true,
        port,
    }
}

/// An engine with sources `first` then `second`, two units of work.
fn two_sources(first: Endpoint, second: Endpoint) -> Engine {
    Engine::new(Config {
        work_limit: 2,
        sources: [first, second],
        source_count: 2,
        unicast: [address_of(first), address_of(second)],
        ..config()
    })
    .expect("valid config")
}

/// A lookup to one IPv6 server.
fn request6(handle: u64, tcp_first: bool) -> Lookup<2> {
    Lookup {
        servers: [endpoint6(53, 53), endpoint6(54, 53)],
        server_count: 1,
        sources: [crate::Address::ZERO; 2],
        tcp_first,
        ..request(handle, 100_000)
    }
}

/// RFC 791 section 3.1 and RFC 8200 section 3 (`SameFamily`): a query to
/// an IPv6 server goes from the IPv6 source, in either source order.
#[test]
fn a_udp_query_goes_from_a_source_of_the_servers_family() {
    for (first, second) in [
        (endpoint(1, 50000), endpoint6(1, 50000)),
        (endpoint6(1, 50000), endpoint(1, 50000)),
    ] {
        let mut engine = two_sources(first, second);
        engine.step(Input::Lookup(request6(1, false)));
        engine.step(Input::Entropy {
            id: 9,
            port: 40000,
            case: [0; 32],
        });
        engine.step(Input::Tick { elapsed_ms: 0 });
        match drain(&mut engine).as_slice() {
            [
                Output::Query {
                    route: Route::Udp { local, remote },
                    ..
                },
            ] => {
                assert!(local.wide);
                assert!(local.same_addr(&endpoint6(1, 50000)));
                assert_eq!(local.port, 40000);
                assert!(remote.same(&endpoint6(53, 53)));
            }
            _ => panic!("one UDP query"),
        }
    }
}

/// The TCP open to an IPv6 server goes from the IPv6 source, in either
/// source order.
#[test]
fn a_tcp_open_goes_from_a_source_of_the_servers_family() {
    for (first, second) in [
        (endpoint(1, 50000), endpoint6(1, 50000)),
        (endpoint6(1, 50000), endpoint(1, 50000)),
    ] {
        let mut engine = two_sources(first, second);
        engine.step(Input::Lookup(request6(1, true)));
        engine.step(Input::Tick { elapsed_ms: 0 });
        match drain(&mut engine).as_slice() {
            [Output::Connect { local, remote }] => {
                assert!(local.same(&endpoint6(1, 50000)));
                assert!(remote.same(&endpoint6(53, 53)));
            }
            _ => panic!("one open"),
        }
    }
}

/// With no source of the server's family nothing can be sent: the server
/// is skipped like a removed one, so the lookup has no server left and
/// fails, over UDP and over TCP, with a draw held or not.
#[test]
fn no_source_of_the_servers_family_leaves_no_server() {
    for tcp_first in [false, true] {
        for draw in [false, true] {
            let mut engine = two_sources(endpoint(1, 50000), endpoint(2, 50000));
            engine.step(Input::Lookup(request6(1, tcp_first)));
            if draw {
                engine.step(Input::Entropy {
                    id: 9,
                    port: 40000,
                    case: [0; 32],
                });
            }
            engine.step(Input::Tick { elapsed_ms: 0 });
            assert!(matches!(
                drain(&mut engine).as_slice(),
                [Output::Failed {
                    handle: 1,
                    why: Failure::NoServers
                }]
            ));
            assert_eq!(engine.lookups(), 0);
            assert_eq!(engine.retained(), 0);
        }
    }
}

#[test]
fn a_tick_past_the_clock_limit_is_refused_and_changes_nothing() {
    let mut engine = two_sends();
    engine.step(Input::Lookup(request(1, 100_000)));
    engine.step(Input::Tick { elapsed_ms: 10 });
    assert_eq!(engine.now(), 10);
    let queued = engine.queued();
    assert!(
        engine
            .step(Input::Tick {
                elapsed_ms: CLOCK_LIMIT - 10
            })
            .is_none()
    );
    assert_eq!(engine.now(), 10);
    assert_eq!(engine.lookups(), 1);
    assert_eq!(engine.queued(), queued);
    engine.step(Input::Tick {
        elapsed_ms: CLOCK_LIMIT - 11,
    });
    assert_eq!(engine.now(), CLOCK_LIMIT - 1);
    assert_eq!(engine.lookups(), 0);
}

#[test]
fn a_size_fallback_applies_only_where_the_spec_allows_it() {
    let mut engine = two_sends();
    engine.step(Input::Lookup(request(1, 100_000)));
    engine.step(Input::Entropy {
        id: 77,
        port: 40000,
        case: [0; 32],
    });
    engine.step(Input::Tick { elapsed_ms: 0 });
    assert_eq!(drain(&mut engine).len(), 1);
    let slot = engine.lookups.slot(0);
    let retained = engine.retained();
    let reduce = |size_bytes| Input::ReduceUdp {
        handle: 1,
        size_bytes,
    };
    // Not due yet, or an unknown handle: nothing changes.
    for input in [
        reduce(512),
        Input::ReduceUdp {
            handle: 2,
            size_bytes: 512,
        },
    ] {
        assert!(engine.step(input).is_none());
        assert_eq!(engine.lookups.rows[slot].udp_size, 1232);
    }
    // Due, but below 512 or not below the offer: nothing changes.
    engine.step(Input::Tick { elapsed_ms: 10_000 });
    for size_bytes in [511, 1232, 1300] {
        engine.step(reduce(size_bytes));
        assert_eq!(engine.lookups.rows[slot].udp_size, 1232);
        assert_eq!(engine.retained(), retained);
    }
    // Due, with a transmission in flight: the offer drops to 512 (this
    // endpoint receives less than 1280) for one unit of work.
    engine.step(reduce(512));
    let row = &engine.lookups.rows[slot];
    assert_eq!(row.udp_size, 512);
    assert_eq!(row.remaining, 0);
    assert_eq!(engine.retained(), retained - 2);
}

/// The octets of a received message, held in a `Vec`.
struct Received(std::vec::Vec<u8>);

impl message::Octets for Received {
    fn octets(&self) -> &[u8] {
        &self.0
    }
}

#[test]
fn a_received_name_matches_through_pointers_and_without_case() {
    // A header, then `WWW.Example.` at 12, then a name at 25 that is the
    // label `www` and a pointer to `Example.` at 16 (RFC 1035 4.1.4).
    let mut octets = std::vec![0u8; 12];
    octets[2] = 0x86;
    octets.extend_from_slice(b"\x03WWW\x07Example\x00");
    octets.extend_from_slice(b"\x03www\xc0\x10");
    let held = message::Message {
        octets: Received(octets),
        question_at: 12,
        question_end: 25,
        records: [message::Record::ZERO; 1],
        answers: 0,
        authorities: 0,
        additionals: 0,
    };
    assert!(held.response() & held.authoritative() & held.truncated());
    let www = name(&[b"www", b"example"]);
    assert!(held.name_is(12, &www));
    assert!(held.name_is(25, &www));
    assert!(held.name_is(16, &name(&[b"example"])));
    assert!(!held.name_is(25, &name(&[b"www", b"example", b"com"])));
    assert!(!held.name_is(25, &name(&[b"web", b"example"])));
    assert!(!held.name_is(12, &name(&[b"www"])));
}

#[test]
fn the_extended_rcode_comes_from_the_opt_row_only() {
    // RFC 6891 6.1.3: the 12-bit RCODE is OPT's TTL high octet above the
    // header's four bits. The scan looks only at the additional rows.
    let low = 4u8;
    let high = 1u32;
    let mut octets = std::vec![0u8; 12];
    octets[3] = low;
    let opt = message::Record {
        kind: 41,
        ttl: high << 24,
        ..message::Record::ZERO
    };
    let plain = message::Record {
        kind: 1,
        ttl: 0x0700_0000,
        ..message::Record::ZERO
    };
    let held = |records: [message::Record; 2], answers: u16, additionals: u16| message::Message {
        octets: Received(octets.clone()),
        question_at: 12,
        question_end: 12,
        records,
        answers,
        authorities: 0,
        additionals,
    };
    let with_opt = held([plain, opt], 1, 1);
    assert!(with_opt.has_opt());
    assert_eq!(with_opt.full_rcode(), (high as u16) * 16 + low as u16);
    // The same OPT row counted as an answer is not OPT.
    let opt_as_answer = held([opt, plain], 1, 1);
    assert!(!opt_as_answer.has_opt());
    assert_eq!(opt_as_answer.full_rcode(), low as u16);
}

#[test]
fn a_referral_is_ns_in_authority_without_soa_or_aa() {
    // RFC 1034 4.3.1, RFC 2308 2.2: NS in the authority section with no
    // SOA and AA clear. Only the authority rows count.
    let row = |kind: u16| message::Record {
        kind,
        ..message::Record::ZERO
    };
    let held = |flags: u8, records: [message::Record; 3], answers: u16, authorities: u16| {
        let mut octets = std::vec![0u8; 12];
        octets[2] = flags;
        message::Message {
            octets: Received(octets),
            question_at: 12,
            question_end: 12,
            records,
            answers,
            authorities,
            additionals: 3 - answers - authorities,
        }
    };
    let aa = 4u8;
    assert!(held(0, [row(1), row(2), row(1)], 1, 1).referral());
    assert!(!held(aa, [row(1), row(2), row(1)], 1, 1).referral());
    assert!(!held(0, [row(2), row(6), row(1)], 0, 2).referral());
    // NS as an answer or an additional row is not a referral.
    assert!(!held(0, [row(2), row(1), row(2)], 1, 1).referral());
    // SOA outside the authority section does not cancel one.
    assert!(held(0, [row(6), row(2), row(6)], 1, 1).referral());
}

/// A reply to the query `two_sends` sends first: ID 77, from the first
/// server to the source on port 40000, asking `www.example.` A IN, the
/// name in the case the query sent it (case bits zero).
fn reply(id: u16, flags: u8, qtype: u8, size: usize) -> message::Message<Received, 1> {
    reply_asking(b"www", id, flags, qtype, size)
}

/// As `reply`, asking `<first>.example.`.
fn reply_asking(
    first: &[u8; 3],
    id: u16,
    flags: u8,
    qtype: u8,
    size: usize,
) -> message::Message<Received, 1> {
    let mut octets = std::vec![0u8; 12];
    octets[0] = (id >> 8) as u8;
    octets[1] = id as u8;
    octets[2] = flags;
    octets[5] = 1;
    octets.push(3);
    octets.extend_from_slice(first);
    octets.extend_from_slice(b"\x07example\x00\x00");
    octets.push(qtype);
    octets.extend_from_slice(&[0, 1]);
    octets.resize(size.max(octets.len()), 0);
    message::Message {
        octets: Received(octets),
        question_at: 12,
        question_end: 29,
        records: [message::Record::ZERO; 1],
        answers: 0,
        authorities: 0,
        additionals: 0,
    }
}

#[test]
fn a_reply_matches_its_route_id_question_and_offered_size() {
    let mut engine = two_sends();
    engine.step(Input::Lookup(request(1, 100_000)));
    engine.step(Input::Entropy {
        id: 77,
        port: 40000,
        case: [0; 32],
    });
    engine.step(Input::Tick { elapsed_ms: 0 });
    assert_eq!(drain(&mut engine).len(), 1);
    let mut local = config().sources[0];
    local.port = 40000;
    let server = request(1, 0).servers[0];
    let route = Route::Udp {
        local,
        remote: server,
    };
    let none = engine.lookups.count;
    // RFC 5452 section 9.1: route, ID and question; QR set, OPCODE 0.
    assert_eq!(engine.reply_lookup(&route, &reply(77, 0x80, 1, 0)), 0);
    assert_eq!(engine.reply_lookup(&route, &reply(78, 0x80, 1, 0)), none);
    assert_eq!(engine.reply_lookup(&route, &reply(77, 0x00, 1, 0)), none);
    assert_eq!(engine.reply_lookup(&route, &reply(77, 0x88, 1, 0)), none);
    assert_eq!(engine.reply_lookup(&route, &reply(77, 0x80, 28, 0)), none);
    let other = Route::Udp {
        local,
        remote: request(1, 0).servers[1],
    };
    assert_eq!(engine.reply_lookup(&other, &reply(77, 0x80, 1, 0)), none);
    // RFC 6891 section 6.2.3: within the 1232 octets the query offered.
    assert_eq!(engine.reply_lookup(&route, &reply(77, 0x80, 1, 1232)), 0);
    assert_eq!(engine.reply_lookup(&route, &reply(77, 0x80, 1, 1233)), none);
    // A TCP reply needs a live connection.
    let tcp = Route::Tcp { key: 9 };
    assert_eq!(engine.reply_lookup(&tcp, &reply(77, 0x80, 1, 0)), none);
    // The question in another case than the query sent it: no match
    // (draft-vixie-dnsext-dns0x20).
    let upper = reply_asking(b"WWW", 77, 0x80, 1, 0);
    assert_eq!(engine.reply_lookup(&route, &upper), none);
}

/// The query's name goes out with the letters the draw's case bits pick
/// flipped, and only a reply echoing that case matches it
/// (draft-vixie-dnsext-dns0x20).
#[test]
fn a_query_name_goes_out_in_the_draws_case_and_its_reply_must_echo_it() {
    let mut engine = two_sends();
    engine.step(Input::Lookup(request(1, 100_000)));
    // Bits 1 and 3 of the first octet: the first and third letters of
    // `www` (octets 1 and 3 of the wire form; octet 0 is its length).
    let mut case = [0; 32];
    case[0] = 0b1010;
    engine.step(Input::Entropy {
        id: 77,
        port: 40000,
        case,
    });
    engine.step(Input::Tick { elapsed_ms: 0 });
    let out = drain(&mut engine);
    assert_eq!(out.len(), 1);
    match &out[0] {
        Output::Query { question, .. } => {
            assert_eq!(&question.name.bytes()[..4], b"\x03WwW");
        }
        _ => panic!("a query"),
    }
    let mut local = config().sources[0];
    local.port = 40000;
    let route = Route::Udp {
        local,
        remote: request(1, 0).servers[0],
    };
    let none = engine.lookups.count;
    assert_eq!(engine.reply_lookup(&route, &reply(77, 0x80, 1, 0)), none);
    assert_eq!(
        engine.reply_lookup(&route, &reply_asking(b"WWW", 77, 0x80, 1, 0)),
        none
    );
    assert_eq!(
        engine.reply_lookup(&route, &reply_asking(b"WwW", 77, 0x80, 1, 0)),
        0
    );
}

/// The RTT cache row for `local`'s address and `remote`, if any.
fn rtt_rows(engine: &Engine, local: &Endpoint, remote: &Endpoint) -> std::vec::Vec<(usize, u64)> {
    let mut rows = std::vec::Vec::new();
    for at in 0..engine.rtts.count {
        let row = &engine.rtts.rows[engine.rtts.slot(at)];
        if row.is_for(local, remote) {
            rows.push((at, row.value));
        }
    }
    rows
}

#[test]
fn a_reply_to_the_one_transmission_on_its_route_updates_the_rtt_cache() {
    let mut engine = two_sends();
    engine.step(Input::Lookup(request(1, 100_000)));
    engine.step(Input::Entropy {
        id: 77,
        port: 40000,
        case: [0; 32],
    });
    engine.step(Input::Tick { elapsed_ms: 0 });
    assert_eq!(drain(&mut engine).len(), 1);
    let mut local = config().sources[0];
    local.port = 40000;
    let server = request(1, 0).servers[0];
    let route = Route::Udp {
        local,
        remote: server,
    };
    let slot = engine.lookups.slot(0);
    engine.step(Input::Tick { elapsed_ms: 3000 });
    // RFC 1035 section 7.2: TCP and a route with no transmission give no
    // sample.
    engine.record_rtt(slot, &Route::Tcp { key: 1 });
    let other = Route::Udp {
        local,
        remote: request(1, 0).servers[1],
    };
    engine.record_rtt(slot, &other);
    assert_eq!(engine.rtts.count, 0);
    // The sample is the time since the send.
    engine.record_rtt(slot, &route);
    assert_eq!(rtt_rows(&engine, &local, &server), [(0, 3000)]);
    assert_eq!(engine.predicted(&local, &server), 3000);
    // A second sample is averaged with the remembered value, and the row
    // for the pair is replaced, not added.
    engine.step(Input::Tick { elapsed_ms: 1000 });
    engine.record_rtt(slot, &route);
    assert_eq!(rtt_rows(&engine, &local, &server), [(0, (3000 + 4000) / 2)]);
    assert_eq!(engine.rtts.count, 1);
}

/// A lookup of `request(handle, ..)` with only its first server.
fn one_server(handle: u64) -> Lookup<2> {
    Lookup {
        server_count: 1,
        sources: [crate::Address::ZERO; 2],
        ..request(handle, 100_000)
    }
}

#[test]
fn a_retry_takes_another_source_port() {
    let mut engine = two_sends();
    engine.step(Input::Lookup(one_server(1)));
    engine.step(Input::Entropy {
        id: 77,
        port: 40000,
        case: [0; 32],
    });
    engine.step(Input::Tick { elapsed_ms: 0 });
    assert_eq!(drain(&mut engine).len(), 1);
    // RFC 5452 section 9.2: two outstanding queries, even of one lookup,
    // use different source ports. A draw of the port in use sends nothing.
    engine.step(Input::Tick { elapsed_ms: 7500 });
    engine.step(Input::Entropy {
        id: 78,
        port: 40000,
        case: [0; 32],
    });
    engine.step(Input::Tick { elapsed_ms: 0 });
    assert_eq!(drain(&mut engine).len(), 0);
    let slot = engine.lookups.slot(0);
    assert_eq!(engine.lookups.rows[slot].attempt_count, 1);
}

#[test]
fn the_rtt_key_is_the_local_address_without_its_port() {
    let mut engine = two_sends();
    let server = request(1, 0).servers[0];
    let mut first = config().sources[0];
    first.port = 40000;
    let mut second = first;
    second.port = 40001;
    engine.step(Input::Lookup(one_server(1)));
    engine.step(Input::Entropy {
        id: 77,
        port: 40000,
        case: [0; 32],
    });
    engine.step(Input::Tick { elapsed_ms: 0 });
    assert_eq!(drain(&mut engine).len(), 1);
    let slot = engine.lookups.slot(0);
    engine.step(Input::Tick { elapsed_ms: 2000 });
    engine.record_rtt(
        slot,
        &Route::Udp {
            local: first,
            remote: server,
        },
    );
    // The retry at 7500 ms goes from another port: each route has one
    // transmission, so each gives a sample.
    engine.step(Input::Tick { elapsed_ms: 5500 });
    engine.step(Input::Entropy {
        id: 78,
        port: 40001,
        case: [0; 32],
    });
    engine.step(Input::Tick { elapsed_ms: 0 });
    assert_eq!(drain(&mut engine).len(), 1);
    assert_eq!(engine.lookups.rows[slot].attempt_count, 2);
    engine.step(Input::Tick { elapsed_ms: 1000 });
    engine.record_rtt(
        slot,
        &Route::Udp {
            local: second,
            remote: server,
        },
    );
    // One row for the address and server: the mean of 2000 and 1000,
    // remembered with the second port.
    assert_eq!(rtt_rows(&engine, &first, &server), [(0, 1500)]);
    assert_eq!(engine.rtts.rows[engine.rtts.slot(0)].local.port, 40001);
    assert_eq!(engine.rtts.count, 1);
}

#[test]
fn a_full_rtt_cache_drops_its_oldest_row_for_a_new_pair() {
    let mut engine = two_sends();
    engine.step(Input::Lookup(request(1, 100_000)));
    engine.step(Input::Entropy {
        id: 77,
        port: 40000,
        case: [0; 32],
    });
    engine.step(Input::Tick { elapsed_ms: 0 });
    assert_eq!(drain(&mut engine).len(), 1);
    let mut local = config().sources[0];
    local.port = 40000;
    let server = request(1, 0).servers[0];
    // Fill the cache with other pairs; the first one pushed is the oldest.
    for at in 0..RTT_ROWS {
        let remote = Endpoint {
            port: 1000 + at as u16,
            ..endpoint(99, 0)
        };
        engine.rtts.push_front(Rtt {
            local,
            remote,
            value: at as u64,
        });
    }
    assert_eq!(engine.rtts.count, RTT_ROWS);
    let oldest = Endpoint {
        port: 1000,
        ..endpoint(99, 0)
    };
    assert_eq!(rtt_rows(&engine, &local, &oldest).len(), 1);
    let slot = engine.lookups.slot(0);
    engine.step(Input::Tick { elapsed_ms: 2500 });
    engine.record_rtt(
        slot,
        &Route::Udp {
            local,
            remote: server,
        },
    );
    assert_eq!(engine.rtts.count, RTT_ROWS);
    assert_eq!(rtt_rows(&engine, &local, &server), [(0, 2500)]);
    assert!(rtt_rows(&engine, &local, &oldest).is_empty());
}

/// A reply header with flags `flags` (octet 2) and RCODE `low`, with an OPT
/// row whose TTL carries the extended RCODE `high` when there is one.
fn header_reply(flags: u8, low: u8, high: Option<u8>) -> message::Message<Received, 1> {
    let mut octets = std::vec![0u8; 12];
    octets[2] = flags;
    octets[3] = low;
    let (records, additionals) = match high {
        Some(high) => (
            [message::Record {
                kind: 41,
                ttl: u32::from(high) << 24,
                ..message::Record::ZERO
            }],
            1,
        ),
        None => ([message::Record::ZERO], 0),
    };
    message::Message {
        octets: Received(octets),
        question_at: 12,
        question_end: 12,
        records,
        answers: 0,
        authorities: 0,
        additionals,
    }
}

#[test]
fn the_reply_header_decides_truncation_extension_failures_and_server_faults() {
    use reply::{HeaderAction, classify_header};
    let mut engine = two_sends();
    engine.step(Input::Lookup(request(1, 100_000)));
    let udp = engine.lookups.rows[engine.lookups.slot(0)];
    assert!(udp.edns & !udp.tcp);
    let on_udp = Route::Udp {
        local: config().sources[0],
        remote: request(1, 0).servers[0],
    };
    let on_tcp = Route::Tcp { key: 1 };
    let decide = |row: &Pending<2, 4>, flags: u8, low: u8, high: Option<u8>| {
        classify_header(row, &on_udp, &header_reply(flags, low, high))
    };
    // RFC 2181 section 9: TC over UDP moves to TCP, even at the largest
    // EDNS size (the responder may have a smaller UDP limit, RFC 6891
    // sections 6.2.3 to 6.2.5); over TCP nothing larger is left. The
    // channel the reply came on decides, not the lookup's mode.
    assert!(matches!(decide(&udp, 0x82, 0, Some(0)), HeaderAction::Tcp));
    let tcp = Pending { tcp: true, ..udp };
    assert!(matches!(decide(&tcp, 0x82, 0, Some(0)), HeaderAction::Tcp));
    assert!(matches!(
        classify_header(&tcp, &on_tcp, &header_reply(0x82, 0, Some(0))),
        HeaderAction::Truncated
    ));
    assert!(matches!(
        classify_header(&udp, &on_tcp, &header_reply(0x82, 0, Some(0))),
        HeaderAction::Truncated
    ));
    let largest = Pending {
        udp_size: 65535,
        ..udp
    };
    assert!(matches!(
        decide(&largest, 0x82, 0, Some(0)),
        HeaderAction::Tcp
    ));
    // RFC 6891 sections 6.1.3 and 6.2.2: BADVERS, and FORMERR or NOTIMP
    // without OPT to an EDNS query.
    assert!(matches!(
        decide(&udp, 0x80, 0, Some(1)),
        HeaderAction::EdnsFailure
    ));
    assert!(matches!(
        decide(&udp, 0x80, 1, None),
        HeaderAction::EdnsFailure
    ));
    assert!(matches!(
        decide(&udp, 0x80, 4, None),
        HeaderAction::EdnsFailure
    ));
    let classic = Pending { edns: false, ..udp };
    assert!(matches!(
        decide(&classic, 0x80, 1, None),
        HeaderAction::ServerFault
    ));
    // A lookup that requires EDNS fails on any reply without OPT.
    let required = Pending {
        request: Lookup {
            edns: EdnsMode::Required,
            ..udp.request
        },
        ..udp
    };
    assert!(matches!(
        decide(&required, 0x80, 0, None),
        HeaderAction::EdnsFailure
    ));
    // Other error RCODEs are server faults; NOERROR and NXDOMAIN go on to
    // the answer section.
    assert!(matches!(
        decide(&udp, 0x80, 2, Some(0)),
        HeaderAction::ServerFault
    ));
    assert!(matches!(
        decide(&udp, 0x80, 0, Some(0)),
        HeaderAction::Answer
    ));
    assert!(matches!(decide(&udp, 0x80, 3, None), HeaderAction::Answer));
}

/// `two_sends` with lookup 1 sent once to its first server, at 1000 ms,
/// its query still queued. Returns the lookup's slot.
fn sent_once(engine: &mut Engine) -> usize {
    engine.step(Input::Lookup(request(1, 100_000)));
    engine.step(Input::Entropy {
        id: 77,
        port: 40000,
        case: [0; 32],
    });
    engine.step(Input::Tick { elapsed_ms: 0 });
    engine.step(Input::Tick { elapsed_ms: 1000 });
    assert_eq!(engine.queued(), 1);
    engine.lookups.slot(0)
}

#[test]
fn a_classic_retry_drops_the_queued_query_and_starts_a_round_without_opt() {
    let mut engine = two_sends();
    let slot = sent_once(&mut engine);
    let before = engine.retained();
    engine.retry_classic(slot);
    let row = &engine.lookups.rows[slot];
    assert_eq!(engine.queued(), 0);
    assert_eq!(row.attempt_count, 0);
    assert!(!row.edns);
    assert_eq!(row.round_count, 0);
    assert!(row.preferred.is_none());
    assert_eq!(row.next, 1000);
    // The query and one unit of work (two credits) are released.
    assert_eq!(row.remaining, 0);
    assert_eq!(engine.retained(), before - 3);
    // With no work left the next retry spends nothing.
    engine.retry_classic(slot);
    assert_eq!(engine.retained(), before - 3);
}

#[test]
fn a_tcp_retry_goes_to_the_server_that_truncated() {
    let mut engine = two_sends();
    let slot = sent_once(&mut engine);
    let round = engine.lookups.rows[slot].round_count;
    engine.retry_tcp(slot, 0);
    let row = &engine.lookups.rows[slot];
    assert_eq!(engine.queued(), 0);
    assert!(row.tcp);
    assert_eq!(row.preferred, Some(0));
    assert_eq!(row.attempt_count, 0);
    assert_eq!(row.round_count, round);
    assert!(row.edns);
    assert_eq!(row.next, 1000);
    assert_eq!(row.remaining, 0);
}

#[test]
fn a_failed_server_leaves_the_lookup_until_none_is_left() {
    let mut engine = two_sends();
    let slot = sent_once(&mut engine);
    assert_eq!(engine.lookups.rows[slot].round_count, 1);
    // Server 1 is still live: server 0 is removed and leaves the round,
    // the queued query stays, and the lookup is due now.
    engine.remove_server(0, slot, 0);
    let row = &engine.lookups.rows[slot];
    assert_eq!(row.removed, 1);
    assert_eq!(row.round_count, 0);
    assert_eq!(row.attempt_count, 1);
    assert_eq!(row.next, 1000);
    assert_eq!(row.remaining, 0);
    assert_eq!(engine.queued(), 1);
    // Removing the last live server fails the lookup.
    engine.remove_server(0, slot, 1);
    assert_eq!(engine.lookups(), 0);
    match drain(&mut engine).as_slice() {
        [
            Output::Failed {
                handle: 1,
                why: Failure::NoServers,
            },
        ] => {}
        _ => panic!("expected noServers alone"),
    }
}

#[test]
fn an_answered_transmission_leaves_the_lookup_and_its_query_stays_while_it_lives() {
    let mut engine = two_sends();
    let slot = sent_once(&mut engine);
    let sent = engine.lookups.rows[slot].attempts[0];
    // Another ID on the same route answers nothing.
    engine.consume_attempt(slot, sent.route, sent.id ^ 1);
    assert_eq!(engine.lookups.rows[slot].attempt_count, 1);
    engine.consume_attempt(slot, sent.route, sent.id);
    assert_eq!(engine.lookups.rows[slot].attempt_count, 0);
    assert_eq!(engine.queued(), 1);
    // The lookup fails; its query leaves the queue with it, although it no
    // longer names a transmission of it.
    engine.remove_server(0, slot, 0);
    engine.remove_server(0, slot, 1);
    assert_eq!(engine.lookups(), 0);
    match drain(&mut engine).as_slice() {
        [
            Output::Failed {
                handle: 1,
                why: Failure::NoServers,
            },
        ] => {}
        _ => panic!("expected noServers alone"),
    }
}

#[test]
fn leaving_the_round_keeps_the_other_entries_in_order() {
    let mut row = lookup::empty::<4, 4>();
    row.request.server_count = 4;
    row.round = [3, 1, 2, 0];
    row.round_count = 3;
    lookup::leave_round(&mut row, 1);
    assert_eq!(row.round_count, 2);
    assert_eq!(&row.round[..2], &[3, 2]);
    // A server not in the round leaves it as it was.
    lookup::leave_round(&mut row, 0);
    assert_eq!(row.round_count, 2);
    assert_eq!(&row.round[..2], &[3, 2]);
    // Every other live server was tried: 2 and 3 are in the round, 0 is
    // removed.
    row.removed = 1;
    assert!(lookup::others_tried(&row, 1));
    assert!(!lookup::others_tried(&row, 3));
    assert!(lookup::others_live(&row, 1));
    row.removed = 0b1101;
    assert!(!lookup::others_live(&row, 1));
    assert!(lookup::others_live(&row, 0));
}

/// `wake`: nothing to do is no wake; a queued output is now; a lookup
/// wakes at its due time or deadline, a TCP lookup waiting for its open at
/// the open's timeout; an idle server connection at its close time,
/// saturating at `u64::MAX`.
#[test]
fn the_wake_is_the_earliest_time_work_is_due() {
    let mut engine = two_sends();
    assert_eq!(engine.wake(), None);
    // A UDP lookup is due at once.
    engine.step(Input::Lookup(request(1, 900)));
    assert_eq!(engine.wake(), Some(0));
    engine.step(Input::Entropy {
        id: 7,
        port: 40000,
        case: [0; 32],
    });
    engine.step(Input::Tick { elapsed_ms: 0 });
    // The query is queued: now.
    assert_eq!(engine.wake(), Some(0));
    drain(&mut engine);
    // Sent: due again at the retry time, which is before the deadline.
    let after_send = engine.wake().expect("a lookup is live");
    assert!((after_send > 0) & (after_send <= 900));
    let mut late = request(2, 50);
    late.question.qtype = 28;
    engine.step(Input::Lookup(late));
    engine.step(Input::Tick { elapsed_ms: 1 });
    drain(&mut engine);
    // Lookup 2 had no draw at tick 1, so it is still due from its
    // admission at time 0.
    assert_eq!(engine.wake(), Some(0));

    // A TCP lookup with its open pending wakes at the open's timeout.
    let mut engine = two_sends();
    let mut tcp = request(3, 100_000);
    tcp.tcp_first = true;
    engine.step(Input::Lookup(tcp));
    engine.step(Input::Tick { elapsed_ms: 0 });
    drain(&mut engine);
    assert_eq!(engine.opening(), 1);
    assert_eq!(engine.wake(), Some(10000));

    // With a connection to its other server it can send now.
    engine.step(Input::Established(Connection {
        key: 8,
        local: endpoint(1, 40001),
        remote: endpoint(54, 53),
        client: true,
        activity: 5000,
    }));
    assert_eq!(engine.wake(), Some(0));

    // Sent on one of two connections, it wakes at the retry time: the other
    // is the one to retry on, and does not close before.
    engine.step(Input::Established(Connection {
        key: 9,
        local: endpoint(1, 40002),
        remote: endpoint(53, 53),
        client: true,
        activity: 0,
    }));
    engine.step(Input::Entropy {
        id: 7,
        port: 40000,
        case: [0; 32],
    });
    engine.step(Input::Tick { elapsed_ms: 1 });
    drain(&mut engine);
    assert_eq!(engine.connections(), 2);
    assert_eq!(engine.wake(), Some(10001));

    // An idle server connection wakes at activity plus its idle time.
    let mut engine = Engine::new(config()).expect("valid config");
    let served = Connection {
        key: 4,
        local: endpoint(1, 53),
        remote: endpoint(9, 40000),
        client: false,
        activity: 7,
    };
    engine.step(Input::Established(served));
    assert_eq!(engine.wake(), Some(5007));
    engine.step(Input::ServerIdlePolicy {
        milliseconds: u64::MAX,
    });
    assert_eq!(engine.wake(), Some(u64::MAX));
}

/// Two names placed at the given offsets of one buffer, with filler
/// octets around them, so the reads start away from 0.
fn placed(first: &Name, second: &Name) -> (std::vec::Vec<u8>, usize, usize) {
    let mut octets = std::vec![0xee, 0x41];
    let a = octets.len();
    octets.extend_from_slice(first.bytes());
    octets.push(0x5a);
    let b = octets.len();
    octets.extend_from_slice(second.bytes());
    octets.push(0x07);
    (octets, a, b)
}

#[test]
fn flat_names_compare_without_case_label_by_label() {
    let www = name(&[b"www", b"Example", b"COM"]);
    let cases = [
        (name(&[b"WWW", b"example", b"com"]), true),
        (name(&[b"www", b"example", b"con"]), false),
        (name(&[b"www", b"example"]), false),
        (name(&[b"www", b"example", b"com", b"x"]), false),
        (name(&[b"wwwexample", b"com"]), false),
        (name(&[b"www@", b"example", b"com"]), false),
        (Name::ROOT, false),
    ];
    for (other, same) in cases {
        let (octets, a, b) = placed(&www, &other);
        assert_eq!(zones::same_name(&octets, a, &octets, b), same);
        assert_eq!(zones::same_name(&octets, b, &octets, a), same);
        assert_eq!(zones::same_name(www.bytes(), 0, other.bytes(), 0), same);
    }
    // '@' (0x40) and '`' (0x60) are not letters: they fold to themselves.
    let at = name(&[b"a@"]);
    let tick = name(&[b"a`"]);
    assert!(!zones::same_name(at.bytes(), 0, tick.bytes(), 0));
    assert!(zones::same_name(
        Name::ROOT.bytes(),
        0,
        Name::ROOT.bytes(),
        0
    ));
}

#[test]
fn a_flat_name_cut_short_matches_nothing() {
    // The right side ends where its root would be.
    assert!(!zones::same_name(&[0], 0, &[], 0));
    assert!(!zones::same_name(&[1, b'a', 0], 0, &[1, b'A'], 0));
    // The right side's label body is cut short; past the end is not 0.
    assert!(!zones::same_name(&[1, 0, 0], 0, &[1], 0));
    assert!(!zones::same_name(&[2, b'a', 0, 0], 0, &[2, b'a'], 0));
    // The left side's label body is cut short.
    assert!(!zones::same_name(&[2, b'a'], 0, &[2, b'a', 0, 0], 0));
    // Mixed case on whole names still matches.
    assert!(zones::same_name(&[1, b'a', 0], 0, &[1, b'A', 0], 0));
}

#[test]
fn a_server_fault_consumes_the_reply_only_while_the_lookup_lives() {
    // Another server is live: server 0 leaves, the answered transmission
    // leaves the lookup, and its query stays queued.
    let mut engine = two_sends();
    let slot = sent_once(&mut engine);
    let sent = engine.lookups.rows[slot].attempts[0];
    engine.server_fault(0, slot, 0, sent.route, sent.id);
    let row = &engine.lookups.rows[slot];
    assert_eq!(engine.lookups(), 1);
    assert_eq!(row.removed, 1);
    assert_eq!(row.attempt_count, 0);
    assert_eq!(engine.queued(), 1);
    // The last live server faults: the lookup fails, and its query leaves
    // the queue with it.
    engine.server_fault(0, slot, 1, sent.route, sent.id);
    assert_eq!(engine.lookups(), 0);
    match drain(&mut engine).as_slice() {
        [
            Output::Failed {
                handle: 1,
                why: Failure::NoServers,
            },
        ] => {}
        _ => panic!("expected noServers alone"),
    }
    // A fault from the only live server while the query is still queued:
    // the lookup fails and its queued query leaves with it.
    let mut engine = two_sends();
    let slot = sent_once(&mut engine);
    let sent = engine.lookups.rows[slot].attempts[0];
    engine.remove_server(0, slot, 1);
    assert_eq!(engine.queued(), 1);
    engine.server_fault(0, slot, 0, sent.route, sent.id);
    assert_eq!(engine.lookups(), 0);
    match drain(&mut engine).as_slice() {
        [
            Output::Failed {
                handle: 1,
                why: Failure::NoServers,
            },
        ] => {}
        _ => panic!("expected noServers alone"),
    }
}

#[test]
fn a_flat_name_is_valid_with_short_labels_and_255_octets_at_most() {
    let mut long = std::vec![0xee];
    long.push(64);
    long.extend_from_slice(&[b'a'; 64]);
    long.push(0);
    assert!(!zones::valid_name(&long, 1));
    assert_eq!(zones::name_end(&long, 1), long.len());
    let mut edge = std::vec![0xee];
    edge.push(63);
    edge.extend_from_slice(&[b'a'; 63]);
    edge.push(0);
    assert!(zones::valid_name(&edge, 1));
    assert_eq!(zones::name_end(&edge, 1), edge.len());
    // Four labels of 63 octets and one of 1: 4 * 64 + 2 + 1 = 259 octets.
    // Three of 63 and one of 61: 3 * 64 + 62 + 1 = 255, the most allowed.
    for (last, valid) in [(61usize, true), (62, false)] {
        let mut name = std::vec![];
        for _ in 0..3 {
            name.push(63);
            name.extend_from_slice(&[b'b'; 63]);
        }
        name.push(last as u8);
        name.extend(core::iter::repeat_n(b'c', last));
        name.push(0);
        assert_eq!(zones::valid_name(&name, 0), valid);
        assert_eq!(zones::name_end(&name, 0), name.len());
    }
    assert!(zones::valid_name(Name::ROOT.bytes(), 0));
    // A name the octets cut off before its root is not valid.
    assert!(!zones::valid_name(&[3, b'w', b'w', b'w'], 0));
}

/// One record in the zone set's layout: owner, TYPE, CLASS, TTL, a
/// 4-octet RDATA length, RDATA.
fn zone_record(owner: &Name, kind: u16, class: u16, ttl: u32, rdata: &[u8]) -> std::vec::Vec<u8> {
    let mut out = owner.bytes().to_vec();
    out.extend_from_slice(&kind.to_be_bytes());
    out.extend_from_slice(&class.to_be_bytes());
    out.extend_from_slice(&ttl.to_be_bytes());
    out.extend_from_slice(&(rdata.len() as u32).to_be_bytes());
    out.extend_from_slice(rdata);
    out
}

#[test]
fn a_zone_record_has_a_valid_owner_the_zone_class_a_ttl_and_a_data_type() {
    let origin = name(&[b"example", b"com"]);
    let www = name(&[b"WWW", b"example", b"com"]);
    let check = |owner: &Name, kind: u16, class: u16, ttl: u32| {
        let mut octets = origin.bytes().to_vec();
        let at = octets.len();
        octets.extend(zone_record(owner, kind, class, ttl, &[192, 0, 2, 1]));
        zones::record_fields_ok(&octets, at, 0, 1)
    };
    assert!(check(&www, 1, 1, 3600));
    assert!(check(&origin, 2, 1, 0x7fff_ffff));
    assert!(!check(&name(&[b"www", b"example", b"org"]), 1, 1, 3600));
    assert!(!check(&www, 1, 3, 3600));
    assert!(!check(&www, 1, 1, 0x8000_0000));
    assert!(!check(&www, 41, 1, 3600));
    for meta in 251..=255 {
        assert!(!check(&www, meta, 1, 3600));
    }
    assert!(check(&www, 250, 1, 3600));
    assert!(check(&www, 256, 1, 3600));
    // An owner with a 64-octet label is not valid.
    let mut octets = origin.bytes().to_vec();
    let at = octets.len();
    octets.push(64);
    octets.extend_from_slice(&[b'a'; 64]);
    octets.extend_from_slice(origin.bytes());
    octets.extend_from_slice(&[0, 1, 0, 1, 0, 0, 0, 60, 0, 0, 0, 0]);
    assert!(!zones::record_fields_ok(&octets, at, 0, 1));
}

/// One zone in the zone set's layout: origin, CLASS, primary, record
/// count, records.
fn zone_octets(
    origin: &Name,
    class: u16,
    primary: &Name,
    records: &[std::vec::Vec<u8>],
) -> std::vec::Vec<u8> {
    let mut out = origin.bytes().to_vec();
    out.extend_from_slice(&class.to_be_bytes());
    out.extend_from_slice(primary.bytes());
    out.extend_from_slice(&(records.len() as u32).to_be_bytes());
    for record in records {
        out.extend_from_slice(record);
    }
    out
}

#[test]
fn a_zone_header_and_every_record_pass_the_field_checks() {
    let origin = name(&[b"example", b"com"]);
    let primary = name(&[b"ns1", b"example", b"com"]);
    let ns = zone_record(&origin, 2, 1, 3600, primary.bytes());
    let www = zone_record(
        &name(&[b"www", b"example", b"com"]),
        1,
        1,
        60,
        &[192, 0, 2, 1],
    );
    let wrong = zone_record(
        &name(&[b"www", b"example", b"org"]),
        1,
        1,
        60,
        &[192, 0, 2, 1],
    );
    let zone = zone_octets(&origin, 1, &primary, &[ns.clone(), www.clone()]);
    assert!(zones::zone_fields_ok(&zone, 0));
    let mut placed = std::vec![0x11, 0x22, 0x33];
    placed.extend_from_slice(&zone);
    assert!(zones::zone_fields_ok(&placed, 3));
    let first = origin.bytes().len() + 2 + primary.bytes().len() + 4;
    assert_eq!(zones::record_end(&zone, first), first + ns.len());
    assert_eq!(zones::record_end(&zone, first + ns.len()), zone.len());
    // The last record is the one that fails.
    let bad = zone_octets(&origin, 1, &primary, &[ns.clone(), www.clone(), wrong]);
    assert!(!zones::zone_fields_ok(&bad, 0));
    // The count says how many records are read: one fewer skips it.
    let mut short = bad.clone();
    let count_at = first - 4;
    short[count_at + 3] = 2;
    assert!(zones::zone_fields_ok(&short, 0));
    assert!(!zones::zone_fields_ok(
        &zone_octets(&origin, 255, &primary, &[]),
        0
    ));
    assert!(!zones::zone_fields_ok(
        &zone_octets(&origin, 1, &name(&[b"EXAMPLE", b"com"]), &[]),
        0
    ));
    assert!(zones::zone_fields_ok(
        &zone_octets(&origin, 1, &primary, &[]),
        0
    ));
    let mut long_primary = origin.bytes().to_vec();
    long_primary.extend_from_slice(&[0, 1]);
    long_primary.push(64);
    long_primary.extend_from_slice(&[b'n'; 64]);
    long_primary.push(0);
    long_primary.extend_from_slice(&[0, 0, 0, 0]);
    assert!(!zones::zone_fields_ok(&long_primary, 0));
}

#[test]
fn a_zone_has_an_apex_ns_only_if_a_record_of_type_ns_is_owned_by_the_origin() {
    let origin = name(&[b"Example", b"com"]);
    let primary = name(&[b"ns1", b"example", b"com"]);
    let first = origin.bytes().len() + 2 + primary.bytes().len() + 4;
    let apex_ns = zone_record(&name(&[b"example", b"COM"]), 2, 1, 3600, primary.bytes());
    let below_ns = zone_record(
        &name(&[b"sub", b"example", b"com"]),
        2,
        1,
        3600,
        primary.bytes(),
    );
    let apex_a = zone_record(&origin, 1, 1, 3600, &[192, 0, 2, 1]);
    let check = |records: &[std::vec::Vec<u8>]| {
        let zone = zone_octets(&origin, 1, &primary, records);
        zones::has_apex_ns(&zone, first, records.len() as u32, 0)
    };
    assert!(check(core::slice::from_ref(&apex_ns)));
    assert!(check(&[apex_a.clone(), below_ns.clone(), apex_ns.clone()]));
    assert!(!check(&[apex_a.clone(), below_ns.clone()]));
    assert!(!check(&[]));
    // A count that stops before the apex NS does not see it.
    let zone = zone_octets(&origin, 1, &primary, &[apex_a, apex_ns]);
    assert!(!zones::has_apex_ns(&zone, first, 1, 0));
}

#[test]
fn a_flat_name_is_below_its_ancestors_only() {
    let www = name(&[b"www", b"Example", b"com"]);
    let cases = [
        (Name::ROOT, true),
        (name(&[b"COM"]), true),
        (name(&[b"example", b"com"]), true),
        (name(&[b"WWW", b"example", b"com"]), true),
        (name(&[b"xample", b"com"]), false),
        (name(&[b"ample", b"com"]), false),
        (name(&[b"example", b"org"]), false),
        (name(&[b"a", b"www", b"example", b"com"]), false),
    ];
    for (parent, is_below) in cases {
        let (octets, a, b) = placed(&www, &parent);
        assert_eq!(zones::below(&octets, a, &octets, b), is_below);
        assert_eq!(zones::below(www.bytes(), 0, parent.bytes(), 0), is_below);
    }
    assert!(zones::below(Name::ROOT.bytes(), 0, Name::ROOT.bytes(), 0));
    assert!(!zones::below(
        Name::ROOT.bytes(),
        0,
        name(&[b"com"]).bytes(),
        0
    ));
}

/// An engine with room for a lookup of five units of work.
type Roomy = Dns<8, 2, 8, 16, 16, 2, 2>;

fn roomy() -> Roomy {
    Roomy::new(Config {
        work_limit: 5,
        max_retained: 16,
        ..config()
    })
    .expect("valid config")
}

/// Drains `engine` and returns the server index of the one query queued,
/// with the size its OPT offered.
fn one_query_to(engine: &mut Roomy) -> (usize, Option<u16>) {
    let mut out = std::vec::Vec::new();
    while let Some(o) = engine.step(Input::Drain) {
        out.push(o);
    }
    match out.as_slice() {
        [Output::Query { route, opt, .. }] => match route {
            Route::Udp { remote, .. } => {
                let request = request(1, 0);
                let server = (0..2)
                    .find(|&s| remote.same(&request.servers[s]))
                    .expect("one of the servers");
                (server, *opt)
            }
            Route::Tcp { .. } => panic!("UDP"),
        },
        _ => panic!("one query"),
    }
}

/// RFC 1035 section 7.2: each server keeps its own retransmission
/// interval. Server 0 fails 10 ms after server 1 was queried; the lookup
/// moves on to server 1 only when server 1's own wait has passed.
#[test]
fn a_failed_server_does_not_hurry_the_next_servers_retransmission() {
    let mut engine = roomy();
    engine.step(Input::Lookup(request(1, 100_000)));
    engine.step(Input::Entropy {
        id: 70,
        port: 40000,
        case: [0; 32],
    });
    engine.step(Input::Tick { elapsed_ms: 0 });
    assert_eq!(one_query_to(&mut engine).0, 0);
    engine.step(Input::Entropy {
        id: 71,
        port: 40001,
        case: [0; 32],
    });
    engine.step(Input::Tick { elapsed_ms: 7500 });
    assert_eq!(one_query_to(&mut engine).0, 1);
    engine.step(Input::Tick { elapsed_ms: 10 });
    let slot = engine.lookups.slot(0);
    engine.remove_server(0, slot, 0);
    engine.step(Input::Entropy {
        id: 72,
        port: 40002,
        case: [0; 32],
    });
    engine.step(Input::Tick { elapsed_ms: 0 });
    // Server 1 was queried 10 ms ago and has not answered: nothing goes.
    assert_eq!(engine.queued(), 0);
    assert_eq!(engine.wake(), Some(15000));
    engine.step(Input::Tick {
        elapsed_ms: 15000 - 7510,
    });
    assert_eq!(one_query_to(&mut engine).0, 1);
}

/// RFC 6891 section 6.2.2 with RFC 1035 section 7.2: after server 1
/// answers FORMERR, the lookup asks again without OPT at once, but only
/// the server that answered: server 0 was queried 10 ms earlier and keeps
/// its own wait.
#[test]
fn a_classic_retry_goes_at_once_only_to_the_server_that_answered() {
    let mut engine = roomy();
    engine.step(Input::Lookup(request(1, 100_000)));
    let mut local = config().sources[0];
    for (id, port, elapsed, server) in [
        (70, 40000, 0, 0),
        (71, 40001, 7500, 1),
        (72, 40002, 7500, 0),
    ] {
        engine.step(Input::Entropy {
            id,
            port,
            case: [0; 32],
        });
        engine.step(Input::Tick {
            elapsed_ms: elapsed,
        });
        let (to, opt) = one_query_to(&mut engine);
        assert_eq!(to, server);
        assert_eq!(opt, Some(1232));
    }
    engine.step(Input::Tick { elapsed_ms: 10 });
    // Server 1's FORMERR, without OPT, to its query with ID 71.
    local.port = 40001;
    let route = Route::Udp {
        local,
        remote: request(1, 0).servers[1],
    };
    let mut formerr = reply(71, 0x80, 1, 0);
    formerr.octets.0[3] = 1;
    let at = engine.reply_lookup(&route, &formerr);
    assert_eq!(at, 0);
    assert_eq!(engine.take_reply(at, &route, &formerr), Taken::Again);
    engine.step(Input::Entropy {
        id: 73,
        port: 40003,
        case: [0; 32],
    });
    engine.step(Input::Tick { elapsed_ms: 0 });
    assert_eq!(one_query_to(&mut engine), (1, None));
}

/// A lookup's result is never dropped: closes that would fill the queue
/// wait (an abort is refused), so the lookup's failure still fits, and
/// no new lookup is taken while its result would not fit.
#[test]
fn a_lookups_result_always_fits_the_queue() {
    let mut engine = Engine::new(config()).expect("valid config");
    engine.step(Input::Lookup(request(1, 1000)));
    for key in 0..8u64 {
        let connection = Connection {
            key,
            local: endpoint(1, 40000),
            remote: endpoint(60 + key as u8, 53),
            client: true,
            activity: 0,
        };
        engine.step(Input::Established(connection));
        engine.step(Input::AbortConnection { key });
    }
    // Seven closes fill the queue beside the lookup's reserved result.
    assert_eq!(engine.queued(), 7);
    assert!(engine.has_connection(7));
    assert!(matches!(
        engine.step(Input::Lookup(request(2, 1000))),
        Some(Output::Failed {
            handle: 2,
            why: Failure::Busy
        })
    ));
    engine.step(Input::Tick { elapsed_ms: 1000 });
    let out = drain(&mut engine);
    assert_eq!(out.len(), 8);
    assert!(matches!(
        out.last(),
        Some(Output::Failed {
            handle: 1,
            why: Failure::Timeout
        })
    ));
}

/// A lookup that ends takes its still-queued queries with it, so none
/// goes out under a later lookup with the same handle.
#[test]
fn an_ended_lookups_queries_never_go_out_under_a_later_lookup() {
    let mut engine = two_sends();
    let slot = sent_once(&mut engine);
    let sent = engine.lookups.rows[slot].attempts[0];
    // The reply came before the drain: the transmission leaves the lookup.
    engine.consume_attempt(slot, sent.route, sent.id);
    engine.remove_server(0, slot, 0);
    engine.remove_server(0, slot, 1);
    assert_eq!(engine.lookups(), 0);
    let mut again = request(1, 100_000);
    again.question.qtype = 28;
    engine.step(Input::Lookup(again));
    assert_eq!(engine.lookups(), 1);
    match drain(&mut engine).as_slice() {
        [
            Output::Failed {
                handle: 1,
                why: Failure::NoServers,
            },
        ] => {}
        _ => panic!("expected noServers alone"),
    }
}

/// A cancel of a lookup takes back its own queries, never the result an
/// earlier lookup with the same handle left queued.
#[test]
fn a_cancel_keeps_an_earlier_lookups_result() {
    let mut engine = two_sends();
    engine.step(Input::Lookup(request(1, 100)));
    engine.step(Input::Tick { elapsed_ms: 100 });
    assert_eq!(engine.lookups(), 0);
    engine.step(Input::Lookup(request(1, 100_000)));
    engine.step(Input::Cancel { handle: 1 });
    assert_eq!(engine.lookups(), 0);
    assert!(matches!(
        drain(&mut engine).as_slice(),
        [Output::Failed {
            handle: 1,
            why: Failure::Timeout
        }]
    ));
}

/// A server with no source address of its family is not a next server; it
/// is skipped in the round like a removed one.
/// Servers A (IPv4) and B (IPv6) on an IPv4-only host: the lookup retries
/// A until A's retry limit instead of failing after one transmission, and
/// fails only when no server can be sent to.
#[test]
fn a_server_this_host_cannot_reach_is_skipped_in_the_round() {
    let mut engine = roomy();
    let mut mixed = request(1, 1_000_000);
    mixed.servers = [endpoint(53, 53), endpoint6(54, 53)];
    engine.step(Input::Lookup(mixed));
    let mut elapsed = 0;
    for id in 0..4u16 {
        engine.step(Input::Entropy {
            id: 70 + id,
            port: 40000 + id,
            case: [0; 32],
        });
        engine.step(Input::Tick {
            elapsed_ms: elapsed,
        });
        assert_eq!(one_query_to(&mut engine).0, 0);
        elapsed = 7500;
    }
    engine.step(Input::Entropy {
        id: 80,
        port: 40010,
        case: [0; 32],
    });
    engine.step(Input::Tick {
        elapsed_ms: elapsed,
    });
    assert_eq!(engine.lookups(), 0);
    assert!(matches!(
        engine.step(Input::Drain),
        Some(Output::Failed {
            handle: 1,
            why: Failure::NoServers
        })
    ));
    assert!(engine.step(Input::Drain).is_none());
}

/// BADVERS to a query without OPT is a server fault
/// (RFC 1035 section 7.2): that server is removed like for any other
/// error RCODE and the lookup goes on to the next server; only a lookup
/// that requires EDNS fails for it.
#[test]
fn badvers_to_a_query_without_opt_removes_the_server() {
    let mut engine = roomy();
    let mut classic = request(1, 100_000);
    classic.edns = EdnsMode::Off;
    engine.step(Input::Lookup(classic));
    engine.step(Input::Entropy {
        id: 70,
        port: 40000,
        case: [0; 32],
    });
    engine.step(Input::Tick { elapsed_ms: 0 });
    assert_eq!(one_query_to(&mut engine), (0, None));
    engine.step(Input::Tick { elapsed_ms: 10 });
    let mut local = config().sources[0];
    local.port = 40000;
    let route = Route::Udp {
        local,
        remote: request(1, 0).servers[0],
    };
    // BADVERS: header RCODE 0 with an OPT row whose extended RCODE is 1.
    let mut badvers = reply(70, 0x80, 1, 0);
    badvers.records[0] = message::Record {
        kind: 41,
        ttl: 1 << 24,
        ..message::Record::ZERO
    };
    badvers.additionals = 1;
    assert_eq!(badvers.full_rcode(), 16);
    let at = engine.reply_lookup(&route, &badvers);
    assert_eq!(at, 0);
    assert_eq!(engine.take_reply(at, &route, &badvers), Taken::Again);
    assert_eq!(engine.lookups(), 1);
    engine.step(Input::Entropy {
        id: 71,
        port: 40001,
        case: [0; 32],
    });
    engine.step(Input::Tick { elapsed_ms: 0 });
    assert_eq!(one_query_to(&mut engine), (1, None));
}

/// A server whose request names a source address this
/// host does not hold cannot be reached from this host, like a server of a
/// family it has no source of: it starts removed, and a lookup with no
/// other server ends with no servers left, over UDP and over TCP, never
/// with its work counted as used up.
#[test]
fn a_named_source_this_host_does_not_hold_leaves_no_server() {
    for tcp_first in [false, true] {
        let mut engine = two_sources(endpoint(1, 50000), endpoint(2, 50000));
        let mut named = request(1, 100_000);
        named.server_count = 1;
        named.sources[0] = address(9);
        named.tcp_first = tcp_first;
        engine.step(Input::Lookup(named));
        engine.step(Input::Entropy {
            id: 9,
            port: 40000,
            case: [0; 32],
        });
        engine.step(Input::Tick { elapsed_ms: 0 });
        assert!(matches!(
            drain(&mut engine).as_slice(),
            [Output::Failed {
                handle: 1,
                why: Failure::NoServers
            }]
        ));
        assert_eq!(engine.lookups(), 0);
    }
}

/// A truncated reply from a server already removed
/// (after its SERVFAIL) does not make the TCP retry wait for that server:
/// the retry goes to a server that is not removed, here server 1.
#[test]
fn a_tcp_retry_never_prefers_a_removed_server() {
    let mut engine = roomy();
    engine.step(Input::Lookup(request(1, 100_000)));
    engine.step(Input::Entropy {
        id: 70,
        port: 40000,
        case: [0; 32],
    });
    engine.step(Input::Tick { elapsed_ms: 0 });
    assert_eq!(one_query_to(&mut engine).0, 0);
    let slot = engine.lookups.slot(0);
    engine.remove_server(0, slot, 0);
    assert_eq!(engine.lookups.rows[slot].removed, 1);
    engine.retry_tcp(slot, 0);
    assert!(engine.lookups.rows[slot].tcp);
    assert!(engine.lookups.rows[slot].preferred.is_none());
    engine.step(Input::Tick { elapsed_ms: 0 });
    let mut out = std::vec::Vec::new();
    while let Some(o) = engine.step(Input::Drain) {
        out.push(o);
    }
    match out.as_slice() {
        [Output::Connect { remote, .. }] => assert!(remote.same(&request(1, 0).servers[1])),
        _ => panic!("one open to server 1"),
    }
}

/// Board decision (connection keys): a key names one connection. A second
/// `Established` with a key already live is ignored, so the first
/// connection keeps the key: a SERVFAIL on that key is the first
/// connection's server's, and that server is the one removed.
#[test]
fn a_duplicate_connection_key_keeps_the_first_connection() {
    let mut engine = roomy();
    let mut tcp = request(1, 100_000);
    tcp.tcp_first = true;
    engine.step(Input::Lookup(tcp));
    engine.step(Input::Tick { elapsed_ms: 0 });
    let (local, remote) = match engine.step(Input::Drain) {
        Some(Output::Connect { local, remote }) => (local, remote),
        _ => panic!("one open"),
    };
    assert!(remote.same(&request(1, 0).servers[0]));
    for to in [remote, request(1, 0).servers[1]] {
        engine.step(Input::Established(Connection {
            key: 5,
            local,
            remote: to,
            client: true,
            activity: engine.now(),
        }));
    }
    assert_eq!(engine.connections(), 1);
    engine.step(Input::Entropy {
        id: 77,
        port: 0,
        case: [0; 32],
    });
    engine.step(Input::Tick { elapsed_ms: 0 });
    assert!(matches!(
        engine.step(Input::Drain),
        Some(Output::Query {
            route: Route::Tcp { key: 5 },
            id: 77,
            ..
        })
    ));
    let route = Route::Tcp { key: 5 };
    let mut servfail = reply(77, 0x80, 1, 0);
    servfail.octets.0[3] = 2;
    let at = engine.reply_lookup(&route, &servfail);
    assert_eq!(at, 0);
    assert_eq!(engine.take_reply(at, &route, &servfail), Taken::Again);
    assert_eq!(engine.lookups.rows[engine.lookups.slot(0)].removed, 1);
}

#[test]
fn a_stage_fits_only_far_from_the_end_of_the_address_space() {
    assert!(responder::stage_fits(0));
    assert!(responder::stage_fits(1 << 20));
    assert!(responder::stage_fits(usize::MAX - 65_600));
    assert!(!responder::stage_fits(usize::MAX - 65_599));
    assert!(!responder::stage_fits(usize::MAX));
}

/// A TCP lookup with one server, retry limit 2 and work for six sends,
/// after its open completed on connection `key`: returns the engine.
fn tcp_on(key: u64) -> Dns<8, 2, 8, 16, 16, 2, 2> {
    let mut engine = Dns::<8, 2, 8, 16, 16, 2, 2>::new(Config {
        work_limit: 6,
        max_retained: 16,
        retry_limit: 2,
        ..config()
    })
    .expect("valid config");
    let mut tcp = request(1, 1_000_000);
    tcp.tcp_first = true;
    tcp.server_count = 1;
    engine.step(Input::Lookup(tcp));
    engine.step(Input::Tick { elapsed_ms: 0 });
    let (local, remote) = match engine.step(Input::Drain) {
        Some(Output::Connect { local, remote }) => (local, remote),
        _ => panic!("one open"),
    };
    engine.step(Input::Established(Connection {
        key,
        local,
        remote,
        client: true,
        activity: engine.now(),
    }));
    engine
}

/// A TCP query lost before the driver takes it does not count toward the
/// server's retry limit. A query the driver took still counts after its
/// connection closes or aborts.
#[test]
fn a_tcp_query_lost_unsent_does_not_count_toward_the_retry_limit() {
    for abort in [false, true] {
        let mut engine = tcp_on(5);
        // Query 1 is queued on key 5; the connection goes before the drain.
        engine.step(Input::Entropy {
            id: 1,
            port: 0,
            case: [0; 32],
        });
        engine.step(Input::Tick { elapsed_ms: 0 });
        assert_eq!(engine.queued(), 1);
        if abort {
            engine.step(Input::AbortConnection { key: 5 });
            assert!(matches!(
                engine.step(Input::Drain),
                Some(Output::Close { key: 5 })
            ));
        } else {
            engine.step(Input::Closed { key: 5 });
        }
        assert!(engine.step(Input::Drain).is_none());
        let row = engine.lookups.rows[engine.lookups.slot(0)];
        assert_eq!(row.tcp_sends[0], 0);
        // Reopen, and send two queries that go out; the second's wait ends
        // the lookup with the server at its limit.
        engine.step(Input::Tick { elapsed_ms: 0 });
        let (local, remote) = match engine.step(Input::Drain) {
            Some(Output::Connect { local, remote }) => (local, remote),
            _ => panic!("a second open"),
        };
        engine.step(Input::Established(Connection {
            key: 6,
            local,
            remote,
            client: true,
            activity: engine.now(),
        }));
        let mut sent = 0;
        for id in 2..4u16 {
            engine.step(Input::Entropy {
                id,
                port: 0,
                case: [0; 32],
            });
            engine.step(Input::Tick { elapsed_ms: 10000 });
            if let Some(Output::Query {
                route: Route::Tcp { key: 6 },
                ..
            }) = engine.step(Input::Drain)
            {
                sent += 1;
            }
        }
        assert_eq!(sent, 2);
        assert_eq!(engine.lookups(), 1);
        engine.step(Input::Tick { elapsed_ms: 10000 });
        assert!(matches!(
            engine.step(Input::Drain),
            Some(Output::Failed {
                handle: 1,
                why: Failure::NoServers
            })
        ));
    }
}

/// A TCP query the driver took before its connection closed still counts:
/// after it and one more, the server is at its limit.
#[test]
fn a_tcp_query_sent_before_its_connection_closed_still_counts() {
    let mut engine = tcp_on(5);
    engine.step(Input::Entropy {
        id: 1,
        port: 0,
        case: [0; 32],
    });
    engine.step(Input::Tick { elapsed_ms: 0 });
    assert!(matches!(
        engine.step(Input::Drain),
        Some(Output::Query {
            route: Route::Tcp { key: 5 },
            ..
        })
    ));
    engine.step(Input::Closed { key: 5 });
    let row = engine.lookups.rows[engine.lookups.slot(0)];
    assert_eq!(row.tcp_sends[0], 1);
}

#[test]
fn timers_valid_checks_every_bound() {
    assert!(timers_valid(
        UDP_MINIMUM_LOWER_MS,
        NO_HISTORY_LOWER_MS,
        2,
        5_000
    ));
    assert!(timers_valid(5_000, 10_000, 1, CLOCK_LIMIT - 1));
    assert!(!timers_valid(
        UDP_MINIMUM_LOWER_MS - 1,
        NO_HISTORY_LOWER_MS,
        2,
        5_000
    ));
    assert!(!timers_valid(5_001, NO_HISTORY_LOWER_MS, 2, 5_000));
    assert!(!timers_valid(
        UDP_MINIMUM_LOWER_MS,
        NO_HISTORY_LOWER_MS - 1,
        2,
        5_000
    ));
    assert!(!timers_valid(UDP_MINIMUM_LOWER_MS, 10_001, 2, 5_000));
    assert!(!timers_valid(
        UDP_MINIMUM_LOWER_MS,
        NO_HISTORY_LOWER_MS,
        0,
        5_000
    ));
    assert!(!timers_valid(
        UDP_MINIMUM_LOWER_MS,
        NO_HISTORY_LOWER_MS,
        2,
        0
    ));
    assert!(!timers_valid(
        UDP_MINIMUM_LOWER_MS,
        NO_HISTORY_LOWER_MS,
        2,
        CLOCK_LIMIT
    ));
}

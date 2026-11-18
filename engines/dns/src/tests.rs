//! Properties of the engine, checked against the spec's rules on generated
//! inputs: admission, credit, connection loss and the output queue.

use crate::*;

type Engine = Dns<8, 2, 4, 8, 8>;

fn config() -> Config {
    Config {
        work_limit: 1,
        max_retained: 8,
        udp_receive: 1232,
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
    engine.step(Input::Entropy { id: 7, port: 5000 });
    engine.step(Input::Entropy { id: 8, port: 6000 });
    assert!(matches!(engine.draw, Some((7, 5000))));
}

#[test]
fn a_lost_connection_reschedules_only_its_transmissions() {
    let mut engine = Engine::new(config()).expect("valid config");
    engine.step(Input::Lookup(request(1, 100)));
    let row = &mut engine.lookups[0];
    row.attempts[0] = Attempt {
        route: Route::Tcp { key: 5 },
        id: 1,
        opt: None,
        sent: 0,
    };
    row.attempts[1] = Attempt {
        route: Route::Tcp { key: 6 },
        id: 2,
        opt: None,
        sent: 0,
    };
    row.attempt_count = 2;
    row.next = 50;
    engine.step(Input::Closed { key: 7 });
    assert_eq!(engine.lookups[0].attempt_count, 2);
    assert_eq!(engine.lookups[0].next, 50);
    engine.step(Input::Closed { key: 5 });
    assert_eq!(engine.lookups[0].attempt_count, 1);
    assert!(engine.lookups[0].attempts[0].route.is_tcp(6));
    assert_eq!(engine.lookups[0].next, engine.now());
}

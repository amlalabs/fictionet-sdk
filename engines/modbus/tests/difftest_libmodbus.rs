//! Client transaction scenarios of libmodbus's `tests/unit-test-client.c`
//! and tokio-modbus 0.17's `src/service/tcp.rs`, written again as our own
//! tests against the engine's transaction table, and a model check of the
//! pairing rules of the Messaging on TCP/IP Implementation Guide V1.0b
//! [TCP 4.4.1.2, 4.4.1.3].
//!
//! libmodbus and tokio-modbus both turn a reply under a wrong transaction
//! identifier into an error for the request. [TCP 4.4.1.3] says such a
//! response "must be discarded", and the request stays pending: here the
//! reply completes nothing and the right reply still completes the request.

use fictionet_engine_modbus::{ClientPending, Connection, Connections, Role};

/// "Response with an invalid TID or slave": libmodbus sends a read and the
/// server answers under another identifier. The response matches no
/// pending transaction, so it is discarded; the request is still pending
/// and the reply under its own identifier completes it once.
#[test]
fn reply_under_another_identifier_is_discarded() {
    let mut pending = ClientPending::new();
    let tid = pending.reserve(1, "read 0x171").unwrap();
    assert!(pending.sent(tid));
    for other in (0..=u16::MAX).filter(|&other| other != tid) {
        assert_eq!(pending.matching(1, other), None, "identifier {other}");
        assert_eq!(pending.complete(1, other), None, "identifier {other}");
    }
    assert_eq!(pending.matching(1, tid), Some(&"read 0x171"));
    assert_eq!(pending.complete(1, tid), Some("read 0x171"));
    assert_eq!(
        pending.complete(1, tid),
        None,
        "a second reply is discarded"
    );
}

/// tokio-modbus `invalid_validate_not_same_transaction_id`, and the
/// identifier is bound to the connection the request went out on
/// [TCP 4.4.1.3]: the same identifier on another connection is no reply.
#[test]
fn reply_on_another_connection_is_discarded() {
    let mut pending = ClientPending::new();
    let tid = pending.reserve(7, 70).unwrap();
    assert!(pending.sent(tid));
    for connection in [0, 6, 8, u64::MAX] {
        assert_eq!(pending.complete(connection, tid), None);
    }
    assert_eq!(pending.complete(7, tid), Some(70));
}

/// tokio-modbus `invalid_validate_not_same_unit_id` makes a unit
/// identifier that differs from the request's an error. For a server on
/// the TCP network the unit identifier "is not significant ... and must be
/// discarded" [TCP 4.4.1.3]: the pairing is by connection and transaction
/// identifier alone, which is all the engine's table is keyed by.
#[test]
fn pairing_needs_only_the_connection_and_identifier() {
    let mut pending = ClientPending::new();
    let tid = pending.reserve(3, 30).unwrap();
    assert!(pending.sent(tid));
    assert_eq!(pending.complete(3, tid), Some(30));
}

/// A reply can only answer a request that has gone out: before TCP
/// management has taken the request, no response matches it
/// [TCP 4.4.1.2, 4.4.1.3].
#[test]
fn reply_before_the_request_is_sent_is_discarded() {
    let mut pending = ClientPending::new();
    let tid = pending.reserve(2, 20).unwrap();
    assert_eq!(pending.complete(2, tid), None);
    assert!(pending.sent(tid));
    assert_eq!(pending.complete(2, tid), Some(20));
}

/// libmodbus closes and reconnects between its error tests. Each request
/// still pending on the closed connection is returned once, for its
/// negative confirmation, and the other connection's requests stay
/// pending [TCP 4.2.1.2, 4.4.1.3].
#[test]
fn closing_ends_each_pending_request_once() {
    let mut pending = ClientPending::new();
    let mut closed = Vec::new();
    let mut kept = Vec::new();
    for at in 0..12u16 {
        let connection = u64::from(at % 3);
        let tid = pending.reserve(connection, at).unwrap();
        assert!(pending.sent(tid));
        if connection == 1 {
            closed.push((tid, at));
        } else {
            kept.push((connection, tid, at));
        }
    }
    let mut ended = Vec::new();
    while let Some(row) = pending.close_next(1) {
        ended.push(row);
    }
    ended.sort_unstable();
    closed.sort_unstable();
    assert_eq!(ended, closed);
    for (tid, _) in &closed {
        assert_eq!(pending.complete(1, *tid), None, "no reply after close");
    }
    for (connection, tid, at) in kept {
        assert_eq!(pending.complete(connection, tid), Some(at));
    }
}

/// libmodbus reconnects after a close with a new socket. TCP management
/// hands out a new handle, and the handle of the closed connection is not
/// taken again [TCP 4.2.1.2].
#[test]
fn reconnection_uses_a_new_handle() {
    let mut connections: Connections<4> = Connections::new();
    let first = Connection {
        id: 1,
        remote: 0x7F00_0001,
        local_port: 49152,
        remote_port: 1502,
        role: Role::Client,
    };
    assert!(connections.opened(first));
    assert!(connections.closed(1));
    assert!(!connections.opened(first));
    assert!(connections.opened(Connection { id: 2, ..first }));
}

/// A small xorshift generator: the model check needs a fixed sequence
/// of operations, not a good random one.
struct Steps(u64);

impl Steps {
    const fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % n
    }
}

/// One pending request in the model: its connection, identifier, whether
/// it has gone out, and its tag.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Row {
    connection: u64,
    tid: u16,
    sent: bool,
    tag: u32,
}

/// The pairing rules checked against a list of pending requests over long
/// random runs of reserve, send, reply, release and close on four
/// connections:
/// - an identifier is unique among the pending requests of its connection
///   [TCP 4.4.1.2];
/// - a reply completes a request exactly when one with its identifier is
///   pending and sent on that connection, and otherwise changes nothing
///   [TCP 4.4.1.3];
/// - a close returns each of the connection's pending requests once.
///
/// The table's capacity, sixteen pending requests in all, is the
/// engine's own limit; the model holds it to that.
#[test]
fn pairing_follows_the_model() {
    let mut steps = Steps(0x9E37_79B9_7F4A_7C15);
    let mut table: ClientPending<u32> = ClientPending::new();
    let mut model: Vec<Row> = Vec::new();
    let mut tag = 0u32;
    for _ in 0..200_000 {
        let connection = steps.below(4);
        match steps.below(6) {
            0 | 1 => {
                tag += 1;
                let reserved = table.reserve(connection, tag);
                if model.len() < 16 {
                    let tid = reserved.expect("room for a request");
                    assert!(
                        !model
                            .iter()
                            .any(|row| row.connection == connection && row.tid == tid),
                        "identifier {tid} already pending on {connection}"
                    );
                    model.push(Row {
                        connection,
                        tid,
                        sent: false,
                        tag,
                    });
                } else {
                    assert_eq!(reserved, None, "sixteen pending");
                }
            }
            2 => {
                if let Some(at) = pick(&mut steps, model.len()) {
                    assert!(table.sent(model[at].tid));
                    model[at].sent = true;
                }
            }
            3 => {
                let tid = reply_identifier(&mut steps, &model);
                let expected = model
                    .iter()
                    .position(|row| row.connection == connection && row.tid == tid && row.sent);
                assert_eq!(
                    table.matching(connection, tid),
                    expected.map(|at| &model[at].tag)
                );
                let completed = table.complete(connection, tid);
                match expected {
                    Some(at) => assert_eq!(completed, Some(model.remove(at).tag)),
                    None => assert_eq!(completed, None),
                }
            }
            4 => {
                if let Some(at) = pick(&mut steps, model.len()) {
                    assert!(table.release(model[at].tid));
                    model.remove(at);
                }
            }
            _ => close_against_the_model(&mut table, &mut model, connection),
        }
    }
}

/// A close returns each of the connection's pending requests once and
/// leaves the others.
fn close_against_the_model(table: &mut ClientPending<u32>, model: &mut Vec<Row>, connection: u64) {
    let mut ended = Vec::new();
    while let Some((tid, tag)) = table.close_next(connection) {
        ended.push((tid, tag));
    }
    let mut expected: Vec<(u16, u32)> = model
        .iter()
        .filter(|row| row.connection == connection)
        .map(|row| (row.tid, row.tag))
        .collect();
    model.retain(|row| row.connection != connection);
    ended.sort_unstable();
    expected.sort_unstable();
    assert_eq!(ended, expected);
}

fn pick(steps: &mut Steps, len: usize) -> Option<usize> {
    if len == 0 {
        None
    } else {
        let len = u64::try_from(len).unwrap();
        Some(usize::try_from(steps.below(len)).unwrap())
    }
}

/// The identifier of a reply: usually one that is pending somewhere, so
/// that replies on the wrong connection and before sending are common,
/// and sometimes any identifier at all.
fn reply_identifier(steps: &mut Steps, model: &[Row]) -> u16 {
    match pick(steps, model.len()) {
        Some(at) if steps.below(4) != 0 => model[at].tid,
        _ => u16::try_from(steps.below(1 << 16)).unwrap(),
    }
}

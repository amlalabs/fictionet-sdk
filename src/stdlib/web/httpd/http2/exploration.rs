//! Complete connection snapshots share one canonical storage graph with peers.

use super::*;
use crate::stdlib::layer::{ChargedDequeKey, ChargedSegmentsKey, ChargedVecKey, SlotsKey};
use crate::stdlib::protocols::fields::FieldsKey;
use fictionet_buf::{BudgetKey, ChargeKey, ChunkKey, Exploration, PoolKey};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct BlockKey {
    stream: u32,
    end: bool,
    self_dependent: bool,
    whole: Option<ChunkKey>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum ReadKey {
    Preface,
    Refused {
        header: FrameHeader,
        error: wire::Error,
        scope: wire::ErrorScope,
        oversized: bool,
    },
    Begin(Begin),
    Setting(wire::Setting),
    Content(ChunkKey),
    End(FrameHeader),
}

fn read_key(read: &Read, storage: &mut Exploration) -> ReadKey {
    match read {
        Read::Preface => ReadKey::Preface,
        Read::Refused {
            header,
            error,
            scope,
            oversized,
        } => ReadKey::Refused {
            header: *header,
            error: *error,
            scope: *scope,
            oversized: *oversized,
        },
        Read::Begin(begin) => ReadKey::Begin(begin.clone()),
        Read::Setting(setting) => ReadKey::Setting(*setting),
        Read::Content(chunk) => ReadKey::Content(storage.chunk(chunk)),
        Read::End(header) => ReadKey::End(*header),
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum EndKey {
    Open,
    Ended(Option<FieldsKey>),
    Told,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum ReplyKey {
    Waiting,
    Body,
    Ending(Option<HeadersKey>),
    Ended,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct HeadersKey {
    fields: Vec<(http::HeaderName, HeaderValue, bool)>,
    capacity: usize,
}

fn headers_key(headers: &HeaderMap) -> HeadersKey {
    HeadersKey {
        fields: headers
            .iter()
            .map(|(name, value)| (name.clone(), value.clone(), value.is_sensitive()))
            .collect(),
        capacity: headers.capacity(),
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct RequestKey {
    method: http::Method,
    uri: http::Uri,
    version: http::Version,
    headers: HeadersKey,
}

fn request_key(request: &Request<()>) -> RequestKey {
    assert!(
        request.extensions().is_empty(),
        "opaque request extensions cannot be explored"
    );
    RequestKey {
        method: request.method().clone(),
        uri: request.uri().clone(),
        version: request.version(),
        headers: headers_key(request.headers()),
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct StreamKey {
    id: u32,
    accepted: bool,
    content_remaining: Option<u64>,
    closed: bool,
    receive_window: i32,
    credit_due: bool,
    pending: ChargedDequeKey<ChunkKey>,
    windowed_bytes: u32,
    unwindowed_bytes: u64,
    delivery_credit: u64,
    peak_credit: u64,
    credited: bool,
    overflow: Overflow,
    end: EndKey,
    response_window: i32,
    response_credit: u64,
    queue: ChargedDequeKey<ChunkKey>,
    queued_bytes: u64,
    written_bytes: u64,
    stalled_since: Option<i128>,
    reply: ReplyKey,
    turn: Turn,
}

fn relative(at: Instant, now: Instant) -> i128 {
    at.since_start().as_nanos() as i128 - now.since_start().as_nanos() as i128
}

fn stream_key(stream: &Stream, storage: &mut Exploration, now: Instant) -> StreamKey {
    let receive = &stream.receive;
    let delivery = &stream.delivery;
    let response = &stream.response;
    StreamKey {
        id: stream.id,
        accepted: stream.accepted,
        content_remaining: receive.content_remaining,
        closed: receive.closed,
        receive_window: receive.window,
        credit_due: receive.credit_due,
        pending: delivery
            .pending
            .exploration_key(storage, |chunk, storage| storage.chunk(chunk)),
        windowed_bytes: delivery.windowed_bytes,
        unwindowed_bytes: delivery.unwindowed_bytes,
        delivery_credit: delivery.credit_bytes,
        peak_credit: delivery.peak_credit_bytes,
        credited: delivery.credited,
        overflow: delivery.overflow.clone(),
        end: match &delivery.end {
            RequestEnd::Open => EndKey::Open,
            RequestEnd::Ended(trailers) => EndKey::Ended(
                trailers
                    .as_ref()
                    .map(|trailers| trailers.exploration_key(storage)),
            ),
            RequestEnd::Told => EndKey::Told,
        },
        response_window: response.window,
        response_credit: response.credit_bytes,
        queue: response
            .queue
            .exploration_key(storage, |chunk, storage| storage.chunk(chunk)),
        queued_bytes: response.queued_bytes,
        written_bytes: response.written_bytes,
        stalled_since: response.stalled_since.map(|at| relative(at, now)),
        reply: match &response.reply {
            Reply::Waiting => ReplyKey::Waiting,
            Reply::Body => ReplyKey::Body,
            Reply::Ending(headers) => {
                ReplyKey::Ending(headers.as_ref().map(|headers| headers_key(headers)))
            }
            Reply::Ended => ReplyKey::Ended,
        },
        turn: response.turn,
    }
}

/// An event from the connection to the router, with its storage.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum UpKey {
    /// A new exchange with its opening and first credit.
    Opened(ChildId, OpeningKey, u64),
    /// An event of one exchange.
    Child(ChildId, ExchangeEventKey),
    /// Credit an exchange may use for its commands.
    Credit(ChildId, u64),
    /// An exchange the connection ended.
    Closed(ChildId),
}

pub(super) fn up_key(
    event: &MuxEvent<HttpExchange, Top, Opening>,
    storage: &mut Exploration,
    now: Instant,
) -> UpKey {
    match event {
        MuxEvent::Opened(child, opening, credit) => {
            UpKey::Opened(child.id(), opening.exploration_key(storage, now), *credit)
        }
        MuxEvent::Child(id, event) => UpKey::Child(*id, event.exploration_key(storage)),
        MuxEvent::Credit(id, credit) => UpKey::Credit(*id, *credit),
        MuxEvent::Closed(id) => UpKey::Closed(*id),
        MuxEvent::Control(never) => match *never {},
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct PieceKey {
    chunk: Option<ChunkKey>,
    stream: u32,
    bytes: u64,
    body: u64,
    end: bool,
    continues: bool,
}

/// Every retained HTTP/2 connection field. The enclosing state must also retain
/// the storage graph returned by the shared exploration context.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Http2Key {
    scopes: fictionet_buf::CounterKey,
    limits: Limits,
    phase: Phase,
    input: Option<ChunkKey>,
    held: Option<ReadKey>,
    peer_ended: bool,
    reader: wire::FrameReader,
    headers: wire::HeaderBlocksKey<ChargedSegmentsKey>,
    table: ChargeKey,
    reading: Reading,
    block: Option<BlockKey>,
    heads: Option<PoolKey>,
    small: Option<PoolKey>,
    spare: Option<(ChargedDequeKey<ChunkKey>, ChargedDequeKey<ChunkKey>)>,
    nothing: BudgetKey,
    encoder: hpack::Encoder,
    encoder_held: usize,
    streams: SlotsKey<StreamKey>,
    ids: ChargedVecKey<(u32, ChildId)>,
    resets: ChargedDequeKey<u32>,
    reset_expiry: Vec<i128>,
    recv_window: i32,
    windowed_bytes: u64,
    uncredited: usize,
    credit_due: ChargedVecKey<u32>,
    send_window: i32,
    initial: i32,
    frame: usize,
    last_stream: u32,
    received_settings: bool,
    awaiting_ack: bool,
    /// The time the stalled-response timer is armed for, relative to now.
    stall: Option<i128>,
    continuations: usize,
    error_resets: usize,
    pending_resets: usize,
    batch: bool,
    draining: bool,
    shutdown_ping: Option<[u8; 8]>,
    shutdown_requested: bool,
    goaway_last: Option<u32>,
    up: ChargedDequeKey<UpKey>,
    unwritten_bytes: usize,
    sent: ChargedDequeKey<PieceKey>,
    taken: usize,
    touched: ChargedVecKey<u32>,
    finished: ChargedVecKey<u32>,
    runnable: ChargedDequeKey<u32>,
    awaiting_window: ChargedDequeKey<u32>,
    dates_storage: Option<ChargeKey>,
    last_words: Option<ChargeKey>,
    upgrade: Option<(RequestKey, Option<ChunkKey>)>,
    dates: super::super::response::DatesKey,
    control: Http2Control,
}

impl Http2 {
    /// Exercises the same terminal refusal used when retained storage cannot grow.
    pub fn exploration_budget_refused(&mut self, env: &mut Env<'_, Report, Timer>) {
        self.over_budget(env);
    }

    /// Exercises the shared refusal path for peer abuse limits.
    pub fn exploration_limit_exceeded(&mut self, env: &mut Env<'_, Report, Timer>) {
        if self.phase == Phase::Open {
            self.fail(
                env,
                problem(ErrorCode::EnhanceYourCalm, "peer limit exceeded"),
            );
        }
    }

    /// Bytes queued for the transport but not yet taken by it.
    pub fn exploration_output(&self) -> impl Iterator<Item = &[u8]> {
        self.sent.iter().filter_map(|piece| piece.chunk.as_deref())
    }

    /// Stream identifiers whose exchanges still belong to this connection.
    pub fn exploration_streams(&self) -> impl Iterator<Item = u32> + '_ {
        self.ids.iter().map(|(id, _)| *id)
    }

    /// Whether the connection has stopped accepting frames.
    pub fn exploration_closing(&self) -> bool {
        matches!(self.phase, Phase::Closing | Phase::Closed)
    }

    /// Whether the connection has begun to read a header block and not
    /// read it whole: its HEADERS read, its last CONTINUATION not.
    pub fn exploration_block_pending(&self) -> bool {
        self.codec.headers.pending()
    }

    /// Whether the queue for the transport has a place free, the one the
    /// GOAWAY that ends the connection takes.
    pub fn exploration_goaway_place(&self) -> bool {
        self.sent.places() > self.sent.len()
    }

    /// Captures protocol and storage state without consuming queues or bytes.
    /// Use one context for the connection and all external holders of its chunks.
    pub fn exploration_key(&self, storage: &mut Exploration, now: Instant) -> Http2Key {
        Http2Key {
            scopes: self.scopes.exploration_key(storage),
            limits: self.limits,
            phase: self.phase,
            input: self.input.as_ref().map(|chunk| storage.chunk(chunk)),
            held: self.held.as_ref().map(|read| read_key(read, storage)),
            peer_ended: self.peer_ended,
            reader: self.codec.reader.clone(),
            headers: self
                .codec
                .headers
                .exploration_key(|headers| headers.exploration_key(storage)),
            table: storage.charge(&self.codec.table),
            reading: self.reading,
            block: self.block.as_ref().map(|block| BlockKey {
                stream: block.stream,
                end: block.end,
                self_dependent: block.self_dependent,
                whole: block.whole.as_ref().map(|chunk| storage.chunk(chunk)),
            }),
            heads: self.heads.as_ref().map(|pool| storage.pool(pool)),
            small: self.small.as_ref().map(|pool| storage.pool(pool)),
            spare: self.spare.as_ref().map(|(first, second)| {
                (
                    first.exploration_key(storage, |chunk, storage| storage.chunk(chunk)),
                    second.exploration_key(storage, |chunk, storage| storage.chunk(chunk)),
                )
            }),
            nothing: storage.budget(&self.nothing),
            encoder: self.encoder.clone(),
            encoder_held: self.encoder.held(),
            streams: self
                .streams
                .exploration_key(storage, |stream, storage| stream_key(stream, storage, now)),
            ids: self.ids.exploration_key(storage, |value, _| *value),
            resets: self.resets.exploration_key(storage, |value, _| *value),
            reset_expiry: self
                .reset_expiry
                .iter()
                .map(|&at| relative(at, now))
                .collect(),
            recv_window: self.recv_window,
            windowed_bytes: self.windowed_bytes,
            uncredited: self.uncredited,
            credit_due: self.credit_due.exploration_key(storage, |value, _| *value),
            send_window: self.send_window,
            initial: self.initial,
            frame: self.frame,
            last_stream: self.last_stream,
            received_settings: self.received_settings,
            awaiting_ack: self.awaiting_ack,
            stall: self.stall.exploration_key(now),
            continuations: self.continuations,
            error_resets: self.error_resets,
            pending_resets: self.pending_resets,
            batch: self.batch,
            draining: self.draining,
            shutdown_ping: self.shutdown_ping,
            shutdown_requested: self.shutdown_requested,
            goaway_last: self.goaway_last,
            up: self
                .up
                .exploration_key(storage, |event, storage| up_key(event, storage, now)),
            unwritten_bytes: self.unwritten_bytes,
            sent: self
                .sent
                .exploration_key(storage, |piece, storage| PieceKey {
                    chunk: piece.chunk.as_ref().map(|chunk| storage.chunk(chunk)),
                    stream: piece.stream,
                    bytes: piece.bytes,
                    body: piece.body,
                    end: piece.end,
                    continues: piece.continues,
                }),
            taken: self.taken,
            touched: self.touched.exploration_key(storage, |value, _| *value),
            finished: self.finished.exploration_key(storage, |value, _| *value),
            runnable: self.runnable.exploration_key(storage, |value, _| *value),
            awaiting_window: self
                .awaiting_window
                .exploration_key(storage, |value, _| *value),
            dates_storage: self
                .dates_storage
                .as_ref()
                .map(|charge| storage.charge(charge)),
            last_words: self
                .last_words
                .as_ref()
                .map(|charge| storage.charge(charge)),
            upgrade: self.upgrade.as_ref().map(|upgrade| {
                (
                    request_key(&upgrade.request),
                    upgrade.body.as_ref().map(|chunk| storage.chunk(chunk)),
                )
            }),
            dates: self.dates.exploration_key(now),
            control: self.control,
        }
    }
}

/// One open stream's flow control, as [`Http2::exploration_flow`] reads it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Http2StreamFlow {
    /// The stream's identifier.
    pub id: u32,
    /// The child the stream's exchange goes to.
    pub child: ChildId,
    /// The bytes the client may still send on the stream.
    pub receive_window: i32,
    /// The client sent the request's end.
    pub receive_closed: bool,
    /// The bytes the client lets the server send on the stream.
    pub send_window: i32,
    /// The response's END_STREAM is framed: the stream sends no more DATA.
    pub ended: bool,
    /// The body credit the child holds for its response, as the
    /// connection counts it.
    pub send_credit: u64,
    /// Response bytes queued and not yet framed.
    pub queued: u64,
    /// Request bytes waiting for the child's credit that came within the
    /// receive windows.
    pub held: u64,
    /// Request bytes waiting for the child's credit that came outside
    /// them: the body an `Upgrade: h2c` request brought.
    pub outside: u64,
    /// The bytes of the request's body waiting for the child's credit, as
    /// its queue holds them.
    pub pending: u64,
    /// The child's credit for request bytes, as the connection counts it.
    pub credit: u64,
}

/// The connection's flow control and SETTINGS, as
/// [`Http2::exploration_flow`] reads them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Http2Flow {
    /// The bytes the client may still send on the connection.
    pub receive_window: i32,
    /// The bytes the client lets the server send on the connection.
    pub send_window: i32,
    /// The client's SETTINGS_INITIAL_WINDOW_SIZE the server took last.
    pub initial: i32,
    /// The client's SETTINGS_MAX_FRAME_SIZE the server took last.
    pub frame: usize,
    /// The highest stream the client opened.
    pub last_stream: u32,
    /// The client's first SETTINGS was read.
    pub received_settings: bool,
    /// The server's SETTINGS await the client's ACK.
    pub awaiting_ack: bool,
    /// The open streams, ascending.
    pub streams: Vec<Http2StreamFlow>,
    /// Events waiting for the children to take them.
    pub events: usize,
    /// The output not yet written has reached the most the connection
    /// queues before it stops reading and framing heads.
    pub output_backlogged: bool,
    /// The request bytes all streams hold within the receive windows, as
    /// the connection counts them.
    pub held: u64,
    /// The connection drains: it takes no new stream and closes once its
    /// streams are done.
    pub draining: bool,
}

impl Http2 {
    /// The connection's flow control and SETTINGS, read without changing
    /// anything, for an exploration to judge against RFC 9113.
    pub fn exploration_flow(&self) -> Http2Flow {
        Http2Flow {
            receive_window: self.recv_window,
            send_window: self.send_window,
            initial: self.initial,
            frame: self.frame,
            last_stream: self.last_stream,
            received_settings: self.received_settings,
            awaiting_ack: self.awaiting_ack,
            streams: self
                .ids
                .iter()
                .filter_map(|&(id, child)| {
                    let stream = self.streams.get(child)?;
                    Some(Http2StreamFlow {
                        id,
                        child,
                        receive_window: stream.receive.window,
                        receive_closed: stream.receive.closed,
                        send_window: stream.response.window,
                        ended: matches!(stream.response.reply, Reply::Ended),
                        send_credit: stream.response.credit_bytes,
                        queued: stream.response.queued_bytes,
                        held: u64::from(stream.delivery.windowed_bytes),
                        outside: stream.delivery.unwindowed_bytes,
                        pending: stream
                            .delivery
                            .pending
                            .iter()
                            .map(|chunk| chunk.len() as u64)
                            .sum(),
                        credit: stream.delivery.credit_bytes,
                    })
                })
                .collect(),
            events: self.up.len(),
            output_backlogged: self.unwritten_bytes >= OUT_LIMIT,
            held: self.windowed_bytes,
            draining: self.draining,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::stdlib::layer::Discard;
    use crate::{Seed, SeededEntropy};
    use std::time::Duration;

    fn opened(now: Instant) -> (Http2Key, fictionet_buf::StorageKey) {
        let scopes = ScopeSource::default();
        let mut connection =
            Http2::upgraded(&scopes, Limits::default(), &[], Request::default(), None).unwrap();
        let budget = Budget::unlimited();
        let entropy = SeededEntropy::new(Seed::from_u64(0));
        let mut discard = Discard;
        let mut timers = crate::stdlib::layer::Timetable::new();
        let mut env = Env::new(now, &entropy, &budget, &mut discard, &mut timers);
        let preface = connection.on_event(
            &mut env,
            StreamEvent::Data(Chunk::unpaid(wire::PREFACE.to_vec())),
        );
        assert!(
            matches!(preface, Ok(crate::stdlib::layer::Admit::Taken)),
            "an opened connection takes the client's preface"
        );
        while connection.advance(&mut env).unwrap() {}
        let mut storage = Exploration::default();
        let key = connection.exploration_key(&mut storage, now);
        (key, storage.finish())
    }

    #[test]
    fn connection_keys_measure_deadlines_and_openings_from_now() {
        assert_eq!(
            opened(Instant::ZERO),
            opened(Instant::ZERO + Duration::from_secs(17))
        );
    }

    #[test]
    fn upgrade_settings_are_checked_before_the_connection_opens() {
        for setting in [
            wire::Setting {
                id: 4,
                value: wire::MAX_WINDOW + 1,
            },
            wire::Setting { id: 2, value: 2 },
            wire::Setting { id: 5, value: 1 },
        ] {
            assert!(
                Http2::upgraded(
                    &ScopeSource::default(),
                    Limits::default(),
                    &[setting],
                    Request::default(),
                    None
                )
                .is_err()
            );
        }
        let connection = Http2::upgraded(
            &ScopeSource::default(),
            Limits::default(),
            &[wire::Setting { id: 4, value: 0 }],
            Request::default(),
            None,
        )
        .unwrap();
        assert_eq!(connection.initial, 0);
        assert!(connection.upgrade.is_some());
        assert_eq!(connection.phase, Phase::Opening);
    }
}

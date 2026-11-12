//! The gate every client byte passes before it is sent: the SDK's RFC 9113
//! model of the client's direction, `http2::Session::client_side`, fed
//! the frame first, together with the sender's rules the model leaves to
//! its caller.
//!
//! The model checks framing, header-block sequencing, HPACK, stream
//! numbering, and flow control against the windows the server granted.
//! The gate adds what a sender must know and a receiver cannot: the
//! stream states of RFC 9113 section 5.1 as the client sees them (no
//! frame but PRIORITY on a closed stream, no DATA after END_STREAM), the
//! server's SETTINGS_MAX_CONCURRENT_STREAMS (5.1.2), and waiting for flow
//! control credit instead of overrunning a window (6.9). A second model,
//! `Session::server_side`, reads what the server sends, so the gate knows
//! the server's settings, credit, and which streams it ended.
//!
//! The client model is the SDK's receiver, so it also has the SDK's own
//! resource limits, such as 256 KiB for one header block. Those are the
//! SDK server's choices, not rules of the protocol, and RFC 9113 gives no
//! sender a limit there. When the model stops on one (it reports
//! ENHANCE_YOUR_CALM, which section 7 defines as the receiver's load
//! decision), the gate notes where and goes on with its own rules.

use fictionet::stdlib::codec::Wire;
use fictionet::stdlib::protocols::hpack;
use fictionet::stdlib::protocols::http2::{
    self, Continuation, Data, Dependency, ErrorCode, Event, Frame, Headers, Limits, Ping, Priority,
    Reset, Session, Setting, Settings, WindowUpdate,
};
use std::collections::BTreeMap;

use crate::motif::{Step, Target};

const MAX_WINDOW: i64 = http2::MAX_WINDOW as i64;
/// The receive windows the client grants: room for any response the runs
/// can bring, and for a billion one-byte WINDOW_UPDATEs.
pub const CLIENT_WINDOW: u32 = 1 << 30;
/// The request every HEADERS opens.
const REQUEST: [(&[u8], &[u8]); 4] = [
    (b":method", b"GET"),
    (b":scheme", b"http"),
    (b":path", b"/"),
    (b":authority", b"target"),
];
/// The field a CONTINUATION with a field carries.
const FIELD: (&[u8], &[u8]) = (b"x-field", b"vvvvvvvvvvvvvvvvvvvvvvvvvvvvvvvv");

/// What the gate says about the next step.
#[derive(Debug)]
pub enum Verdict {
    /// The step's frame, which the model accepted.
    Send(Vec<u8>),
    /// The step is legal only once the server does something: grants
    /// credit or ends streams.
    Wait(&'static str),
    /// The step breaks a rule; the connection cannot go on with it.
    Illegal(String),
}

#[derive(Clone, Copy, Debug, Default)]
struct Stream {
    sent_end: bool,
    recv_end: bool,
    send_window: i64,
    recv_window: i64,
}

/// What the server did, as the server-side model read it.
#[derive(Clone, Debug, Default, serde::Serialize, serde::Deserialize)]
pub struct ServerView {
    /// The server's first SETTINGS arrived.
    pub settings_seen: bool,
    /// SETTINGS_MAX_CONCURRENT_STREAMS, if announced.
    pub max_streams: Option<u32>,
    /// Response heads (HEADERS frames that start a response).
    pub responses: u64,
    /// RST_STREAM frames, by error code.
    pub resets: BTreeMap<u32, u64>,
    /// DATA payload bytes.
    pub data_bytes: u64,
    /// GOAWAY: its last stream and error code.
    pub goaway: Option<(u32, u32)>,
    /// The server-side model refused what the server sent.
    pub fault: Option<String>,
}

pub struct Gate {
    client: Option<Session>,
    server: Option<Session>,
    /// Bytes sent when the client model stopped on its own resource limit.
    pub model_limit: Option<(u64, String)>,
    encoder: hpack::Encoder,
    next_stream: u32,
    current: Option<u32>,
    pending_block: Option<u32>,
    /// Streams the client opened that are not closed yet.
    streams: BTreeMap<u32, Stream>,
    conn_send: i64,
    server_initial: i64,
    own_conn: i64,
    /// Frames the connection owes the server: SETTINGS and PING
    /// acknowledgments, sent before the next step.
    owed: Vec<u8>,
    /// Bytes the gate has let through.
    pub sent: u64,
    pub view: ServerView,
}

impl Gate {
    pub fn new() -> Self {
        let limits = Limits {
            frame: http2::MAX_FRAME_SIZE,
            header_block: hpack::MAX_BLOCK,
            header_list: hpack::MAX_DECODED,
            streams: 65_536,
        };
        let mut encoder = hpack::Encoder::new(4096);
        encoder
            .set_capacity(0)
            .expect("zero is within any settings limit");
        Self {
            client: Some(Session::client_side(limits)),
            server: Some(Session::server_side(limits)),
            model_limit: None,
            encoder,
            next_stream: 1,
            current: None,
            pending_block: None,
            streams: BTreeMap::new(),
            conn_send: 65_535,
            server_initial: 65_535,
            own_conn: 65_535,
            owed: Vec::new(),
            sent: 0,
            view: ServerView::default(),
        }
    }

    /// The connection preface: the magic, SETTINGS that turn push off and
    /// grant [`CLIENT_WINDOW`] to every stream, and a WINDOW_UPDATE that
    /// grants it to the connection.
    pub fn preface(&mut self) -> Result<Vec<u8>, String> {
        let mut out = http2::PREFACE.to_vec();
        self.admit(&out)?;
        let settings = Frame::Settings(Settings {
            flags: 0,
            entries: vec![
                Setting { id: 2, value: 0 },
                Setting {
                    id: 4,
                    value: CLIENT_WINDOW,
                },
            ],
        });
        let update = Frame::WindowUpdate(WindowUpdate {
            stream: 0,
            flags: 0,
            increment: CLIENT_WINDOW - 65_535,
        });
        for frame in [settings, update] {
            let bytes = encode(&frame);
            self.admit(&bytes)?;
            out.extend_from_slice(&bytes);
        }
        self.own_conn = i64::from(CLIENT_WINDOW);
        Ok(out)
    }

    /// Frames owed to the server, already admitted by the model.
    pub fn take_owed(&mut self) -> Vec<u8> {
        std::mem::take(&mut self.owed)
    }

    /// Streams open or half-closed, which count toward the server's limit.
    pub fn active(&self) -> usize {
        self.streams.len()
    }

    fn closed(&self, id: u32) -> bool {
        id < self.next_stream && !self.streams.contains_key(&id)
    }

    /// Judges `step` and, if it can be sent now, returns its frame, which
    /// the gate then counts as sent.
    pub fn step(&mut self, step: Step) -> Verdict {
        if let Some(stream) = self.pending_block
            && !matches!(step, Step::Continuation { .. })
        {
            return Verdict::Illegal(format!(
                "{step} while the header block of stream {stream} waits for CONTINUATION (6.10)"
            ));
        }
        let frame = match step {
            Step::Headers {
                end_stream,
                end_headers,
            } => {
                if let Some(max) = self.view.max_streams
                    && self.active() >= max as usize
                {
                    return Verdict::Wait("the server's concurrent stream limit");
                }
                let mut fragment = Vec::new();
                self.encoder
                    .encode_block(
                        REQUEST.iter().map(|&(n, v)| hpack::FieldRef::new(n, v)),
                        &mut fragment,
                    )
                    .expect("the request fields are encodable");
                Frame::Headers(Headers {
                    stream: self.next_stream,
                    flags: u8::from(end_stream) | if end_headers { 4 } else { 0 },
                    fragment,
                    priority: None,
                    padding: None,
                })
            }
            Step::Continuation { end_headers, field } => {
                let Some(stream) = self.pending_block else {
                    return Verdict::Illegal(
                        "CONTINUATION with no header block open (6.10)".into(),
                    );
                };
                let mut fragment = Vec::new();
                if field {
                    self.encoder
                        .encode_block([hpack::FieldRef::new(FIELD.0, FIELD.1)], &mut fragment)
                        .expect("the field is encodable");
                }
                Frame::Continuation(Continuation {
                    stream,
                    flags: if end_headers { 4 } else { 0 },
                    fragment,
                })
            }
            Step::Data { len, end_stream } => {
                let Some(id) = self.current else {
                    return Verdict::Illegal("DATA before any stream is open".into());
                };
                let Some(s) = self.streams.get(&id) else {
                    return Verdict::Illegal(format!("DATA on closed stream {id} (5.1)"));
                };
                if s.sent_end {
                    return Verdict::Illegal(format!(
                        "DATA on stream {id} after its END_STREAM (5.1)"
                    ));
                }
                let n = i64::from(len);
                if n > self.conn_send {
                    return Verdict::Wait("connection flow-control credit");
                }
                if n > s.send_window {
                    return Verdict::Wait("stream flow-control credit");
                }
                Frame::Data(Data {
                    stream: id,
                    flags: u8::from(end_stream),
                    data: vec![0; usize::from(len)],
                    padding: None,
                })
            }
            Step::Reset { code } => {
                let Some(id) = self.current else {
                    return Verdict::Illegal("RST_STREAM before any stream is open (5.1)".into());
                };
                if self.closed(id) {
                    return Verdict::Illegal(format!("RST_STREAM on closed stream {id} (5.1)"));
                }
                Frame::Reset(Reset {
                    stream: id,
                    flags: 0,
                    code,
                })
            }
            Step::WindowUpdate { target } => {
                let stream = match target {
                    Target::Connection => {
                        if self.own_conn + 1 > MAX_WINDOW {
                            return Verdict::Illegal(
                                "connection window past 2^31 - 1 (6.9.1)".into(),
                            );
                        }
                        0
                    }
                    Target::Current => {
                        let Some(id) = self.current else {
                            return Verdict::Illegal(
                                "WINDOW_UPDATE before any stream is open (5.1)".into(),
                            );
                        };
                        let Some(s) = self.streams.get(&id) else {
                            return Verdict::Illegal(format!(
                                "WINDOW_UPDATE on closed stream {id} (5.1)"
                            ));
                        };
                        if s.recv_window + 1 > MAX_WINDOW {
                            return Verdict::Illegal(format!(
                                "stream {id} window past 2^31 - 1 (6.9.1)"
                            ));
                        }
                        id
                    }
                    Target::NextIdle => {
                        return Verdict::Illegal("WINDOW_UPDATE on an idle stream (5.1)".into());
                    }
                };
                Frame::WindowUpdate(WindowUpdate {
                    stream,
                    flags: 0,
                    increment: 1,
                })
            }
            Step::Settings => Frame::Settings(Settings {
                flags: 0,
                entries: vec![],
            }),
            Step::Ping => Frame::Ping(Ping {
                flags: 0,
                opaque: [0; 8],
            }),
            Step::Priority { target } => {
                let stream = match target {
                    Target::Current => match self.current {
                        Some(id) => id,
                        None => {
                            return Verdict::Illegal("PRIORITY before any stream is open".into());
                        }
                    },
                    Target::NextIdle => self.next_stream,
                    Target::Connection => {
                        return Verdict::Illegal("PRIORITY on stream zero (6.3)".into());
                    }
                };
                Frame::Priority(Priority {
                    stream,
                    flags: 0,
                    dependency: Dependency {
                        stream: 0,
                        exclusive: false,
                        weight: 15,
                    },
                })
            }
        };
        let bytes = encode(&frame);
        if let Err(why) = self.admit(&bytes) {
            return Verdict::Illegal(why);
        }
        self.sent_frame(&frame);
        Verdict::Send(bytes)
    }

    /// Updates the client's view after its frame is admitted.
    fn sent_frame(&mut self, frame: &Frame) {
        match frame {
            Frame::Headers(h) => {
                let id = h.stream;
                self.streams.insert(
                    id,
                    Stream {
                        sent_end: h.flags & 1 != 0,
                        recv_end: false,
                        send_window: self.server_initial,
                        recv_window: i64::from(CLIENT_WINDOW),
                    },
                );
                self.current = Some(id);
                self.next_stream += 2;
                if h.flags & 4 == 0 {
                    self.pending_block = Some(id);
                }
                if let Some(server) = &mut self.server {
                    let _ = server.peer_open(id);
                }
            }
            Frame::Continuation(c) => {
                if c.flags & 4 != 0 {
                    self.pending_block = None;
                }
            }
            Frame::Data(d) => {
                let n = d.data.len() as i64;
                self.conn_send -= n;
                if let Some(s) = self.streams.get_mut(&d.stream) {
                    s.send_window -= n;
                    s.sent_end |= d.flags & 1 != 0;
                }
                self.settle(d.stream);
            }
            Frame::Reset(r) => {
                self.streams.remove(&r.stream);
                if let Some(server) = &mut self.server {
                    server.peer_reset(r.stream);
                }
                self.retire(r.stream);
            }
            Frame::WindowUpdate(u) => {
                let inc = i64::from(u.increment);
                if u.stream == 0 {
                    self.own_conn += inc;
                } else if let Some(s) = self.streams.get_mut(&u.stream) {
                    s.recv_window += inc;
                }
            }
            _ => {}
        }
    }

    /// Closes the stream if both directions have ended.
    fn settle(&mut self, id: u32) {
        if self
            .streams
            .get(&id)
            .is_some_and(|s| s.sent_end && s.recv_end)
        {
            self.streams.remove(&id);
            self.retire(id);
        }
    }

    fn retire(&mut self, id: u32) {
        if let Some(client) = &mut self.client {
            client.retire(id);
        }
        if let Some(server) = &mut self.server {
            server.retire(id);
        }
    }

    /// Feeds bytes the client is about to send to the client model.
    fn admit(&mut self, bytes: &[u8]) -> Result<(), String> {
        let Some(client) = &mut self.client else {
            self.sent += bytes.len() as u64;
            return Ok(());
        };
        let mut rest = bytes;
        let mut events = Vec::new();
        let mut failure = None;
        loop {
            let n = client.push(rest);
            rest = &rest[n..];
            while let Some(event) = client.next() {
                match event {
                    Ok(event) => events.push(event),
                    Err(e) => failure = Some(e),
                }
            }
            if rest.is_empty() || failure.is_some() || n == 0 {
                break;
            }
        }
        if failure.is_none() && !rest.is_empty() {
            failure = client.failed().copied();
        }
        for event in events {
            match event {
                Event::Settings(s) => {
                    if let Some(server) = &mut self.server
                        && let Err(e) = server.peer_settings(&s)
                    {
                        self.view.fault.get_or_insert(format!("server model: {e}"));
                    }
                }
                Event::WindowUpdate(u) => {
                    if let Some(server) = &mut self.server {
                        let _ = server.peer_window_update(&u);
                    }
                }
                Event::StreamError { stream, error } => {
                    return Err(format!("the model would reset stream {stream}: {error}"));
                }
                _ => {}
            }
        }
        match failure {
            None => {
                self.sent += bytes.len() as u64;
                Ok(())
            }
            Some(e) if e.code == ErrorCode::EnhanceYourCalm => {
                self.model_limit = Some((self.sent, e.to_string()));
                self.client = None;
                self.sent += bytes.len() as u64;
                Ok(())
            }
            Some(e) => Err(format!("the model refused it: {e}")),
        }
    }

    /// Reads bytes the server sent.
    pub fn on_server(&mut self, bytes: &[u8]) {
        let Some(server) = &mut self.server else {
            return;
        };
        let mut rest = bytes;
        let mut events = Vec::new();
        loop {
            let n = server.push(rest);
            rest = &rest[n..];
            while let Some(event) = server.next() {
                events.push(event);
            }
            if rest.is_empty() || n == 0 || server.failed().is_some() {
                break;
            }
        }
        for event in events {
            match event {
                Ok(event) => self.server_event(event),
                Err(e) => {
                    self.view.fault.get_or_insert(format!("server model: {e}"));
                    self.server = None;
                    return;
                }
            }
        }
    }

    fn server_event(&mut self, event: Event) {
        match event {
            Event::Settings(s) => {
                if s.flags & 1 != 0 {
                    return;
                }
                self.view.settings_seen = true;
                for e in &s.entries {
                    match e.id {
                        1 => self.encoder.set_settings_limit(e.value as usize),
                        3 => self.view.max_streams = Some(e.value),
                        4 => {
                            let delta = i64::from(e.value) - self.server_initial;
                            self.server_initial = i64::from(e.value);
                            for st in self.streams.values_mut() {
                                st.send_window += delta;
                            }
                        }
                        _ => {}
                    }
                }
                if let Some(client) = &mut self.client
                    && let Err(e) = client.peer_settings(&s)
                {
                    self.view.fault.get_or_insert(format!("client model: {e}"));
                }
                self.owe(Frame::Settings(Settings {
                    flags: 1,
                    entries: vec![],
                }));
            }
            Event::WindowUpdate(u) => {
                let inc = i64::from(u.increment);
                if u.stream == 0 {
                    self.conn_send += inc;
                } else if let Some(s) = self.streams.get_mut(&u.stream) {
                    s.send_window += inc;
                }
                if let Some(client) = &mut self.client {
                    let _ = client.peer_window_update(&u);
                }
            }
            Event::Headers { stream, end, .. } => {
                self.view.responses += 1;
                if end {
                    self.server_ended(stream);
                }
            }
            Event::Data { stream, data, end } => {
                self.view.data_bytes += data.len() as u64;
                self.own_conn -= data.len() as i64;
                if let Some(s) = self.streams.get_mut(&stream) {
                    s.recv_window -= data.len() as i64;
                }
                if end {
                    self.server_ended(stream);
                }
            }
            Event::Trailers { stream, .. } => self.server_ended(stream),
            Event::Reset { stream, code } => {
                *self.view.resets.entry(code).or_default() += 1;
                self.streams.remove(&stream);
                if let Some(client) = &mut self.client {
                    client.peer_reset(stream);
                }
                self.retire(stream);
            }
            Event::GoAway {
                last_stream, code, ..
            } => {
                self.view.goaway = Some((last_stream, code));
            }
            Event::Ping(p) if p.flags & 1 == 0 => self.owe(Frame::Ping(Ping {
                flags: 1,
                opaque: p.opaque,
            })),
            Event::StreamError { stream, error } => {
                self.view
                    .fault
                    .get_or_insert(format!("server stream {stream}: {error}"));
            }
            _ => {}
        }
    }

    fn server_ended(&mut self, id: u32) {
        if let Some(s) = self.streams.get_mut(&id) {
            s.recv_end = true;
        }
        self.settle(id);
    }

    fn owe(&mut self, frame: Frame) {
        let bytes = encode(&frame);
        match self.admit(&bytes) {
            Ok(()) => self.owed.extend_from_slice(&bytes),
            Err(why) => {
                self.view
                    .fault
                    .get_or_insert(format!("an owed {} was refused: {why}", frame_name(&frame)));
            }
        }
    }
}

fn encode(frame: &Frame) -> Vec<u8> {
    frame
        .to_bytes()
        .expect("the gate builds only writable frames")
}

fn frame_name(frame: &Frame) -> &'static str {
    match frame {
        Frame::Settings(_) => "SETTINGS",
        Frame::Ping(_) => "PING",
        _ => "frame",
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(steps: &[Step]) -> Result<usize, String> {
        let mut gate = Gate::new();
        gate.preface()?;
        let mut sent = 0;
        for &s in steps {
            match gate.step(s) {
                Verdict::Send(_) => sent += 1,
                Verdict::Wait(why) => return Err(format!("wait: {why}")),
                Verdict::Illegal(why) => return Err(why),
            }
        }
        Ok(sent)
    }

    const OPEN: Step = Step::Headers {
        end_stream: false,
        end_headers: true,
    };

    #[test]
    fn a_request_with_a_body_passes() {
        let steps = [
            OPEN,
            Step::Data {
                len: 1024,
                end_stream: false,
            },
            Step::Data {
                len: 0,
                end_stream: true,
            },
        ];
        assert_eq!(run(&steps), Ok(3));
    }

    #[test]
    fn frames_on_a_reset_stream_are_refused() {
        assert!(run(&[OPEN, Step::Reset { code: 8 }, Step::Reset { code: 8 }]).is_err());
        assert!(
            run(&[
                OPEN,
                Step::Reset { code: 8 },
                Step::Priority {
                    target: Target::Current
                }
            ])
            .is_ok()
        );
    }

    #[test]
    fn an_open_header_block_admits_only_continuation() {
        let open = Step::Headers {
            end_stream: true,
            end_headers: false,
        };
        assert!(run(&[open, Step::Ping]).is_err());
        let more = Step::Continuation {
            end_headers: false,
            field: true,
        };
        assert!(run(&[open, more, more, more]).is_ok());
    }

    #[test]
    fn data_waits_for_credit() {
        let data = Step::Data {
            len: 1024,
            end_stream: false,
        };
        // 63 KiB fits the 65,535-byte windows; the 64th KiB must wait.
        let mut steps = vec![OPEN];
        steps.extend(std::iter::repeat_n(data, 63));
        assert_eq!(run(&steps), Ok(64));
        steps.push(data);
        assert!(run(&steps).is_err_and(|e| e.starts_with("wait:")));
    }
}

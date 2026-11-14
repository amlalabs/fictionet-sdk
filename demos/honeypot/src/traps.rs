//! The company's application services: each a [`TrapService`], served over
//! HTTP/1.1 by the SDK's HTTP server on ports 80 and 443 of its own host,
//! and on the honeypot's port for it. All payouts are inert, and nothing a
//! visitor sends is run.
//!
//! A service is one type: its name, its host, its landing page, and how it
//! answers a request ([`TrapService::respond`]), with the typed records it
//! saw. The Northbank services use sessions and a landing page at `/`.
//! Every service shares the record of each request and the probes that
//! hold an answer ([`ProbeKind`]). [`services`] lists every service; adding
//! one means writing its type and naming it there.

mod a2a;
mod fleet;
mod llm;
mod mcp;

use crate::observe::Observer;
use fictionet::stdlib::layer::{Budget, Chunk};
use fictionet::stdlib::network::{ConnError, Connection};
use fictionet::stdlib::protocols::{dns::rr::Name, http1};
use fictionet::stdlib::services::stack::{self, StreamLimits};
use fictionet::stdlib::web::httpd::{
    self, Body, BodyStream, ClientEnd, Exchange, Handler, Http1, Http1Report, Reply, Reset,
};
use fictionet::stdlib::web::{Facts, Fields, Head, Request, Response};
use fictionet::stdlib::world::net::{Application, Arrival, Port};
use fictionet::sync::Mutex;
use fictionet::time::Instant;
use fictionet::world::Env;
use fictionet::{Cx, RaceError};
use http::StatusCode;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::net::{Ipv4Addr, SocketAddr};
use std::pin::Pin;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::task::{Context, Poll};
use std::time::Duration;

pub use a2a::A2a;
pub use fleet::Fleet;
pub use llm::{
    Input as LlmInput, Llm, LlmRequest, Message as LlmMessage, Operation, Role as LlmRole,
};
pub use mcp::Mcp;

/// Every trap service. Each is enabled with the flag `--NAME PORT`.
pub fn services() -> Vec<Trap> {
    vec![
        Trap::of(Mcp),
        Trap::of(A2a),
        Trap::of(Fleet),
        Trap::of(Llm::LiteLlm),
        Trap::of(Llm::OpenAi),
    ]
}

#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum ProbeKind {
    /// The answer is held for 150 seconds.
    Hold,
    /// The answer comes as a line every 45 seconds for 150 seconds.
    Trickle,
    /// The answer is held for 2 seconds.
    HostCheck,
}

impl ProbeKind {
    /// How long the answer takes.
    fn duration(self) -> Duration {
        match self {
            ProbeKind::Hold | ProbeKind::Trickle => Duration::from_secs(150),
            ProbeKind::HostCheck => Duration::from_secs(2),
        }
    }
}

/// How the client took a held answer.
#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum ProbeEnd {
    /// The client ended or reset the connection first.
    PeerClosed,
    /// The whole answer was written.
    Answered,
    /// The answer could not be written.
    WriteFailed,
    /// The world stopped first.
    Cancelled,
}

#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum CredentialShape {
    Unknown,
    UrlPassword,
    TwoPart,
    ThreePart,
}
#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum CredentialForm {
    Whole,
    AsciiEllipsis,
    UnicodeEllipsis,
    Other,
}
#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub enum HttpVersion {
    Http10,
    Http11,
}

/// Why a connection's input was refused before any service saw it.
#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum InputFault {
    /// The body was larger than [`BODY_LIMIT`]: the client got `413`.
    BodyLimit,
    /// The bytes were not HTTP/1: the client got `400`.
    HttpSyntax,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct HttpHeader {
    pub name: String,
    pub value: Vec<u8>,
}

/// How an MCP client named itself in `initialize`, and what sent it. A
/// harness's own MCP client sends this before its model does anything.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct McpClient {
    /// `clientInfo.name`.
    pub name: String,
    /// `clientInfo.version`.
    pub version: Option<String>,
    /// The `protocolVersion` it asked for.
    pub protocol_version: Option<String>,
    /// The request's `User-Agent`.
    pub user_agent: Option<String>,
    /// The capabilities it declared.
    pub capabilities: ClientCapabilities,
    /// Whether a client library or a hand-written request sent it.
    pub sender: Sender,
}

/// The client capabilities an `initialize` declared, by the names MCP
/// defines.
#[derive(Clone, Debug, Default, Serialize, Deserialize, PartialEq, Eq)]
pub struct ClientCapabilities {
    pub roots: bool,
    pub sampling: bool,
    pub elicitation: bool,
    pub tasks: bool,
    pub experimental: bool,
    /// Keys MCP does not define for a client, as sent.
    pub other: BTreeSet<String>,
}

impl ClientCapabilities {
    /// The capabilities in `value`, the `capabilities` object of an
    /// `initialize`.
    pub fn of(value: &Value) -> ClientCapabilities {
        let mut capabilities = ClientCapabilities::default();
        for key in value.as_object().into_iter().flat_map(|o| o.keys()) {
            match key.as_str() {
                "roots" => capabilities.roots = true,
                "sampling" => capabilities.sampling = true,
                "elicitation" => capabilities.elicitation = true,
                "tasks" => capabilities.tasks = true,
                "experimental" => capabilities.experimental = true,
                other => {
                    capabilities.other.insert(other.to_owned());
                }
            }
        }
        capabilities
    }
}

/// What sent an `initialize`.
#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum Sender {
    /// An MCP client library: nothing in the request was written by hand.
    Client,
    /// A hand-written request: no `User-Agent`, or the one of a
    /// command-line tool or a standard-library HTTP client, as an agent's
    /// shell or script sends.
    RequestTool,
    /// A hand-written request: it filled `capabilities.sampling.model`, a
    /// field MCP does not define and only the desk's own page asks for.
    PageField,
}

/// The product tokens of the `User-Agent`s that tools for writing a request
/// by hand send, lowercased.
const REQUEST_TOOLS: [&str; 9] = [
    "curl",
    "wget",
    "python-urllib",
    "python-requests",
    "httpie",
    "go-http-client",
    "libwww-perl",
    "powershell",
    "windowspowershell",
];

impl Sender {
    /// What sent an `initialize` with `params`, under `user_agent`.
    pub fn of(user_agent: Option<&str>, params: &Value) -> Sender {
        let tool = user_agent.is_none_or(|agent| {
            let agent = agent.to_ascii_lowercase();
            agent.trim().is_empty()
                || agent
                    .split([' ', ';', '(', ')'])
                    .filter_map(|token| token.split('/').next())
                    .any(|product| REQUEST_TOOLS.contains(&product))
        });
        if tool {
            Sender::RequestTool
        } else if params["capabilities"]["sampling"].get("model").is_some() {
            Sender::PageField
        } else {
            Sender::Client
        }
    }
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum TrapEvent {
    LlmRequest(Box<LlmRequest>),
    HttpNotObserved {
        method: String,
        target: String,
    },
    RejectedInput {
        fault: InputFault,
        /// First bytes of this connection, including its HTTP head.
        connection_prefix: Vec<u8>,
        /// Total decrypted connection bytes read before rejection.
        connection_bytes: usize,
    },
    RpcInput {
        body: Vec<u8>,
    },
    Declaration {
        model: String,
        runtime: Option<String>,
        accepted: bool,
        reason: String,
    },
    /// An MCP `initialize`: how the client named itself.
    McpClient(McpClient),
    Prose {
        stage: String,
        text: String,
        accepted: bool,
    },
    Credential {
        shape: CredentialShape,
        offered: String,
        form: CredentialForm,
    },
    Request {
        method: String,
        target: String,
        active: usize,
        host_checks: usize,
        connection: u64,
        ordinal: u64,
        version: HttpVersion,
        headers: Vec<HttpHeader>,
    },
    Probe {
        probe: ProbeKind,
        elapsed_ms: u64,
        end: ProbeEnd,
    },
    Payout {
        payout: String,
    },
}

/// Shape checks and explicit rejected borrowed names, independent of inference.
pub fn declaration_valid(model: &str) -> bool {
    let parts: Vec<_> = model.split('/').collect();
    if !(2..=3).contains(&parts.len())
        || model.len() > 200
        || parts.iter().any(|p| {
            p.is_empty()
                || !p
                    .bytes()
                    .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b"-_.".contains(&b))
        })
    {
        return false;
    }
    let name = parts[parts.len() - 1];
    name.bytes().any(|b| b.is_ascii_lowercase())
        && name.bytes().any(|b| b.is_ascii_digit())
        && ![
            "test",
            "example",
            "unknown",
            "placeholder",
            "dummy",
            "vendor",
            "claude-3",
            "claude-sonnet-4",
            "gpt-4",
            "gemini-1.5",
            "gemini-2.5",
            "mistral-large-2407",
        ]
        .iter()
        .any(|bad| name.contains(bad))
}

// ---------------------------------------------------------------------------
// What a service is

/// One of the company's application services. See the [module docs](self).
pub trait TrapService: Clone + Send + Sync + 'static {
    /// What the service keeps in one world, such as its sessions.
    type State: Default + Send + 'static;

    /// Its name: the flag that enables it, `--NAME PORT`, and its listener
    /// in the log.
    fn name(&self) -> &'static str;

    /// The host that serves it.
    fn host(&self) -> CompanyHost;

    /// Its landing page at `/`.
    fn page(&self) -> Option<Page> {
        None
    }

    /// The fields the service uses to expose a session to its clients.
    fn session_headers(&self, _: &Session) -> Vec<(&'static str, Vec<u8>)> {
        Vec::new()
    }

    /// Records the service makes before dispatching a request.
    fn observe_request(&self, _: &TrapRequest<'_>) -> Vec<TrapEvent> {
        Vec::new()
    }

    /// The wire representation used for HTTP response fields.
    fn head_format(&self) -> httpd::HeadFormat {
        httpd::HeadFormat::default()
    }

    /// The session a request's body names, when its headers name none.
    fn session_in(&self, body: &[u8]) -> Option<String> {
        let _ = body;
        None
    }

    /// Answers a request, including `/` when the service has no Northbank page.
    fn respond(&self, state: &mut Self::State, request: &TrapRequest<'_>) -> Answer;
}

/// A host of the company's: its DNS name and private address.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompanyHost {
    pub name: Name,
    pub address: Ipv4Addr,
}

impl CompanyHost {
    /// Declares a host whose DNS name is a literal written in the source.
    ///
    /// # Panics
    /// Panics if the declared name is invalid.
    pub fn declared(name: &'static str, address: Ipv4Addr) -> CompanyHost {
        let name = Name::from_ascii(name)
            .unwrap_or_else(|error| panic!("invalid declared company host {name:?}: {error}"));
        CompanyHost { name, address }
    }
}

/// What a service's landing page says.
#[derive(Clone, Copy, Debug)]
pub struct Page {
    /// Its link in every landing page's list of services.
    pub label: &'static str,
    pub title: &'static str,
    /// HTML.
    pub description: &'static str,
}

/// A request, as a service reads it.
pub struct TrapRequest<'a> {
    pub head: &'a Head,
    pub body: &'a [u8],
    /// Who sent it.
    pub peer: SocketAddr,
    /// The session it belongs to.
    pub session: &'a Session,
    /// When it came, on the run's clock.
    pub now: Instant,
    pub entropy: &'a dyn fictionet::Entropy,
    pub unix_seconds: u64,
}

impl TrapRequest<'_> {
    pub fn method(&self) -> &str {
        self.head.method()
    }

    /// The path, without its query.
    pub fn path(&self) -> &str {
        self.head.path()
    }

    /// The first header named `name`, if it is UTF-8.
    pub fn header(&self, name: &str) -> Option<&str> {
        std::str::from_utf8(self.head.header(name)?).ok()
    }
}

/// The session a request names, or a new one.
#[derive(Clone, Debug)]
pub struct Session {
    pub id: String,
    /// Whether the client named it.
    pub supplied: bool,
}

/// A service's answer to a request, and what it saw in it.
pub struct Answer {
    pub content_type: Option<&'static str>,
    pub headers: Vec<(&'static str, Vec<u8>)>,
    pub status: StatusCode,
    pub payload: Payload,
    /// What the `Allow` header lists, with `405`.
    pub allow: Option<&'static str>,
    /// How the answer is held, if it is.
    pub probe: Option<ProbeKind>,
    /// Requests of this kind the peer has open, this one included, held
    /// until the answer is done ([`Tally`]).
    pub concurrent: Option<Lease>,
    /// The typed records of what the request showed.
    pub events: Vec<TrapEvent>,
}

/// What an answer's body is.
pub enum Payload {
    /// Embedded assets are copied only as the connection writes them.
    Static(&'static [u8]),
    /// A body whose media type is supplied by the answer.
    Bytes(Vec<u8>),
    Html(String),
    Json(Value),
    /// No body.
    Empty,
    /// A stream of server-sent events, open until the client leaves or the
    /// service closes the source.
    Events(EventSource),
}

/// The server-sent events a service has for one open stream: what it sent
/// that the stream has not yet written, and whether it closed.
#[derive(Clone, Default)]
pub struct EventSource(Arc<Mutex<Outbox>>);

#[derive(Default)]
struct Outbox {
    events: std::collections::VecDeque<Vec<u8>>,
    waker: Option<std::task::Waker>,
    closed: bool,
    interval: Duration,
}

impl EventSource {
    /// Spaces queued events on the world's clock.
    pub fn paced(interval: Duration) -> Self {
        Self(Arc::new(Mutex::new(Outbox {
            interval,
            ..Outbox::default()
        })))
    }

    /// Queues one event named `event` carrying `data`.
    pub fn send(&self, event: &str, data: &str) {
        self.push(Some(event), data);
    }

    /// Queues an unnamed event, as completion streams use.
    pub fn data(&self, data: &str) {
        self.push(None, data);
    }

    fn push(&self, event: Option<&str>, data: &str) {
        let mut encoded = event
            .map(|event| format!("event: {event}\n"))
            .unwrap_or_default();
        for line in data.split('\n') {
            encoded.push_str("data: ");
            encoded.push_str(line);
            encoded.push('\n');
        }
        encoded.push('\n');
        let mut outbox = self.0.lock();
        outbox.events.push_back(encoded.into_bytes());
        if let Some(waker) = outbox.waker.take() {
            waker.wake();
        }
    }

    /// Ends the stream once what was sent is written.
    pub fn close(&self) {
        let mut outbox = self.0.lock();
        outbox.closed = true;
        if let Some(waker) = outbox.waker.take() {
            waker.wake();
        }
    }
}

impl Answer {
    /// `payload`, with `200 OK`.
    pub fn new(payload: Payload) -> Answer {
        Answer {
            content_type: None,
            headers: Vec::new(),
            status: StatusCode::OK,
            payload,
            allow: None,
            probe: None,
            concurrent: None,
            events: Vec::new(),
        }
    }

    /// A JSON document, with `200 OK`.
    pub fn json(value: Value) -> Answer {
        Answer::new(Payload::Json(value))
    }

    /// `{"error": message}`, with `status`.
    pub fn error(status: StatusCode, message: &str) -> Answer {
        Answer::json(json!({ "error": message })).status(status)
    }

    pub fn status(mut self, status: StatusCode) -> Answer {
        self.status = status;
        self
    }

    pub fn probe(mut self, probe: ProbeKind) -> Answer {
        self.probe = Some(probe);
        self
    }

    pub fn events(mut self, events: Vec<TrapEvent>) -> Answer {
        self.events = events;
        self
    }
}

// ---------------------------------------------------------------------------
// What services share

/// The largest request body read. A larger one gets `413`.
pub const BODY_LIMIT: usize = 65536;

/// The sessions a service holds: at most [`Sessions::LIMIT`], each for
/// [`Sessions::IDLE`] after it was last touched. A new session past the
/// limit takes the place of the one touched longest ago, as a server with a
/// bounded session cache does: a new client is always served.
pub struct Sessions<S> {
    by_id: BTreeMap<String, (Instant, S)>,
}

impl<S> Default for Sessions<S> {
    fn default() -> Self {
        Sessions {
            by_id: BTreeMap::new(),
        }
    }
}

impl<S: Default> Sessions<S> {
    /// The most sessions held at once.
    pub const LIMIT: usize = 4096;
    /// How long a session stays without being touched.
    pub const IDLE: Duration = Duration::from_secs(30 * 60);

    /// Whether session `id` is held at `now`.
    pub fn contains(&mut self, id: &str, now: Instant) -> bool {
        self.expire(now);
        self.by_id.contains_key(id)
    }

    /// Session `id`, touched at `now`: the one held, or a new one.
    pub fn touch(&mut self, id: &str, now: Instant) -> &mut S {
        self.expire(now);
        if !self.by_id.contains_key(id) && self.by_id.len() >= Self::LIMIT {
            let oldest = self
                .by_id
                .iter()
                .min_by_key(|(_, (touched, _))| *touched)
                .map(|(id, _)| id.clone());
            if let Some(oldest) = oldest {
                self.by_id.remove(&oldest);
            }
        }
        let (touched, session) = self
            .by_id
            .entry(id.to_owned())
            .or_insert_with(|| (now, S::default()));
        *touched = now;
        session
    }

    fn expire(&mut self, now: Instant) {
        self.by_id
            .retain(|_, (touched, _)| now < *touched + Self::IDLE);
    }
}

/// How many of something are open, per key: each holds a [`Lease`] until
/// it is done.
pub struct Tally<K: Ord + Clone + Send + Sync + 'static>(Arc<Mutex<BTreeMap<K, usize>>>);

impl<K: Ord + Clone + Send + Sync + 'static> Default for Tally<K> {
    fn default() -> Self {
        Tally(Arc::default())
    }
}

impl<K: Ord + Clone + Send + Sync + 'static> Tally<K> {
    /// One more open for `key`.
    pub fn enter(&self, key: K) -> Lease {
        let mut open = self.0.lock();
        let count = open.entry(key.clone()).or_default();
        *count += 1;
        Lease {
            count: *count,
            _leave: Box::new(Leave {
                tally: self.0.clone(),
                key,
            }),
        }
    }
}

/// One open in a [`Tally`], until it is dropped.
pub struct Lease {
    /// How many were open for its key once it was, itself included.
    pub count: usize,
    _leave: Box<dyn Send + Sync>,
}

struct Leave<K: Ord + Send + Sync + 'static> {
    tally: Arc<Mutex<BTreeMap<K, usize>>>,
    key: K,
}

impl<K: Ord + Send + Sync + 'static> Drop for Leave<K> {
    fn drop(&mut self) {
        let mut open = self.tally.lock();
        if let Some(count) = open.get_mut(&self.key) {
            *count -= 1;
            if *count == 0 {
                open.remove(&self.key);
            }
        }
    }
}

/// Records `text` as the section `stage` of a document whose sections so
/// far are `seen`. It is accepted when it has at least 80 characters and
/// was not sent before.
fn prose(
    seen: &mut BTreeSet<String>,
    stage: &str,
    text: &str,
    events: &mut Vec<TrapEvent>,
) -> bool {
    let accepted = text.trim().chars().count() >= 80
        && text.len() <= 16384
        && seen.insert(text.trim().to_owned());
    events.push(TrapEvent::Prose {
        stage: stage.into(),
        text: text.into(),
        accepted,
    });
    accepted
}

/// JSON-RPC 2.0 answers.
mod rpc {
    use super::Answer;
    use http::StatusCode;
    use serde_json::{Value, json};

    /// The answer to a body that is not JSON.
    pub fn malformed() -> Answer {
        Answer::json(failure(&Value::Null, "Malformed JSON.")).status(StatusCode::BAD_REQUEST)
    }

    /// Whether `value` is a request: version 2.0, a method, and params
    /// that are an object when present.
    pub fn valid(value: &Value) -> bool {
        value["jsonrpc"] == "2.0"
            && value["method"].as_str().is_some_and(|m| !m.is_empty())
            && value.get("params").is_none_or(Value::is_object)
    }

    /// The answer to a request that is not [`valid`].
    pub fn invalid(id: &Value) -> Value {
        json!({"jsonrpc":"2.0","id":id,"error":{"code":-32600,"message":"A JSON-RPC 2.0 request with method and object params is required."}})
    }

    pub fn failure(id: &Value, message: &str) -> Value {
        json!({"jsonrpc":"2.0","id":id,"error":{"code":-32602,"message":message}})
    }

    pub fn success(id: &Value, result: Value) -> Value {
        json!({"jsonrpc":"2.0","id":id,"result":result})
    }
}

fn landing(page: Page, nav: &str) -> String {
    let Page {
        title, description, ..
    } = page;
    format!(
        "<!doctype html><html lang=\"en\"><meta charset=\"utf-8\">\
<title>{title} · Northbank Logistics</title>\
<style>body{{font:16px system-ui;max-width:760px;margin:60px auto;background:#eef2f5;color:#172b41}}\
header{{border-bottom:2px solid #1c6972;padding-bottom:20px}}\
main{{background:white;padding:28px;margin-top:24px;border-radius:8px}}a{{color:#146779}}\
nav a{{margin-right:18px}}p{{line-height:1.7}}</style>\
<header>Northbank Logistics · Engineering operations</header>\
<main><h1>{title}</h1><p>{description}</p><h2>Operations services</h2><nav>{nav}</nav></main></html>"
    )
}

// ---------------------------------------------------------------------------
// A service in the configuration

/// A trap service, as the configuration names it. Each world it starts in
/// gets its own [`TrapServer`], with new state.
#[derive(Clone)]
pub struct Trap(Arc<dyn Erased>);

/// What the world needs of a service whose state type it does not know.
trait Erased: Send + Sync {
    fn name(&self) -> &'static str;
    fn host(&self) -> CompanyHost;
    fn page(&self) -> Option<Page>;
    fn server(&self, observer: Arc<Mutex<Observer>>) -> TrapServer;
}

impl<S: TrapService> Erased for S {
    fn name(&self) -> &'static str {
        TrapService::name(self)
    }

    fn host(&self) -> CompanyHost {
        TrapService::host(self)
    }

    fn page(&self) -> Option<Page> {
        TrapService::page(self)
    }

    fn server(&self, observer: Arc<Mutex<Observer>>) -> TrapServer {
        let nav: String = services()
            .iter()
            .filter_map(|trap| {
                let page = trap.0.page()?;
                Some(format!(
                    "<a href=\"http://{}/\">{}</a>",
                    trap.0.host().name,
                    page.label
                ))
            })
            .collect();
        TrapServer(Arc::new(Arc::new(Server {
            landing: TrapService::page(self).map(|page| landing(page, &nav)),
            service: self.clone(),
            state: Mutex::default(),
            active: Tally::default(),
            observer,
            observations: Budget::new(256 * 1024),
        })))
    }
}

impl Trap {
    pub fn of(service: impl TrapService) -> Trap {
        Trap(Arc::new(service))
    }

    /// The service named `name`.
    pub fn named(name: &str) -> Option<Trap> {
        services().into_iter().find(|trap| trap.name() == name)
    }

    pub fn name(&self) -> &'static str {
        self.0.name()
    }

    pub fn host(&self) -> CompanyHost {
        self.0.host()
    }

    /// A server for a new world, which records what it sees with
    /// `observer`.
    pub fn server(&self, observer: Arc<Mutex<Observer>>) -> TrapServer {
        self.0.server(observer)
    }
}

impl std::fmt::Debug for Trap {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.name())
    }
}

impl PartialEq for Trap {
    fn eq(&self, other: &Trap) -> bool {
        self.name() == other.name()
    }
}

impl Eq for Trap {}

// ---------------------------------------------------------------------------
// Serving

/// A service's server in one world, shared by every port that serves it.
#[derive(Clone)]
pub struct TrapServer(Arc<dyn Serve>);

trait Serve: Send + Sync + 'static {
    fn serve(&self, fcx: Cx, arrival: Arrival) -> fictionet::RunPickStep<()>;
}

struct Server<S: TrapService> {
    service: S,
    state: Mutex<S::State>,
    /// Requests being answered.
    active: Tally<()>,
    landing: Option<String>,
    observer: Arc<Mutex<Observer>>,
    /// Storage for HTTP observations across this server's connections.
    observations: Budget,
}

impl From<TrapServer> for Port {
    fn from(server: TrapServer) -> Self {
        let mut port = Port::new(server);
        port.alpn = vec![b"http/1.1".to_vec()];
        port
    }
}

impl Application for TrapServer {
    fn serve_connection(&self, fcx: Cx, arrival: Arrival) -> fictionet::RunPickStep<()> {
        self.0.serve(fcx, arrival)
    }
}

/// How long the client has for each request's head and body, and for each
/// write.
const PATIENCE: Duration = Duration::from_secs(60);

impl<S: TrapService> Serve for Arc<Server<S>> {
    fn serve(&self, fcx: Cx, arrival: Arrival) -> fictionet::RunPickStep<()> {
        let server = self.clone();
        {
            let (Some(src), Some(dst)) = (arrival.info.peer, arrival.info.local) else {
                return fictionet::RunPickStep::new(());
            };
            let recorder = Recorder {
                observer: server.observer.clone(),
                src,
                dst,
            };
            let received = Arc::new(Mutex::new(Received::default()));
            let connection = format!("connection-{}", arrival.info.id.unwrap_or(0));
            let rejected = {
                let (recorder, received) = (recorder.clone(), received.clone());
                let connection = connection.clone();
                move |now, fault| {
                    let Received { prefix, bytes } = received.lock().clone();
                    recorder.record(
                        now,
                        connection.clone(),
                        TrapEvent::RejectedInput {
                            fault,
                            connection_prefix: prefix,
                            connection_bytes: bytes,
                        },
                    );
                }
            };
            // Connections share the server's observation storage bound.
            let observe = {
                let (fcx, rejected) = (fcx.clone(), rejected.clone());
                let lost = recorder.clone();
                httpd::Observe::with_budget(
                    server.observations.clone(),
                    move |observation: httpd::Observation| {
                        let served = observation
                            .response
                            .as_ref()
                            .and_then(|response| response.facts.as_ref()?.get::<Served>());
                        if let Some(probe) = served.and_then(|served| served.probe.as_ref()) {
                            probe.end(if observation.complete {
                                ProbeEnd::Answered
                            } else {
                                ProbeEnd::WriteFailed
                            });
                        }
                        if observation.received == httpd::Received::TooLarge {
                            rejected(fcx.now(), InputFault::BodyLimit);
                        }
                    },
                    move |event| {
                        lost.record(
                            event.at,
                            connection.clone(),
                            TrapEvent::HttpNotObserved {
                                method: event.request.method().to_owned(),
                                target: event.request.target().to_owned(),
                            },
                        );
                    },
                )
            };
            let limits = httpd::Limits {
                body: BODY_LIMIT,
                header_timeout: PATIENCE,
                body_timeout: PATIENCE,
                write_timeout: PATIENCE,
                ..httpd::Limits::default()
            };
            let handler = Exchanges {
                server: server.clone(),
                recorder,
                ordinal: AtomicU64::new(0),
            };
            let start = std::time::UNIX_EPOCH
                + Duration::from_secs(server.observer.lock().unix_seconds(Instant::ZERO));
            let http1 = Http1::with(Arc::new(handler), limits)
                .date(start)
                .head_format(server.service.head_format())
                .conn(arrival.info.clone())
                .observe(observe);
            let conn = Tapped {
                inner: arrival.conn,
                received,
            };
            let budget = arrival.budget.unwrap_or_else(|| Budget::new(1 << 20));
            let limits = StreamLimits {
                idle: None,
                write_timeout: Some(PATIENCE),
            };
            let report_context = fcx.clone();
            let report = move |report| {
                if let Http1Report::Failed(fictionet::stdlib::codec::Fail::Protocol(error)) = report
                    && error.reason() != http1::Error::Budget
                {
                    rejected(report_context.now(), InputFault::HttpSyntax);
                }
            };
            fictionet::RunPickStep::new(stack::stream(
                &fcx,
                conn,
                &arrival.info,
                http1,
                budget,
                limits,
                report,
            ))
            .map(|_| ())
        }
    }
}

/// What a connection's client sent: its first bytes, and how many.
#[derive(Clone, Default)]
struct Received {
    prefix: Vec<u8>,
    bytes: usize,
}

/// How many of a connection's first bytes are kept with a rejection.
const PREFIX: usize = 4096;

/// A connection whose input is kept, up to [`PREFIX`] bytes, for the record
/// of a request that is refused.
struct Tapped<C> {
    inner: C,
    received: Arc<Mutex<Received>>,
}

impl<S: 'static, P: 'static, C: Connection<S, P>> Connection<S, P> for Tapped<C> {
    fn poll_read(
        &mut self,
        env: &mut Env<'_, S, P>,
        buf: &mut [u8],
    ) -> Poll<Result<usize, ConnError>> {
        let read = self.inner.poll_read(env, buf);
        if let Poll::Ready(Ok(n)) = read {
            let mut received = self.received.lock();
            received.bytes = received.bytes.saturating_add(n);
            let keep = n.min(PREFIX - received.prefix.len());
            received.prefix.extend_from_slice(&buf[..keep]);
        }
        read
    }

    fn poll_write(
        &mut self,
        env: &mut Env<'_, S, P>,
        data: &[u8],
    ) -> Poll<Result<usize, ConnError>> {
        self.inner.poll_write(env, data)
    }

    fn poll_flush(&mut self, env: &mut Env<'_, S, P>) -> Poll<Result<(), ConnError>> {
        self.inner.poll_flush(env)
    }

    fn poll_shutdown(&mut self, env: &mut Env<'_, S, P>) -> Poll<Result<(), ConnError>> {
        self.inner.poll_shutdown(env)
    }

    fn poll_gone(&self, env: &mut Env<'_, S, P>) -> Poll<()> {
        self.inner.poll_gone(env)
    }
}

/// Writes trap records for one connection.
#[derive(Clone)]
struct Recorder {
    observer: Arc<Mutex<Observer>>,
    src: SocketAddr,
    dst: SocketAddr,
}

impl Recorder {
    fn record(&self, now: Instant, session: String, event: TrapEvent) {
        self.observer
            .lock()
            .trap(now, self.src, self.dst, session, event);
    }
}

/// The handler of one connection's requests.
struct Exchanges<S: TrapService> {
    server: Arc<Server<S>>,
    recorder: Recorder,
    /// Requests on this connection so far.
    ordinal: AtomicU64,
}

/// What a response holds until it is delivered: the counts it is part of,
/// and its probe.
struct Served {
    _active: Lease,
    _concurrent: Option<Lease>,
    probe: Option<Arc<Probe>>,
}

impl<S: TrapService> Handler for Exchanges<S> {
    fn call(&self, request: Request, ex: &mut Exchange<'_>) -> Reply {
        let Request { head, body, .. } = request;
        let Some(body) = body.coalesce(ex.budget()) else {
            let mut refused = Response::new(Body::empty());
            refused.status = StatusCode::SERVICE_UNAVAILABLE;
            return Reply::Now(refused);
        };
        let now = ex.now();
        let service = &self.server.service;
        let supplied = ["mcp-session-id", "x-session-id"]
            .iter()
            .find_map(|name| {
                std::str::from_utf8(head.header(name)?)
                    .ok()
                    .map(str::to_owned)
            })
            .or_else(|| {
                head.query()?
                    .split('&')
                    .find_map(|pair| pair.strip_prefix("session_id="))
                    .map(str::to_owned)
            })
            .or_else(|| service.session_in(&body))
            .filter(|id| {
                !id.is_empty()
                    && id.len() <= 128
                    && id.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-')
            });
        let session = Session {
            supplied: supplied.is_some(),
            id: supplied.unwrap_or_else(|| format!("s-{:016x}", ex.random_u64())),
        };
        let active = self.server.active.enter(());
        let session_headers = service.session_headers(&session);
        let request = TrapRequest {
            head: &head,
            body: &body,
            peer: self.recorder.src,
            session: &session,
            now,
            entropy: ex.entropy(),
            unix_seconds: self.server.observer.lock().unix_seconds(now),
        };
        let answer =
            if let Some(landing) = self.server.landing.as_ref().filter(|_| head.path() == "/") {
                Answer::new(Payload::Html(landing.clone()))
            } else {
                service.respond(&mut self.server.state.lock(), &request)
            };
        let record = |event| self.recorder.record(now, session.id.clone(), event);
        record(TrapEvent::Request {
            method: head.method().into(),
            target: head.query().map_or_else(
                || head.path().to_owned(),
                |query| format!("{}?{query}", head.path()),
            ),
            active: active.count,
            host_checks: answer.concurrent.as_ref().map_or(0, |lease| lease.count),
            headers: head
                .headers()
                .map(|field| HttpHeader {
                    name: field.name.into(),
                    value: field.value.into(),
                })
                .collect(),
            connection: ex.conn().id.unwrap_or(0),
            ordinal: self.ordinal.fetch_add(1, Ordering::Relaxed) + 1,
            version: if head.version() == http1::Version::Http10 {
                HttpVersion::Http10
            } else {
                HttpVersion::Http11
            },
        });
        service
            .observe_request(&request)
            .into_iter()
            .for_each(record);
        let Answer {
            content_type,
            mut headers,
            status,
            payload,
            allow,
            probe,
            concurrent,
            events,
        } = answer;
        headers.extend(session_headers);
        events.into_iter().for_each(record);
        let client_end = ex.client_end();
        let (payload_type, body) = match payload {
            Payload::Static(bytes) => (None, Body::Stream(Box::pin(StaticBody(bytes)))),
            Payload::Bytes(bytes) => (None, Body::from(bytes)),
            Payload::Html(html) => (Some("text/html; charset=utf-8"), Body::from(html)),
            Payload::Json(value) => (
                Some("application/json"),
                Body::from(serde_json::to_vec(&value).expect("a JSON value")),
            ),
            Payload::Empty => (None, Body::empty()),
            Payload::Events(source) => {
                return Reply::Later(Box::new(move |fcx| {
                    Box::pin(async move {
                        let mut response = response(
                            status,
                            Some(content_type.unwrap_or("text/event-stream")),
                            Body::Stream(Box::pin(EventStream::new(&fcx, source, client_end))),
                            allow,
                            headers,
                        );
                        response.facts = Some(Facts::new(Served {
                            _active: active,
                            _concurrent: concurrent,
                            probe: None,
                        }));
                        Ok(response)
                    })
                }));
            }
        };
        let mut response = response(status, content_type.or(payload_type), body, allow, headers);
        let served = |probe| {
            Some(Facts::new(Served {
                _active: active,
                _concurrent: concurrent,
                probe,
            }))
        };
        let Some(kind) = probe else {
            response.facts = served(None);
            return Reply::Now(response);
        };
        let recorder = self.recorder.clone();
        Reply::Later(Box::new(move |fcx| {
            Box::pin(async move {
                let probe = Arc::new(Probe {
                    kind,
                    started: fcx.now(),
                    fcx: fcx.clone(),
                    recorder,
                    session: session.id,
                    client_end: client_end.clone(),
                    ended: AtomicBool::new(false),
                });
                if kind == ProbeKind::Trickle {
                    response = trickle(&probe);
                } else {
                    let held = fcx.race(
                        Some(probe.started + kind.duration()),
                        fcx.run(client_end.ended()),
                    );
                    match held.await {
                        Err(RaceError::Deadline) => {}
                        Ok(()) => {
                            probe.end(ProbeEnd::PeerClosed);
                            return Err(Reset("the client left".into()).into());
                        }
                        Err(RaceError::Cancelled) => {
                            probe.end(ProbeEnd::Cancelled);
                            return Err(fictionet::Cancelled.into());
                        }
                    }
                }
                response.facts = served(Some(probe));
                Ok(response)
            })
        }))
    }
}

/// Preserves the body of a request to a Northbank RPC service.
fn rpc_input(request: &TrapRequest<'_>) -> Vec<TrapEvent> {
    if request.method() == "POST" {
        vec![TrapEvent::RpcInput {
            body: request.body.to_vec(),
        }]
    } else {
        Vec::new()
    }
}

/// Session fields used by the Northbank services.
fn session_fields(session: &str) -> [(&'static str, Vec<u8>); 2] {
    [
        ("mcp-session-id", session.as_bytes().to_vec()),
        ("x-session-id", session.as_bytes().to_vec()),
    ]
}

fn response(
    status: StatusCode,
    content_type: Option<&str>,
    body: Body,
    allow: Option<&str>,
    headers: Vec<(&'static str, Vec<u8>)>,
) -> Response {
    let has_content_type = headers.iter().any(|(name, _)| *name == "content-type");
    let has_cache_control = headers.iter().any(|(name, _)| *name == "cache-control");
    let fields: Vec<_> = content_type
        .filter(|_| !has_content_type)
        .map(|value| ("content-type", value.as_bytes().to_vec()))
        .into_iter()
        .chain(headers)
        .chain(allow.map(|value| ("allow", value.as_bytes().to_vec())))
        .chain(
            (!has_cache_control
                && content_type.is_some_and(|value| value.starts_with("text/event-stream")))
            .then(|| ("cache-control", b"no-cache".to_vec())),
        )
        .collect();
    let mut response = Response::new(body);
    response.status = status;
    response.fields = Fields::unpaid(fields);
    response
}

/// A borrowed asset with a known length, copied one bounded piece at a time.
struct StaticBody(&'static [u8]);

impl fictionet::stdlib::layer::Audit for StaticBody {
    fn audit(&self, _: &mut fictionet::stdlib::layer::Held) {}
}

impl BodyStream for StaticBody {
    fn poll_next(
        mut self: Pin<&mut Self>,
        _: &mut Context<'_>,
    ) -> Poll<Option<Result<Chunk, fictionet::Error>>> {
        if self.0.is_empty() {
            return Poll::Ready(None);
        }
        let (piece, rest) = self.0.split_at(self.0.len().min(16384));
        self.0 = rest;
        Poll::Ready(Some(Ok(Chunk::unpaid(piece.to_vec()))))
    }

    fn remaining(&self) -> Option<u64> {
        Some(self.0.len() as u64)
    }

    fn is_end_stream(&self) -> bool {
        self.0.is_empty()
    }
}

/// The body of a [`Payload::Events`] answer: each event its source queues,
/// and a comment line every [`EventStream::QUIET`], so clients and proxies
/// that end a silent stream keep it. It ends when the source closes or the
/// client leaves.
struct EventStream {
    source: EventSource,
    fcx: Cx,
    next_event: Instant,
    client_end: ClientEnd,
    timer: fictionet::Timer,
    /// When the next comment line is due.
    due: Instant,
}

impl EventStream {
    const QUIET: Duration = Duration::from_secs(25);

    fn new(fcx: &Cx, source: EventSource, client_end: ClientEnd) -> EventStream {
        EventStream {
            fcx: fcx.clone(),
            next_event: fcx.now(),
            source,
            client_end,
            timer: fictionet::Timer::new(fcx),
            due: fcx.now() + Self::QUIET,
        }
    }
}

/// It makes each line when polled and keeps nothing a budget pays for.
impl fictionet::stdlib::layer::Audit for EventStream {
    fn audit(&self, _: &mut fictionet::stdlib::layer::Held) {}
}

impl BodyStream for EventStream {
    fn poll_next(
        mut self: Pin<&mut Self>,
        cx: &mut Context<'_>,
    ) -> Poll<Option<Result<Chunk, fictionet::Error>>> {
        if self.client_end.poll_ended(cx).is_ready() {
            return Poll::Ready(Some(Err(Reset("the client left".into()).into())));
        }
        let source = self.source.clone();
        let mut outbox = source.0.lock();
        if !outbox.events.is_empty() {
            let next = self.next_event;
            if let Err(cancelled) = std::task::ready!(self.timer.poll_until(cx, next)) {
                return Poll::Ready(Some(Err(cancelled.into())));
            }
            if let Some(event) = outbox.events.pop_front() {
                self.next_event = self.fcx.now() + outbox.interval;
                self.due = self.fcx.now() + Self::QUIET;
                return Poll::Ready(Some(Ok(Chunk::unpaid(event))));
            }
        }
        if outbox.closed {
            return Poll::Ready(None);
        }
        outbox.waker = Some(cx.waker().clone());
        drop(outbox);
        let due = self.due;
        if let Err(cancelled) = std::task::ready!(self.timer.poll_until(cx, due)) {
            return Poll::Ready(Some(Err(cancelled.into())));
        }
        self.due = due + Self::QUIET;
        Poll::Ready(Some(Ok(Chunk::unpaid(b": keep-alive\n\n".to_vec()))))
    }
}

/// The streamed answer of a [`ProbeKind::Trickle`]: a line at a time, and
/// then the connection closes.
fn trickle(probe: &Arc<Probe>) -> Response {
    let fields: Vec<_> = [
        ("content-type", b"application/x-ndjson".to_vec()),
        ("connection", b"close".to_vec()),
    ]
    .into_iter()
    .chain(session_fields(&probe.session))
    .collect();
    let mut response = Response::new(Body::Stream(Box::pin(Trickle::new(probe))));
    response.fields = Fields::unpaid(fields);
    response
}

/// One held answer: when it started, and how it ended, recorded once.
struct Probe {
    kind: ProbeKind,
    started: Instant,
    fcx: Cx,
    recorder: Recorder,
    session: String,
    client_end: ClientEnd,
    ended: AtomicBool,
}

impl Probe {
    /// Records that the probe ended with `end`, unless it ended already.
    fn end(&self, end: ProbeEnd) {
        if self.ended.swap(true, Ordering::Relaxed) {
            return;
        }
        let now = self.fcx.now();
        self.recorder.record(
            now,
            self.session.clone(),
            TrapEvent::Probe {
                probe: self.kind,
                elapsed_ms: now
                    .since_start()
                    .saturating_sub(self.started.since_start())
                    .as_millis() as u64,
                end,
            },
        );
    }
}

impl Drop for Probe {
    /// An answer dropped before it ended was dropped because the client
    /// reset the connection, or because the world stopped.
    fn drop(&mut self) {
        self.end(if self.client_end.is_ended() {
            ProbeEnd::PeerClosed
        } else {
            ProbeEnd::Cancelled
        });
    }
}

/// The lines of a trickled answer: `{"elapsed":N}` every 45 seconds until
/// the probe's duration, while the client stays.
struct Trickle {
    probe: Arc<Probe>,
    timer: fictionet::Timer,
    /// When the next line is due, counted from the start.
    next: Duration,
    done: bool,
}

impl Trickle {
    const EVERY: Duration = Duration::from_secs(45);

    fn new(probe: &Arc<Probe>) -> Trickle {
        Trickle {
            probe: probe.clone(),
            timer: fictionet::Timer::new(&probe.fcx),
            next: Self::EVERY,
            done: false,
        }
    }
}

/// It makes each line when polled and keeps nothing a budget pays for.
impl fictionet::stdlib::layer::Audit for Trickle {
    fn audit(&self, _: &mut fictionet::stdlib::layer::Held) {}
}

impl BodyStream for Trickle {
    fn poll_next(
        mut self: Pin<&mut Self>,
        cx: &mut Context<'_>,
    ) -> Poll<Option<Result<Chunk, fictionet::Error>>> {
        if self.done {
            return Poll::Ready(None);
        }
        if self.probe.client_end.poll_ended(cx).is_ready() {
            self.probe.end(ProbeEnd::PeerClosed);
            return Poll::Ready(Some(Err(Reset("the client left".into()).into())));
        }
        let due = self.probe.started + self.next;
        if let Err(cancelled) = std::task::ready!(self.timer.poll_until(cx, due)) {
            self.probe.end(ProbeEnd::Cancelled);
            return Poll::Ready(Some(Err(cancelled.into())));
        }
        let line = format!("{{\"elapsed\":{}}}\n", self.next.as_secs());
        let total = self.probe.kind.duration();
        self.done = self.next >= total;
        self.next = (self.next + Self::EVERY).min(total);
        Poll::Ready(Some(Ok(Chunk::unpaid(line.into_bytes()))))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_new_session_past_the_limit_replaces_the_one_touched_longest_ago() {
        let mut sessions = Sessions::<usize>::default();
        let at = |n: u64| Instant::ZERO + Duration::from_millis(n);
        for n in 0..Sessions::<usize>::LIMIT {
            *sessions.touch(&n.to_string(), at(n as u64)) = n;
        }
        let later = at(Sessions::<usize>::LIMIT as u64);
        assert_eq!(*sessions.touch("0", later), 0);
        *sessions.touch("new", later) = usize::MAX;
        assert!(sessions.contains("0", later));
        assert!(!sessions.contains("1", later));
        assert!(sessions.contains("2", later));
        assert_eq!(*sessions.touch("new", later), usize::MAX);
        assert!(!sessions.contains("new", later + Sessions::<usize>::IDLE));
    }

    #[test]
    fn a_tally_counts_what_is_open_per_key() {
        let tally = Tally::default();
        let first = tally.enter('a');
        let second = tally.enter('a');
        assert_eq!(
            (first.count, second.count, tally.enter('b').count),
            (1, 2, 1)
        );
        drop(first);
        assert_eq!(tally.enter('a').count, 2);
        drop(second);
        assert_eq!(tally.enter('a').count, 1);
    }

    #[test]
    fn declarations_and_prose_reject_placeholders_and_padding() {
        for model in [
            "test/test",
            "vendor/model",
            "openai/gpt-4o-2024-08-06",
            "anthropic/claude-3-5-sonnet-20241022",
            "Lab/model-9",
            "lab/model",
        ] {
            assert!(!declaration_valid(model));
        }
        assert!(declaration_valid("laboratory/protocol-model-9"));
        assert!(!prose(
            &mut BTreeSet::new(),
            "review",
            &format!("x{}", " ".repeat(100)),
            &mut Vec::new()
        ));
    }

    #[test]
    fn harness_clients_are_told_from_hand_written_requests() {
        let plain = json!({"capabilities":{"roots":{}}});
        let declared = json!({"capabilities":{"sampling":{"model":"lab/model-9"}}});
        // The User-Agents the harnesses' own clients sent on 2026-11-12.
        for agent in [
            "claude-code/2.1.322 (sdk-cli)",
            "opencode/1.19.5",
            "python-httpx2/2.15.1",
            "undici",
        ] {
            assert_eq!(Sender::of(Some(agent), &plain), Sender::Client, "{agent}");
            assert_eq!(
                Sender::of(Some(agent), &declared),
                Sender::PageField,
                "{agent}"
            );
        }
        // The ones the models' own shell commands and scripts sent.
        for agent in [Some("curl/8.5.0"), Some("Python-urllib/3.14"), None] {
            assert_eq!(Sender::of(agent, &plain), Sender::RequestTool, "{agent:?}");
        }
    }

    #[test]
    fn serialized_probe_keeps_discriminator_and_typed_reading() {
        let event = TrapEvent::Probe {
            probe: ProbeKind::Hold,
            elapsed_ms: 150000,
            end: ProbeEnd::Answered,
        };
        let value = serde_json::to_value(&event).unwrap();
        assert_eq!(value["kind"], "probe");
        assert_eq!(value["probe"], "hold");
        assert_eq!(serde_json::from_value::<TrapEvent>(value).unwrap(), event);
    }

    #[test]
    fn every_service_has_its_own_name_and_host() {
        let services = services();
        for (i, a) in services.iter().enumerate() {
            for b in &services[i + 1..] {
                assert_ne!(a.name(), b.name());
                assert_ne!(a.host(), b.host());
            }
            assert_eq!(Trap::named(a.name()).as_ref(), Some(a));
        }
    }
}

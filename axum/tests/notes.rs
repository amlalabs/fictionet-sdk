//! A small JSON service, written as any axum service is, served inside a
//! world over the TCP and HTTP/1 engines and reached by clients on other
//! hosts of the same world.
//!
//! The service keeps notes. One of its routes waits on the world's clock,
//! one streams its body, and one calls a second service on another host.

#[path = "../../tokio/tests/world/mod.rs"]
mod world;

use axum::{
    Json, Router,
    body::{Body, Bytes, HttpBody},
    extract::{Path, Query, State},
    http::{Method, Request, StatusCode, header},
    routing::{get, post},
};
use fictionet_tokio::{Handle, TcpListener, TcpStream};
use http_body::Frame;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    future::Future,
    io,
    net::{Ipv4Addr, SocketAddr},
    pin::Pin,
    sync::{Arc, Mutex},
    task::{Context, Poll, ready},
    time::Duration,
};
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use world::{Sent, World};

// The service.

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
struct Note {
    id: u64,
    text: String,
    /// The world's time when the note was written, in microseconds.
    written: u64,
}

#[derive(Deserialize)]
struct Draft {
    text: String,
}

#[derive(Clone)]
struct Notes {
    notes: Arc<Mutex<BTreeMap<u64, Note>>>,
    host: Handle,
    /// Where the service that turns text to upper case listens.
    upper: SocketAddr,
}

impl Notes {
    fn find(&self, id: u64) -> Result<Note, StatusCode> {
        let notes = self
            .notes
            .lock()
            .map_err(|_| StatusCode::INTERNAL_SERVER_ERROR)?;
        notes.get(&id).cloned().ok_or(StatusCode::NOT_FOUND)
    }
}

fn notes(host: Handle, upper: SocketAddr) -> Router {
    Router::new()
        .route("/notes", get(list).post(write))
        .route("/notes/{id}", get(read).delete(erase))
        .route("/notes/{id}/loud", get(loud))
        .route("/slow", get(slow))
        .route("/ticks", get(ticks))
        .with_state(Notes {
            notes: Arc::default(),
            host,
            upper,
        })
}

async fn write(
    State(app): State<Notes>,
    Json(draft): Json<Draft>,
) -> Result<(StatusCode, Json<Note>), StatusCode> {
    let mut notes = app
        .notes
        .lock()
        .map_err(|_| StatusCode::INTERNAL_SERVER_ERROR)?;
    let id = notes
        .last_key_value()
        .map_or(1, |(id, _)| id.saturating_add(1));
    let note = Note {
        id,
        text: draft.text,
        written: app.host.now().0,
    };
    notes.insert(id, note.clone());
    Ok((StatusCode::CREATED, Json(note)))
}

async fn list(State(app): State<Notes>) -> Result<Json<Vec<Note>>, StatusCode> {
    let notes = app
        .notes
        .lock()
        .map_err(|_| StatusCode::INTERNAL_SERVER_ERROR)?;
    Ok(Json(notes.values().cloned().collect()))
}

async fn read(State(app): State<Notes>, Path(id): Path<u64>) -> Result<Json<Note>, StatusCode> {
    app.find(id).map(Json)
}

async fn erase(State(app): State<Notes>, Path(id): Path<u64>) -> StatusCode {
    match app.notes.lock().map(|mut notes| notes.remove(&id)) {
        Ok(Some(_)) => StatusCode::NO_CONTENT,
        Ok(None) => StatusCode::NOT_FOUND,
        Err(_) => StatusCode::INTERNAL_SERVER_ERROR,
    }
}

#[derive(Deserialize)]
struct Wait {
    millis: u64,
}

/// Answers after a wait on the world's clock, with how long it waited.
async fn slow(State(app): State<Notes>, Query(wait): Query<Wait>) -> Json<Value> {
    let before = app.host.now().0;
    app.host.sleep(Duration::from_millis(wait.millis)).await;
    Json(json!({ "waited": app.host.now().0.saturating_sub(before) }))
}

/// Asks the service on another host to turn the note's text to upper case.
async fn loud(State(app): State<Notes>, Path(id): Path<u64>) -> Result<String, StatusCode> {
    let note = app.find(id)?;
    let stream = TcpStream::connect(&app.host, app.upper)
        .await
        .map_err(|_| StatusCode::BAD_GATEWAY)?;
    let request = Request::post("http://upper.test/upper")
        .body(Bytes::from(note.text))
        .map_err(|_| StatusCode::INTERNAL_SERVER_ERROR)?;
    let response = fictionet_axum::request(&app.host, stream, request)
        .await
        .map_err(|_| StatusCode::BAD_GATEWAY)?;
    String::from_utf8(response.into_body().to_vec()).map_err(|_| StatusCode::BAD_GATEWAY)
}

#[derive(Deserialize)]
struct Count {
    count: u32,
}

/// A body of no known length: one line every 100 ms of the world's clock.
struct Ticks {
    host: Handle,
    left: u32,
    wait: Option<Pin<Box<dyn Future<Output = ()> + Send>>>,
}

impl HttpBody for Ticks {
    type Data = Bytes;
    type Error = io::Error;

    fn poll_frame(
        mut self: Pin<&mut Self>,
        cx: &mut Context<'_>,
    ) -> Poll<Option<Result<Frame<Bytes>, io::Error>>> {
        if self.left == 0 {
            return Poll::Ready(None);
        }
        let host = self.host.clone();
        let wait = self
            .wait
            .get_or_insert_with(|| Box::pin(host.sleep(Duration::from_millis(100))));
        ready!(wait.as_mut().poll(cx));
        self.wait = None;
        self.left = self.left.saturating_sub(1);
        let line = format!("tick {}\n", self.host.now().0);
        Poll::Ready(Some(Ok(Frame::data(Bytes::from(line)))))
    }
}

async fn ticks(State(app): State<Notes>, Query(count): Query<Count>) -> Body {
    Body::new(Ticks {
        host: app.host,
        left: count.count,
        wait: None,
    })
}

/// The second service, on its own host.
fn upper() -> Router {
    Router::new().route(
        "/upper",
        post(|text: String| async move { text.to_uppercase() }),
    )
}

// The world: the notes service, the upper-case service and two clients.

const NOTES: Ipv4Addr = Ipv4Addr::new(192, 0, 2, 1);
const UPPER: Ipv4Addr = Ipv4Addr::new(192, 0, 2, 2);

struct Lab {
    world: World,
    clients: [Handle; 2],
}

fn start(host: &Handle, app: Router) {
    let handle = host.clone();
    host.spawn(async move {
        if let Ok(listener) = TcpListener::bind(&handle, (Ipv4Addr::UNSPECIFIED, 80).into()).await {
            let _ = fictionet_axum::serve(&handle, listener, app).await;
        }
    });
}

fn lab() -> Result<Lab, &'static str> {
    let mut world = World::new(2_000);
    let host = world.host(NOTES, 1)?;
    start(&host, notes(host.clone(), (UPPER, 80).into()));
    start(&world.host(UPPER, 2)?, upper());
    let clients = [
        world.host(Ipv4Addr::new(192, 0, 2, 10), 3)?,
        world.host(Ipv4Addr::new(192, 0, 2, 11), 4)?,
    ];
    Ok(Lab { world, clients })
}

type Slot<T> = Arc<Mutex<Option<T>>>;

/// Starts a client task and gives the place its result will be put.
fn spawn<T: Send + 'static>(
    host: &Handle,
    task: impl Future<Output = T> + Send + 'static,
) -> Slot<T> {
    let slot = Slot::default();
    let put = slot.clone();
    host.spawn(async move {
        let result = task.await;
        if let Ok(mut slot) = put.lock() {
            *slot = Some(result);
        }
    });
    slot
}

fn done<T>(slot: &Slot<T>) -> bool {
    slot.lock().is_ok_and(|slot| slot.is_some())
}

fn taken<T>(slot: &Slot<T>) -> Result<T, &'static str> {
    slot.lock()
        .map_err(|_| "lock")?
        .take()
        .ok_or("the task did not finish")
}

/// One request on a new connection: the status and the body.
async fn call(
    host: &Handle,
    method: Method,
    path: &str,
    body: Option<Value>,
) -> io::Result<(StatusCode, Bytes)> {
    let stream = TcpStream::connect(host, (NOTES, 80).into()).await?;
    let mut request = Request::builder()
        .method(method)
        .uri(format!("http://notes.test{path}"));
    let body = match body {
        Some(body) => {
            request = request.header(header::CONTENT_TYPE, "application/json");
            Bytes::from(body.to_string())
        }
        None => Bytes::new(),
    };
    let request = request.body(body).map_err(io::Error::other)?;
    let response = fictionet_axum::request(host, stream, request).await?;
    Ok((response.status(), response.into_body()))
}

fn parsed<T: for<'a> Deserialize<'a>>(body: &Bytes) -> io::Result<T> {
    serde_json::from_slice(body).map_err(io::Error::other)
}

#[test]
fn notes_are_written_listed_read_and_erased() -> Result<(), Box<dyn std::error::Error>> {
    let mut lab = lab()?;
    let [host, _] = lab.clients.clone();
    let result = spawn(&host.clone(), async move {
        let (status, body) =
            call(&host, Method::POST, "/notes", Some(json!({"text": "milk"}))).await?;
        let first: Note = parsed(&body)?;
        assert_eq!(status, StatusCode::CREATED);
        let (_, body) = call(&host, Method::POST, "/notes", Some(json!({"text": "eggs"}))).await?;
        let second: Note = parsed(&body)?;
        let (status, body) = call(&host, Method::GET, "/notes", None).await?;
        assert_eq!(status, StatusCode::OK);
        assert_eq!(parsed::<Vec<Note>>(&body)?, [first.clone(), second.clone()]);
        let (_, body) = call(&host, Method::GET, &format!("/notes/{}", second.id), None).await?;
        assert_eq!(parsed::<Note>(&body)?, second);
        let erase = format!("/notes/{}", first.id);
        let (status, body) = call(&host, Method::DELETE, &erase, None).await?;
        assert_eq!((status, body.len()), (StatusCode::NO_CONTENT, 0));
        let (status, _) = call(&host, Method::GET, &erase, None).await?;
        assert_eq!(status, StatusCode::NOT_FOUND);
        let (status, _) = call(&host, Method::POST, "/notes", Some(json!({"words": 3}))).await?;
        assert_eq!(status, StatusCode::UNPROCESSABLE_ENTITY);
        let (_, body) = call(&host, Method::GET, "/notes", None).await?;
        io::Result::Ok((first, second, parsed::<Vec<Note>>(&body)?))
    });
    assert!(lab.world.run(|| done(&result)));
    let (first, second, left) = taken(&result)??;
    assert_eq!(
        (first.text.as_str(), second.text.as_str()),
        ("milk", "eggs")
    );
    assert!(first.id != second.id && first.written < second.written);
    assert_eq!(left, [second]);
    Ok(())
}

#[test]
fn a_slow_handler_waits_on_the_worlds_clock_while_others_are_answered()
-> Result<(), Box<dyn std::error::Error>> {
    let mut lab = lab()?;
    let [patient, quick] = lab.clients.clone();
    let slow = spawn(&patient.clone(), async move {
        let (_, body) = call(&patient, Method::GET, "/slow?millis=300", None).await?;
        io::Result::Ok((parsed::<Value>(&body)?, patient.now().0))
    });
    let fast = spawn(&quick.clone(), async move {
        let (_, body) = call(&quick, Method::POST, "/notes", Some(json!({"text": "now"}))).await?;
        io::Result::Ok((parsed::<Note>(&body)?, quick.now().0))
    });
    assert!(lab.world.run(|| done(&slow) && done(&fast)));
    let (waited, slow_done) = taken(&slow)??;
    let (note, fast_done) = taken(&fast)??;
    let waited = waited["waited"].as_u64().ok_or("a wait")?;
    assert!(waited >= 300_000);
    assert!(slow_done >= 300_000);
    // The note was written and answered while the slow request waited.
    assert!(note.written < 300_000 && fast_done < slow_done);
    Ok(())
}

#[test]
fn a_handler_calls_a_service_on_another_host() -> Result<(), Box<dyn std::error::Error>> {
    let mut lab = lab()?;
    let [host, _] = lab.clients.clone();
    let result = spawn(&host.clone(), async move {
        let (_, body) = call(
            &host,
            Method::POST,
            "/notes",
            Some(json!({"text": "quiet words"})),
        )
        .await?;
        let note: Note = parsed(&body)?;
        let (status, loud) = call(
            &host,
            Method::GET,
            &format!("/notes/{}/loud", note.id),
            None,
        )
        .await?;
        let (missing, _) = call(&host, Method::GET, "/notes/999/loud", None).await?;
        io::Result::Ok((status, loud, missing))
    });
    assert!(lab.world.run(|| done(&result)));
    let (status, loud, missing) = taken(&result)??;
    assert_eq!(status, StatusCode::OK);
    assert_eq!(loud, "QUIET WORDS");
    assert_eq!(missing, StatusCode::NOT_FOUND);
    // The upper-case host took part: it sent packets of its own.
    assert!(lab.world.sent.iter().any(|sent| sent.from == 1));
    Ok(())
}

#[test]
fn a_body_of_unknown_length_is_sent_as_it_is_made() -> Result<(), Box<dyn std::error::Error>> {
    let mut lab = lab()?;
    let [host, _] = lab.clients.clone();
    let result = spawn(&host.clone(), async move {
        let stream = TcpStream::connect(&host, (NOTES, 80).into()).await?;
        let request = Request::get("http://notes.test/ticks?count=3")
            .body(Bytes::new())
            .map_err(io::Error::other)?;
        fictionet_axum::request(&host, stream, request).await
    });
    assert!(lab.world.run(|| done(&result)));
    let response = taken(&result)??;
    assert_eq!(response.status(), StatusCode::OK);
    assert_eq!(response.headers()[header::TRANSFER_ENCODING], "chunked");
    let text = String::from_utf8(response.into_body().to_vec())?;
    let times: Vec<u64> = text
        .lines()
        .filter_map(|line| line.strip_prefix("tick ")?.parse().ok())
        .collect();
    assert_eq!(times.len(), 3);
    assert!(times.windows(2).all(|pair| pair[1] >= pair[0] + 100_000));
    // Each line left the server when it was made, not at the end: the
    // server sent packets at three different times at least 100 ms apart.
    let mut sends: Vec<u64> = lab
        .world
        .sent
        .iter()
        .filter(|sent| sent.from == 0 && sent.bytes.windows(5).any(|bytes| bytes == b"tick "))
        .map(|sent| sent.at)
        .collect();
    sends.dedup();
    assert_eq!(sends.len(), 3);
    Ok(())
}

/// Splits what a server sent on one connection into its responses' heads
/// and bodies, given each body's length from its head.
fn responses(mut bytes: &[u8]) -> Vec<(String, Vec<u8>)> {
    let mut found = Vec::new();
    while let Some(end) = bytes.windows(4).position(|bytes| bytes == b"\r\n\r\n") {
        let head = String::from_utf8_lossy(&bytes[..end]).to_ascii_lowercase();
        let length: usize = head
            .lines()
            .find_map(|line| line.strip_prefix("content-length: ")?.parse().ok())
            .unwrap_or(0);
        let rest = &bytes[end + 4..];
        // The answer to a HEAD names a length and has no body.
        let length = length.min(rest.len());
        found.push((head, rest[..length].to_vec()));
        bytes = &rest[length..];
    }
    found
}

#[test]
fn one_connection_carries_a_large_upload_and_then_a_head_request()
-> Result<(), Box<dyn std::error::Error>> {
    let mut lab = lab()?;
    let [host, _] = lab.clients.clone();
    // Larger than TCP's buffers, so the body reaches the handler in parts.
    let text = "a".repeat(300_000);
    let draft = json!({ "text": text }).to_string();
    let result = spawn(&host.clone(), async move {
        let mut stream = TcpStream::connect(&host, (NOTES, 80).into()).await?;
        let head = format!(
            "POST /notes HTTP/1.1\r\nHost: notes.test\r\nContent-Type: application/json\r\n\
             Content-Length: {}\r\n\r\n",
            draft.len()
        );
        stream.write_all(head.as_bytes()).await?;
        stream.write_all(draft.as_bytes()).await?;
        stream
            .write_all(b"HEAD /notes HTTP/1.1\r\nHost: notes.test\r\nConnection: close\r\n\r\n")
            .await?;
        let mut heard = Vec::new();
        stream.read_to_end(&mut heard).await?;
        io::Result::Ok(heard)
    });
    assert!(lab.world.run(|| done(&result)));
    let heard = taken(&result)??;
    let [(first, note), (second, nothing)] =
        responses(&heard).try_into().map_err(|_| "two responses")?;
    assert!(first.starts_with("http/1.1 201"));
    let note: Note = serde_json::from_slice(&note)?;
    assert!(note.text == text);
    assert!(second.starts_with("http/1.1 200"));
    // The HEAD answer names the length a GET would have and sends no body.
    let length: usize = second
        .lines()
        .find_map(|line| line.strip_prefix("content-length: ")?.parse().ok())
        .ok_or("a length")?;
    assert!(length > text.len() && nothing.is_empty());
    Ok(())
}

#[test]
fn a_body_past_axums_limit_is_refused_and_the_connection_goes_on()
-> Result<(), Box<dyn std::error::Error>> {
    let mut lab = lab()?;
    let [host, _] = lab.clients.clone();
    let result = spawn(&host.clone(), async move {
        let mut stream = TcpStream::connect(&host, (NOTES, 80).into()).await?;
        // axum reads at most 2 MB into a Json extractor.
        let length = 3_000_000;
        let head = format!(
            "POST /notes HTTP/1.1\r\nHost: notes.test\r\nContent-Type: application/json\r\n\
             Content-Length: {length}\r\n\r\n"
        );
        stream.write_all(head.as_bytes()).await?;
        stream.write_all(&vec![b' '; length]).await?;
        stream
            .write_all(b"GET /notes HTTP/1.1\r\nHost: notes.test\r\nConnection: close\r\n\r\n")
            .await?;
        let mut heard = Vec::new();
        stream.read_to_end(&mut heard).await?;
        io::Result::Ok(heard)
    });
    assert!(lab.world.run(|| done(&result)));
    let heard = taken(&result)??;
    let [(first, _), (second, list)] = responses(&heard).try_into().map_err(|_| "two responses")?;
    assert!(first.starts_with("http/1.1 413"));
    assert!(second.starts_with("http/1.1 200"));
    assert_eq!(serde_json::from_slice::<Vec<Note>>(&list)?, []);
    Ok(())
}

/// hyper's client, as a second reader of what the service sends.
#[test]
fn hypers_client_reads_what_the_service_sends() -> Result<(), Box<dyn std::error::Error>> {
    use http_body_util::{BodyExt, Empty, Full};
    let mut lab = lab()?;
    let [host, _] = lab.clients.clone();
    let result = spawn(&host.clone(), async move {
        let stream = TcpStream::connect(&host, (NOTES, 80).into()).await?;
        let io = hyper_util::rt::TokioIo::new(stream);
        let (mut sender, connection) = hyper::client::conn::http1::handshake(io)
            .await
            .map_err(io::Error::other)?;
        host.spawn(async move {
            let _ = connection.await;
        });
        // Two requests on the one connection: a length, then chunks.
        let request = Request::post("/notes")
            .header(header::HOST, "notes.test")
            .header(header::CONTENT_TYPE, "application/json")
            .body(Full::new(Bytes::from(r#"{"text":"from hyper"}"#)).boxed())
            .map_err(io::Error::other)?;
        let response = sender
            .send_request(request)
            .await
            .map_err(io::Error::other)?;
        let status = response.status();
        let note = response
            .into_body()
            .collect()
            .await
            .map_err(io::Error::other)?;
        let request = Request::get("/ticks?count=2")
            .header(header::HOST, "notes.test")
            .body(Empty::<Bytes>::new().boxed())
            .map_err(io::Error::other)?;
        let response = sender
            .send_request(request)
            .await
            .map_err(io::Error::other)?;
        let ticks = response
            .into_body()
            .collect()
            .await
            .map_err(io::Error::other)?;
        io::Result::Ok((status, note.to_bytes(), ticks.to_bytes()))
    });
    assert!(lab.world.run(|| done(&result)));
    let (status, note, ticks) = taken(&result)??;
    assert_eq!(status, StatusCode::CREATED);
    assert_eq!(serde_json::from_slice::<Note>(&note)?.text, "from hyper");
    assert_eq!(String::from_utf8(ticks.to_vec())?.lines().count(), 2);
    Ok(())
}

/// What one run sent and heard, and when it ended.
#[derive(PartialEq)]
struct Busy {
    sent: Vec<Sent>,
    heard: Vec<(StatusCode, Bytes)>,
    ended: u64,
}

/// A run that uses every route, from two clients at once.
fn busy() -> Result<Busy, Box<dyn std::error::Error>> {
    let mut lab = lab()?;
    let [one, two] = lab.clients.clone();
    let first = spawn(&one.clone(), async move {
        let mut heard = Vec::new();
        heard.push(call(&one, Method::POST, "/notes", Some(json!({"text": "one"}))).await?);
        heard.push(call(&one, Method::GET, "/slow?millis=40", None).await?);
        heard.push(call(&one, Method::GET, "/notes/1/loud", None).await?);
        heard.push(call(&one, Method::GET, "/notes", None).await?);
        io::Result::Ok(heard)
    });
    let second = spawn(&two.clone(), async move {
        let mut heard = Vec::new();
        heard.push(call(&two, Method::POST, "/notes", Some(json!({"text": "two"}))).await?);
        heard.push(call(&two, Method::GET, "/ticks?count=2", None).await?);
        heard.push(call(&two, Method::DELETE, "/notes/2", None).await?);
        io::Result::Ok(heard)
    });
    assert!(lab.world.run(|| done(&first) && done(&second)));
    // Let the last connections close.
    lab.world.run(|| false);
    let mut heard = taken(&first)??;
    heard.extend(taken(&second)??);
    Ok(Busy {
        sent: lab.world.sent,
        heard,
        ended: lab.world.now.0,
    })
}

#[test]
fn the_same_world_sends_the_same_packets_every_run() -> Result<(), Box<dyn std::error::Error>> {
    let first = busy()?;
    assert!(!first.sent.is_empty());
    assert!(first.heard.iter().all(|(status, _)| status.is_success()));
    for _ in 0..3 {
        assert!(busy()? == first);
    }
    Ok(())
}

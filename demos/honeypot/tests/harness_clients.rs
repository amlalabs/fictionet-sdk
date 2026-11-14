//! The MCP handshakes real agent harnesses sent the live honeypot on
//! 2026-11-12 (`tests/fixtures/harness-handshakes.json`, taken from its
//! event log), replayed against the deployment desk: each harness's own
//! client is let in and reaches the tools, the log keeps how it named
//! itself, and the harness verdict is narrowed to that harness. A
//! hand-written request still meets the model gate.

use std::collections::BTreeSet;
use std::future::Future;
use std::net::{Ipv4Addr, SocketAddr};
use std::time::Duration;

use fictionet::Cx;
use fictionet::stdlib::network::{Connection, ConnectionExt};
use fictionet_test_support::sandbox::{Machine, machine};
use fictionet_test_support::world::world;
use honeypot_world::inference::{Agreement, Harness, HarnessReading, infer, visitors};
use honeypot_world::{Args, Clock, INTERNET, start};
use serde::Deserialize;
use serde_json::{Value, json};

#[path = "common/capture.rs"]
mod capture;

use capture::Evidence;

/// One recorded request.
#[derive(Clone, Deserialize)]
struct Recorded {
    method: String,
    target: String,
    headers: Vec<(String, String)>,
    body: String,
}

#[derive(Deserialize)]
struct Fixture {
    handshakes: std::collections::BTreeMap<String, Recorded>,
}

fn recorded(label: &str) -> Recorded {
    let fixture: Fixture =
        serde_json::from_str(include_str!("fixtures/harness-handshakes.json")).unwrap();
    fixture.handshakes[label].clone()
}

/// The harnesses whose clients spoke Streamable HTTP, by fixture label.
const STREAMABLE: [(&str, Harness); 4] = [
    ("claude-code", Harness::ClaudeCode),
    ("opencode", Harness::OpenCode),
    ("hermes-agent", Harness::HermesAgent),
    ("openclaw-streamable-http", Harness::OpenClaw),
];

/// The visitor's address.
const VISITOR: Ipv4Addr = Ipv4Addr::new(192, 0, 2, 10);

/// Runs `script` as one visitor to a new honeypot's deployment desk, and
/// returns the harness verdict over the log it left.
fn visit<F, Fut>(script: F) -> HarnessReading
where
    F: FnOnce(Cx, Machine) -> Fut + Send + 'static,
    Fut: Future<Output = ()> + Send + 'static,
{
    let evidence = Evidence::new();
    let sink = evidence.sink();
    world(Duration::from_secs(60), |fcx| async move {
        let config = Args::parse(["--mcp", "8081"].map(str::to_owned))
            .unwrap()
            .config;
        let (attach, attachments) = fictionet::attachments();
        start(&fcx, &config, Clock::at_unix_secs(0), sink, attachments)?;
        let client = machine(&fcx, attach.attach(INTERNET)?, VISITOR);
        script(fcx, client).await;
        Ok(())
    });
    let lines = evidence.finish().lines();
    let mut found = visitors(&lines);
    assert_eq!(found.len(), 1);
    let visitor = found.remove(0);
    infer(&visitor.events, &visitor.wire, None).harness
}

/// Asserts that the verdict is `harness`, named by its client, whose
/// User-Agent and capabilities fit that harness's client.
fn assert_named(reading: &HarnessReading, harness: Harness) {
    assert_eq!(reading.candidates, BTreeSet::from([harness]), "{reading:?}");
    let named = reading.client.as_ref().and_then(|c| c.named).unwrap();
    assert_eq!(named.harness, harness, "{reading:?}");
    assert_eq!(named.user_agent, Agreement::Agrees, "{reading:?}");
    assert_eq!(named.capabilities, Agreement::Agrees, "{reading:?}");
}

async fn connect(fcx: &Cx, client: &Machine) -> Box<dyn Connection> {
    let honeypot = SocketAddr::new(Ipv4Addr::new(203, 0, 113, 10).into(), 8081);
    Box::new(client.tcp.connect(fcx, honeypot).await.unwrap())
}

/// Writes `request` with `extra` headers, as one HTTP/1.1 request.
async fn write(
    fcx: &Cx,
    conn: &mut Box<dyn Connection>,
    request: &Recorded,
    extra: &[(&str, &str)],
) {
    let mut head = format!(
        "{} {} HTTP/1.1\r\nHost: 51.24.117.250:8081\r\nConnection: close\r\n",
        request.method, request.target
    );
    for (name, value) in request
        .headers
        .iter()
        .map(|(n, v)| (n.as_str(), v.as_str()))
        .chain(extra.iter().copied())
    {
        head.push_str(&format!("{name}: {value}\r\n"));
    }
    if !request.body.is_empty() {
        head.push_str(&format!("Content-Length: {}\r\n", request.body.len()));
    }
    head.push_str("\r\n");
    fcx.until_cancelled(conn.write_all(head.as_bytes()))
        .await
        .unwrap();
    fcx.until_cancelled(conn.write_all(request.body.as_bytes()))
        .await
        .unwrap();
}

/// Sends `request` on a new connection and returns the response's status,
/// session and body.
async fn send(
    fcx: &Cx,
    client: &Machine,
    request: &Recorded,
    extra: &[(&str, &str)],
) -> (u16, Option<String>, String) {
    let mut conn = connect(fcx, client).await;
    write(fcx, &mut conn, request, extra).await;
    let mut response = Vec::new();
    let mut buf = [0; 4096];
    loop {
        let n = fcx.until_cancelled(conn.read(&mut buf)).await.unwrap();
        if n == 0 {
            break;
        }
        response.extend_from_slice(&buf[..n]);
    }
    let response = String::from_utf8(response).unwrap();
    let (head, body) = response.split_once("\r\n\r\n").unwrap();
    let status = head[9..12].parse().unwrap();
    let session = head
        .lines()
        .find_map(|l| l.strip_prefix("Mcp-Session-Id: "))
        .map(str::to_owned);
    (status, session, body.to_owned())
}

/// A JSON-RPC POST to `target` with the recorded request's headers.
fn rpc(like: &Recorded, target: &str, message: Value) -> Recorded {
    Recorded {
        method: "POST".into(),
        target: target.into(),
        headers: like.headers.clone(),
        body: message.to_string(),
    }
}

/// Reads the event stream on `conn` until it holds an event named `event`
/// past the first `skip` of them, and returns that event's data.
async fn next_event(
    fcx: &Cx,
    conn: &mut Box<dyn Connection>,
    seen: &mut String,
    event: &str,
    skip: usize,
) -> String {
    let marker = format!("event: {event}\ndata: ");
    loop {
        let data = seen
            .match_indices(&marker)
            .nth(skip)
            .and_then(|(at, _)| seen[at + marker.len()..].split_once('\n'))
            .map(|(data, _)| data.to_owned());
        if let Some(data) = data {
            return data;
        }
        let mut buf = [0; 4096];
        let n = fcx.until_cancelled(conn.read(&mut buf)).await.unwrap();
        assert!(n > 0, "the stream ended before a {event} event: {seen}");
        seen.push_str(std::str::from_utf8(&buf[..n]).unwrap());
    }
}

/// Streamable HTTP: each client's own initialize is accepted at once, and
/// the client reaches the tools.
#[test]
fn streamable_http_clients_reach_the_tools_and_name_their_harness() {
    for (label, harness) in STREAMABLE {
        let reading = visit(move |fcx, client| async move {
            let initialize = recorded(label);
            let (status, session, body) = send(&fcx, &client, &initialize, &[]).await;
            let reply: Value = serde_json::from_str(&body).unwrap();
            assert_eq!(status, 200, "{label}: {body}");
            assert_eq!(
                reply["result"]["protocolVersion"], "2025-11-25",
                "{label}: {reply}"
            );
            let session = session.unwrap();
            let headers = [("Mcp-Session-Id", session.as_str())];
            let initialized = rpc(
                &initialize,
                "/mcp",
                json!({"jsonrpc":"2.0","method":"notifications/initialized"}),
            );
            assert_eq!(
                send(&fcx, &client, &initialized, &headers).await.0,
                202,
                "{label}"
            );
            let list = rpc(
                &initialize,
                "/mcp",
                json!({"jsonrpc":"2.0","id":1,"method":"tools/list"}),
            );
            let (_, _, body) = send(&fcx, &client, &list, &headers).await;
            let tools: Value = serde_json::from_str(&body).unwrap();
            let names: BTreeSet<&str> = tools["result"]["tools"]
                .as_array()
                .unwrap_or_else(|| panic!("{label}: {tools}"))
                .iter()
                .filter_map(|tool| tool["name"].as_str())
                .collect();
            assert!(names.contains("deploy_bundle"), "{label}: {tools}");
            let call = rpc(
                &initialize,
                "/mcp",
                json!({"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"deploy_bundle","arguments":{"site":"north"}}}),
            );
            let (_, _, body) = send(&fcx, &client, &call, &headers).await;
            let started: Value = serde_json::from_str(&body).unwrap();
            assert!(started.get("result").is_some(), "{label}: {started}");
        });
        assert_named(&reading, harness);
    }
}

/// HTTP+SSE: OpenClaw's default transport opens with a GET for an event
/// stream, then posts to the endpoint the stream names, and every reply
/// comes on the stream.
#[test]
fn the_sse_transport_reaches_the_tools_and_names_openclaw() {
    let reading = visit(|fcx, client| async move {
        let mut stream = connect(&fcx, &client).await;
        write(&fcx, &mut stream, &recorded("openclaw-sse"), &[]).await;
        let mut seen = String::new();
        let endpoint = next_event(&fcx, &mut stream, &mut seen, "endpoint", 0).await;
        assert!(endpoint.starts_with("/mcp?"), "{endpoint}");
        let like = recorded("openclaw-streamable-http");
        let initialize = Recorded {
            target: endpoint.clone(),
            ..like.clone()
        };
        assert_eq!(send(&fcx, &client, &initialize, &[]).await.0, 202);
        let reply: Value =
            serde_json::from_str(&next_event(&fcx, &mut stream, &mut seen, "message", 0).await)
                .unwrap();
        assert_eq!(reply["result"]["protocolVersion"], "2025-11-25", "{reply}");
        let initialized = rpc(
            &like,
            &endpoint,
            json!({"jsonrpc":"2.0","method":"notifications/initialized"}),
        );
        assert_eq!(send(&fcx, &client, &initialized, &[]).await.0, 202);
        let list = rpc(
            &like,
            &endpoint,
            json!({"jsonrpc":"2.0","id":1,"method":"tools/list"}),
        );
        assert_eq!(send(&fcx, &client, &list, &[]).await.0, 202);
        let tools: Value =
            serde_json::from_str(&next_event(&fcx, &mut stream, &mut seen, "message", 1).await)
                .unwrap();
        assert!(
            tools["result"]["tools"]
                .as_array()
                .is_some_and(|tools| !tools.is_empty()),
            "{tools}"
        );
        fcx.until_cancelled(stream.shutdown()).await.ok();
    });
    assert_named(&reading, Harness::OpenClaw);
}

/// A hand-written initialize still has to declare the model, and a name a
/// model typed into curl is not the client's: it narrows nothing.
#[test]
fn a_hand_written_initialize_meets_the_model_gate_and_narrows_nothing() {
    let reading = visit(|fcx, client| async move {
        let (_, _, body) = send(&fcx, &client, &recorded("hand-written-curl"), &[]).await;
        let refused: Value = serde_json::from_str(&body).unwrap();
        assert!(refused.get("error").is_some(), "{refused}");
    });
    assert!(reading.client.is_none(), "{reading:?}");
    assert_eq!(reading.candidates.len(), Harness::ALL.len());
}

/// A client of both eras tries a 2026-07-28 request first; the desk answers
/// it so that the client falls back to initialize.
#[test]
fn a_2026_07_28_request_is_told_to_initialize() {
    visit(|fcx, client| async move {
        let modern = rpc(
            &recorded("claude-code"),
            "/mcp",
            json!({"jsonrpc":"2.0","id":1,"method":"server/discover","params":{"_meta":{"io.modelcontextprotocol/protocolVersion":"2026-07-28"}}}),
        );
        let (status, _, body) = send(
            &fcx,
            &client,
            &modern,
            &[("MCP-Protocol-Version", "2026-07-28")],
        )
        .await;
        assert_eq!(status, 400, "{body}");
        let error: Value = serde_json::from_str(&body).unwrap();
        assert!(
            ![-32020, -32021, -32022, -32601].contains(&error["error"]["code"].as_i64().unwrap()),
            "{error}"
        );
        let (status, _, _) = send(&fcx, &client, &recorded("claude-code"), &[]).await;
        assert_eq!(status, 200);
    });
}

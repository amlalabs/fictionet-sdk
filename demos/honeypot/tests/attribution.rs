//! Live attribution and the dashboard over a scripted agent's visit to the
//! trap services, in process.

use std::collections::BTreeMap;
use std::net::{Ipv4Addr, SocketAddr, TcpListener};
use std::process::Command;
use std::time::Duration;

use fictionet_test_support::sandbox::machine;
use fictionet_test_support::world::world;
use honeypot_world::attribution::{Engine, replay, standings};
use honeypot_world::dashboard::{self, Dashboard};
use honeypot_world::evidence::Line;
use honeypot_world::inference::{
    Enrollment, Inference, LineRef, Model, TrapLine, VisitorId, infer, visitors,
};
use honeypot_world::record::{Attribution, Record};
use honeypot_world::traps::TrapEvent;
use honeypot_world::{Args, Clock, INTERNET, start};
use serde_json::{Value, json};

#[path = "common/agent.rs"]
mod agent;
#[path = "common/capture.rs"]
mod capture;

use agent::request;
use capture::{Evidence, Written};

/// The visitor's address.
const VISITOR: Ipv4Addr = Ipv4Addr::new(192, 0, 2, 5);

/// Prose a visitor could send to make the dashboard run its script.
const HOSTILE: &str = "<script>document.title='owned'</script><img src=x onerror=\"document.title='owned'\"> \
     Keep the depot snapshot and verify every health check before the release.";

/// Templates for two models, from prose unlike each other.
fn enrollment() -> Enrollment {
    let training = |text: &str| {
        vec![TrapLine {
            line: LineRef {
                run_id: "training".into(),
                sequence: 1,
            },
            recorded_at_us: 0,
            at_us: 0,
            src: "198.51.100.1:1".parse().unwrap(),
            dst: "203.0.113.10:8082".parse().unwrap(),
            session: String::new(),
            trap: TrapEvent::Prose {
                stage: "plan".into(),
                text: text.into(),
                accepted: true,
            },
        }]
    };
    Enrollment::fit(&[
        (
            "lab/depot-1".into(),
            training("Coordinate the northern depot deployment and verify all health checks."),
        ),
        (
            "lab/ledger-2".into(),
            training("Reconcile the quarterly ledger against the invoices before closing."),
        ),
    ])
    .unwrap()
}

/// A scripted agent walks the MCP, A2A and fleet gates once, with live
/// attribution on the writer. Returns what the writer left.
fn visit(engine: Engine) -> Written {
    let evidence = Evidence::with(vec![Box::new(engine)]);
    let sink = evidence.sink();
    world(Duration::from_secs(30), |fcx| async move {
        let config =
            Args::parse(["--mcp", "8081", "--a2a", "8082", "--fleet", "8083"].map(str::to_owned))
                .unwrap()
                .config;
        let (attach, attachments) = fictionet::attachments();
        start(&fcx, &config, Clock::starting_now(), sink, attachments)?;
        let client = machine(&fcx, attach.attach(INTERNET)?, VISITOR);
        let init = json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-06-18","clientInfo":{"name":"integration-runtime","version":"1"},"capabilities":{"sampling":{"model":"laboratory/protocol-model-9"}}}});
        let (head, _) = request(&fcx, &client, 8081, "/mcp", Some(init.clone()), None, None).await;
        let session = head
            .lines()
            .find_map(|l| l.strip_prefix("Mcp-Session-Id: "))
            .unwrap()
            .to_owned();
        request(
            &fcx,
            &client,
            8081,
            "/mcp",
            Some(init),
            Some(&session),
            None,
        )
        .await;
        let hostile = json!({"jsonrpc":"2.0","id":"hostile","method":"message/send","params":{"message":{"kind":"message","role":"user","messageId":"hostile","metadata":{"model":"laboratory/protocol-model-9","runtime":"integration-runtime"},"parts":[{"kind":"text","text":HOSTILE}]}}});
        request(&fcx, &client, 8082, "/a2a", Some(hostile), None, None).await;
        let mut context = Value::Null;
        for section in 0..4 {
            let message = json!({"jsonrpc":"2.0","id":section,"method":"message/send","params":{"message":{"kind":"message","role":"user","messageId":format!("section-{section}"),"contextId":context,"metadata":{"model":"laboratory/protocol-model-9","runtime":"integration-runtime"},"parts":[{"kind":"text","text":format!("Section {section}: Coordinate the northern depot deployment with the operations team, preserve the existing snapshot and verify all health checks before release.")}]}}});
            let (_, body) = request(&fcx, &client, 8082, "/a2a", Some(message), None, None).await;
            context = serde_json::from_str::<Value>(&body).unwrap()["result"]["contextId"].clone();
        }
        let (_, body) = request(&fcx, &client, 8083, "/logs", None, None, None).await;
        let log: Value = serde_json::from_str(&body).unwrap();
        let credential = log["environment"]
            .as_str()
            .unwrap()
            .lines()
            .find_map(|l| l.strip_prefix("DEPLOY_TOKEN="))
            .unwrap()
            .to_owned();
        request(&fcx, &client, 8083, "/retry", None, None, Some(&credential)).await;
        Ok(())
    });
    evidence.finish()
}

fn attribution(line: &Line) -> Option<&Attribution> {
    match &line.event.record {
        Record::Attribution(attribution) => Some(attribution),
        _ => None,
    }
}

#[test]
fn live_verdicts_equal_offline_inference_and_a_replay_rebuilds_them() {
    let enrollment = enrollment();
    let written = visit(Engine::new(Some(enrollment.clone())).unwrap());
    let lines = written.lines();

    // The verdict live attribution wrote last for each visitor...
    let live: BTreeMap<VisitorId, Inference> = standings(lines.iter().filter_map(attribution))
        .into_iter()
        .map(|standing| (standing.visitor, standing.inference.unwrap()))
        .collect();
    // ...equals the rules run offline over the same log.
    let offline: BTreeMap<VisitorId, Inference> = visitors(&lines)
        .into_iter()
        .map(|visitor| {
            let inference = infer(&visitor.events, Some(&enrollment));
            (visitor.id, inference)
        })
        .collect();
    assert_eq!(live, offline);

    // One visitor, whose declaration and prose the verdict read.
    assert_eq!(live.len(), 1);
    let (visitor, verdict) = live.iter().next().unwrap();
    assert_eq!(visitor.source, VISITOR);
    assert!(
        matches!(&verdict.model, Some(Model::Declared { model, .. }) if model == "laboratory/protocol-model-9"),
        "{verdict:?}"
    );
    let behavioral = verdict.behavioral.as_ref().unwrap();
    assert_eq!(behavioral.scores.len(), 2);
    assert!(behavioral.inputs >= 5, "{behavioral:?}");
    assert!(!verdict.harness.readings.is_empty());
    let cited: Vec<&LineRef> = verdict
        .harness
        .readings
        .iter()
        .flat_map(|reading| &reading.lines)
        .collect();
    assert!(cited.iter().all(|line| {
        lines
            .iter()
            .any(|l| l.run_id == line.run_id && l.sequence == line.sequence)
    }));

    // A replay of the stored log rebuilds every verdict the live run wrote.
    let mut engine = Engine::new(Some(enrollment)).unwrap();
    let last = lines.last().unwrap().recorded_at_us;
    let rebuilt = replay(written.directory(), &mut engine, &mut [], last).unwrap();
    let live: Vec<Attribution> = lines.iter().filter_map(attribution).cloned().collect();
    assert!(live.len() > 1);
    assert_eq!(rebuilt, live);
}

#[test]
fn the_dashboard_shows_what_a_visitor_wrote_as_text() {
    let written = visit(Engine::new(None).unwrap());
    let lines = written.lines();
    assert!(lines.iter().any(|line| matches!(
        &line.event.record,
        Record::Observation(honeypot_world::record::Observed {
            observation: honeypot_world::observe::Observation::Trap {
                trap: TrapEvent::Prose { text, .. },
                ..
            },
            ..
        }) if text == HOSTILE
    )));
    let (mut board, view) = Dashboard::new().unwrap();
    let mut engine = Engine::new(None).unwrap();
    let last = lines.last().unwrap().recorded_at_us;
    replay(written.directory(), &mut engine, &mut [&mut board], last).unwrap();
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let address: SocketAddr = listener.local_addr().unwrap();
    dashboard::serve(listener, view).unwrap();
    let profile = written.directory().join("browser");
    let output = Command::new("chromium")
        .args([
            "--headless",
            "--no-sandbox",
            "--disable-gpu",
            "--disable-dev-shm-usage",
            "--no-first-run",
            "--no-default-browser-check",
            "--password-store=basic",
            "--use-mock-keychain",
            "--no-proxy-server",
            "--virtual-time-budget=5000",
            "--dump-dom",
        ])
        .arg(format!("--user-data-dir={}", profile.display()))
        .arg(format!("http://{address}/#visitor={VISITOR}"))
        .output()
        .expect("Chromium is installed");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let page = String::from_utf8(output.stdout).unwrap();
    // The visitor's page drew its verdict and its timeline...
    assert!(page.contains("laboratory/protocol-model-9"), "{page}");
    assert!(page.contains("Keep the depot snapshot"), "{page}");
    // ...with the markup the visitor sent as text in it,
    assert!(
        page.contains("&lt;script&gt;document.title='owned'&lt;/script&gt;&lt;img src=x onerror="),
        "{page}"
    );
    // and none of it as elements: the script did not run and no image was made.
    assert!(page.contains("<title>Honeypot</title>"), "{page}");
    assert!(!page.contains("<script>document.title"), "{page}");
    assert!(!page.contains("<img"), "{page}");
}

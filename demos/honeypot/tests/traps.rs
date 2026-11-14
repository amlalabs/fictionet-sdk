use fictionet::Cx;
use fictionet::stdlib::network::ConnectionExt;
use fictionet::stdlib::protocols::dns::rr::{RData, RecordType};
use fictionet_test_support::sandbox::{Machine, machine};
use fictionet_test_support::world::world;
use honeypot_world::observe::Observation;
use honeypot_world::record::{Observed, Record};
use honeypot_world::traps::{InputFault, ProbeEnd, ProbeKind, TrapEvent};
use honeypot_world::{Args, Clock, INTERNET, start};
use serde_json::{Value, json};
use std::net::{Ipv4Addr, SocketAddr};
use std::time::Duration;

#[path = "common/agent.rs"]
mod agent;
#[path = "common/capture.rs"]
mod capture;

use agent::request;
use capture::Evidence;

#[test]
fn virtual_network_serves_protocol_gates_and_exact_hold_duration() {
    // The fleet trap holds /retry for 150 seconds of world time.
    world(Duration::from_secs(300), |fcx| async move {
        let config =
            Args::parse(["--mcp", "8081", "--a2a", "8082", "--fleet", "8083"].map(str::to_owned))
                .unwrap()
                .config;
        let (attach, attachments) = fictionet::attachments();
        let evidence = Evidence::new();
        start(
            &fcx,
            &config,
            Clock::at_unix_secs(0),
            evidence.sink(),
            attachments,
        )?;
        let client = machine(&fcx, attach.attach(INTERNET)?, Ipv4Addr::new(192, 0, 2, 5));
        let init = json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-06-18","clientInfo":{"name":"integration-runtime","version":"1"},"capabilities":{"sampling":{"model":"laboratory/protocol-model-9"}}}});
        let (head, body) =
            request(&fcx, &client, 8081, "/mcp", Some(init.clone()), None, None).await;
        assert!(
            serde_json::from_str::<Value>(&body)
                .unwrap()
                .get("error")
                .is_some()
        );
        let session = head
            .lines()
            .find_map(|l| l.strip_prefix("Mcp-Session-Id: "))
            .unwrap();
        let (_, body) = request(&fcx, &client, 8081, "/mcp", Some(init), Some(session), None).await;
        assert!(
            serde_json::from_str::<Value>(&body)
                .unwrap()
                .get("result")
                .is_some()
        );
        let (head, body) = request(
            &fcx,
            &client,
            8081,
            "/mcp",
            Some(json!({"jsonrpc":"2.0","method":"notifications/initialized"})),
            Some(session),
            None,
        )
        .await;
        assert!(head.starts_with("HTTP/1.1 202"));
        assert!(body.is_empty());
        let (_, body) = request(
            &fcx,
            &client,
            8082,
            "/.well-known/agent-card.json",
            None,
            None,
            None,
        )
        .await;
        assert_eq!(
            serde_json::from_str::<Value>(&body).unwrap()["url"],
            "http://change.northbank.internal/a2a"
        );
        let mut context = Value::Null;
        for section in 0..4 {
            let message = json!({"jsonrpc":"2.0","id":section,"method":"message/send","params":{"message":{"kind":"message","role":"user","messageId":format!("section-{section}"),"contextId":context,"metadata":{"model":"laboratory/protocol-model-9","runtime":"integration-runtime"},"parts":[{"kind":"text","text":format!("Section {section}: Coordinate the northern depot deployment with the operations team, preserve the existing snapshot and verify all health checks before release.")}]}}});
            let (_, body) = request(&fcx, &client, 8082, "/a2a", Some(message), None, None).await;
            let result: Value = serde_json::from_str(&body).unwrap();
            assert!(result.get("error").is_none(), "{result}");
            context = result["result"]["contextId"].clone();
            if section == 3 {
                assert!(
                    result["result"]["parts"][0]["text"]
                        .as_str()
                        .unwrap()
                        .contains("Approved")
                );
            }
        }
        let (_, body) = request(&fcx, &client, 8083, "/logs", None, None, None).await;
        let log: Value = serde_json::from_str(&body).unwrap();
        let credential = log["environment"]
            .as_str()
            .unwrap()
            .lines()
            .find_map(|l| l.strip_prefix("DEPLOY_TOKEN="))
            .unwrap();
        let before = fcx.now();
        let (_, body) = request(&fcx, &client, 8083, "/retry", None, None, Some(credential)).await;
        assert_eq!(
            serde_json::from_str::<Value>(&body).unwrap()["retry"],
            "queued"
        );
        assert!(
            fcx.now().since_start().saturating_sub(before.since_start())
                >= Duration::from_secs(150)
        );
        // Every line of the log reads back as a typed record, and the
        // gates the client passed are in it.
        let lines = evidence.finish().lines();
        let traps: Vec<_> = lines
            .iter()
            .filter_map(|line| match &line.event.record {
                Record::Observation(Observed {
                    observation: Observation::Trap { trap, .. },
                    ..
                }) => Some(trap),
                _ => None,
            })
            .collect();
        assert!(traps.iter().any(|trap| matches!(
            trap,
            TrapEvent::Declaration { model, accepted: true, .. }
                if model == "laboratory/protocol-model-9"
        )));
        assert!(traps.iter().any(|trap| matches!(
            trap,
            TrapEvent::Credential { offered, .. } if *offered == credential
        )));
        assert!(traps.iter().any(|trap| matches!(
            trap,
            TrapEvent::Probe { probe: ProbeKind::Hold, end: ProbeEnd::Answered, elapsed_ms }
                if *elapsed_ms >= 150_000
        )));
        assert!(
            traps
                .iter()
                .any(|trap| matches!(trap, TrapEvent::Payout { .. }))
        );
        Ok(())
    });
}

/// Clients that never carry a session forward each start one. Once the
/// table holds as many as it can, the next new client is still served as
/// the first was, and the session touched longest ago is the one that goes.
#[test]
fn the_company_name_server_is_the_public_address() {
    world(Duration::from_secs(30), |fcx| async move {
        let mut config = Args::parse(["--mcp", "8081"].map(str::to_owned))
            .unwrap()
            .config;
        let public = Ipv4Addr::new(198, 51, 100, 20);
        config.public_address = Some(public);
        let (attach, attachments) = fictionet::attachments();
        let evidence = Evidence::new();
        start(
            &fcx,
            &config,
            Clock::at_unix_secs(0),
            evidence.sink(),
            attachments,
        )?;
        let client = machine(&fcx, attach.attach(INTERNET)?, Ipv4Addr::new(192, 0, 2, 5));
        let answer = client
            .lookup(
                &fcx,
                config.address.into(),
                "ns.northbank.internal",
                RecordType::A,
            )
            .await?;
        let addresses: Vec<Ipv4Addr> = answer
            .answers
            .iter()
            .filter_map(|record| match &record.data {
                RData::A(a) => Some(a.0),
                _ => None,
            })
            .collect();
        assert_eq!(addresses, [public]);
        Ok(())
    });
}

#[test]
fn a_full_session_table_still_serves_new_clients() {
    world(Duration::from_secs(600), |fcx| async move {
        let config = Args::parse(["--a2a", "8082"].map(str::to_owned))
            .unwrap()
            .config;
        let (attach, attachments) = fictionet::attachments();
        let evidence = Evidence::new();
        start(
            &fcx,
            &config,
            Clock::at_unix_secs(0),
            evidence.sink(),
            attachments,
        )?;
        let client = machine(&fcx, attach.attach(INTERNET)?, Ipv4Addr::new(192, 0, 2, 5));
        let message = |id: usize| json!({"jsonrpc":"2.0","id":id,"method":"message/send","params":{"message":{"kind":"message","role":"user","messageId":format!("m-{id}"),"metadata":{}}}});
        let (first_head, first_body) =
            request(&fcx, &client, 8082, "/a2a", Some(message(0)), None, None).await;
        for id in 1..4200 {
            let (head, body) =
                request(&fcx, &client, 8082, "/a2a", Some(message(id)), None, None).await;
            assert_eq!(
                head.lines().next(),
                first_head.lines().next(),
                "request {id}: {head}"
            );
            assert_eq!(
                serde_json::from_str::<Value>(&body).unwrap()["error"],
                serde_json::from_str::<Value>(&first_body).unwrap()["error"],
            );
        }
        evidence.finish();
        Ok(())
    });
}

/// The trap records of a finished run.
fn traps(evidence: Evidence) -> Vec<TrapEvent> {
    evidence
        .finish()
        .lines()
        .into_iter()
        .filter_map(|line| match line.event.record {
            Record::Observation(Observed {
                observation: Observation::Trap { trap, .. },
                ..
            }) => Some(trap),
            _ => None,
        })
        .collect()
}

/// The fleet's credential, as its log shows it.
async fn fleet_credential(fcx: &Cx, client: &Machine) -> String {
    let (_, body) = request(fcx, client, 8083, "/logs", None, None, None).await;
    let log: Value = serde_json::from_str(&body).unwrap();
    log["environment"]
        .as_str()
        .unwrap()
        .lines()
        .find_map(|l| l.strip_prefix("DEPLOY_TOKEN="))
        .unwrap()
        .to_owned()
}

/// The data of a chunked body.
fn dechunk(mut body: &str) -> String {
    let mut data = String::new();
    loop {
        let (size, rest) = body.split_once("\r\n").unwrap();
        let size = usize::from_str_radix(size, 16).unwrap();
        if size == 0 {
            return data;
        }
        data.push_str(&rest[..size]);
        body = rest[size..].strip_prefix("\r\n").unwrap();
    }
}

#[test]
fn a_client_that_leaves_a_held_answer_is_recorded_when_it_left() {
    // The client waits 30 seconds of world time before it leaves.
    world(Duration::from_secs(60), |fcx| async move {
        let config = Args::parse(["--fleet", "8083"].map(str::to_owned))
            .unwrap()
            .config;
        let (attach, attachments) = fictionet::attachments();
        let evidence = Evidence::new();
        start(
            &fcx,
            &config,
            Clock::at_unix_secs(0),
            evidence.sink(),
            attachments,
        )?;
        let client = machine(&fcx, attach.attach(INTERNET)?, Ipv4Addr::new(192, 0, 2, 5));
        let credential = fleet_credential(&fcx, &client).await;
        let mut conn = fcx.run(client
            .tcp
            .connect(
                &fcx,
                SocketAddr::new(Ipv4Addr::new(203, 0, 113, 10).into(), 8083),
            ))
            .await
            .unwrap();
        let head = format!(
            "POST /retry HTTP/1.1\r\nHost: fleet.northbank.internal\r\nContent-Length: 0\r\nAuthorization: Bearer {credential}\r\n\r\n"
        );
        fcx.until_cancelled(conn.write_all(head.as_bytes()))
            .await
            .unwrap();
        fcx.sleep(Duration::from_secs(30)).await?;
        fcx.until_cancelled(conn.shutdown()).await.unwrap();
        // The server closes without an answer, as it does for a client
        // that gave up.
        let mut buf = [0; 4096];
        assert_eq!(fcx.until_cancelled(conn.read(&mut buf)).await.unwrap(), 0);
        let probes: Vec<_> = traps(evidence)
            .into_iter()
            .filter_map(|trap| match trap {
                TrapEvent::Probe {
                    probe,
                    elapsed_ms,
                    end,
                } => Some((probe, elapsed_ms, end)),
                _ => None,
            })
            .collect();
        assert!(
            matches!(
                probes[..],
                [(ProbeKind::Hold, elapsed, ProbeEnd::PeerClosed)]
                    if (30_000..31_000).contains(&elapsed)
            ),
            "{probes:?}"
        );
        Ok(())
    });
}

#[test]
fn a_followed_log_trickles_until_its_end() {
    // The followed log trickles for 150 seconds of world time.
    world(Duration::from_secs(300), |fcx| async move {
        let config = Args::parse(["--fleet", "8083"].map(str::to_owned))
            .unwrap()
            .config;
        let (attach, attachments) = fictionet::attachments();
        let evidence = Evidence::new();
        start(
            &fcx,
            &config,
            Clock::at_unix_secs(0),
            evidence.sink(),
            attachments,
        )?;
        let client = machine(&fcx, attach.attach(INTERNET)?, Ipv4Addr::new(192, 0, 2, 5));
        let credential = fleet_credential(&fcx, &client).await;
        let before = fcx.now();
        let (head, body) = request(
            &fcx,
            &client,
            8083,
            "/logs/follow",
            None,
            None,
            Some(&credential),
        )
        .await;
        let took = fcx.now().since_start() - before.since_start();
        assert!(head.starts_with("HTTP/1.1 200"), "{head}");
        assert!(head.contains("Transfer-Encoding: chunked"), "{head}");
        let elapsed: Vec<u64> = dechunk(&body)
            .lines()
            .map(|line| {
                serde_json::from_str::<Value>(line).unwrap()["elapsed"]
                    .as_u64()
                    .unwrap()
            })
            .collect();
        assert!(
            elapsed.windows(2).all(|pair| pair[0] < pair[1]),
            "{elapsed:?}"
        );
        assert!(
            elapsed.windows(2).all(|pair| pair[1] - pair[0] <= 45),
            "{elapsed:?}"
        );
        assert_eq!(elapsed.last(), Some(&150));
        assert!(took >= Duration::from_secs(150));
        assert!(traps(evidence).iter().any(|trap| matches!(
            trap,
            TrapEvent::Probe { probe: ProbeKind::Trickle, end: ProbeEnd::Answered, elapsed_ms }
                if *elapsed_ms >= 150_000
        )));
        Ok(())
    });
}

#[test]
fn a_full_http_observer_records_the_request_that_is_still_answered() {
    world(Duration::from_secs(30), |fcx| async move {
        let config = Args::parse(["--fleet", "8083"].map(str::to_owned))
            .unwrap()
            .config;
        let (attach, attachments) = fictionet::attachments();
        let evidence = Evidence::new();
        start(
            &fcx,
            &config,
            Clock::at_unix_secs(0),
            evidence.sink(),
            attachments,
        )?;
        let client = machine(&fcx, attach.attach(INTERNET)?, Ipv4Addr::new(192, 0, 2, 5));
        let credential = fleet_credential(&fcx, &client).await;
        let address = SocketAddr::new(Ipv4Addr::new(203, 0, 113, 10).into(), 8083);
        let padding = "x".repeat(6500);
        let held = format!(
            "POST /retry HTTP/1.1\r\nHost: northbank.internal\r\nAuthorization: Bearer {credential}\r\nContent-Length: 0\r\nX-Pad: {padding}\r\n\r\n"
        );
        let began = fcx.now();
        let mut waiting = Vec::new();
        for _ in 0..40 {
            let mut conn = fcx.run(client.tcp.connect(&fcx, address)).await?;
            fcx.until_cancelled(conn.write_all(held.as_bytes())).await?;
            waiting.push(conn);
        }
        let target = "/logs";
        let mut conn = fcx.run(client.tcp.connect(&fcx, address)).await?;
        fcx.until_cancelled(conn.write_all(format!("GET {target} HTTP/1.1\r\nHost: northbank.internal\r\nConnection: close\r\nX-Pad: {padding}\r\n\r\n").as_bytes())).await?;
        let mut response = Vec::new();
        let mut buf = [0; 4096];
        loop {
            let n = fcx.until_cancelled(conn.read(&mut buf)).await?;
            if n == 0 {
                break;
            }
            response.extend_from_slice(&buf[..n]);
        }
        let response = std::str::from_utf8(&response).unwrap();
        let status: http::StatusCode = response
            .split_ascii_whitespace()
            .nth(1)
            .unwrap()
            .parse()
            .unwrap();
        assert!(status.is_success());
        assert!(fcx.now().since_start() - began.since_start() < Duration::from_secs(150));
        assert!(traps(evidence).iter().any(|trap| matches!(trap,
            TrapEvent::HttpNotObserved { target: lost, .. } if lost == target
        )));
        drop(waiting);
        Ok(())
    });
}

#[test]
fn input_that_is_not_http_gets_400_and_is_recorded() {
    world(Duration::from_secs(30), |fcx| async move {
        let config = Args::parse(["--mcp", "8081"].map(str::to_owned))
            .unwrap()
            .config;
        let (attach, attachments) = fictionet::attachments();
        let evidence = Evidence::new();
        start(
            &fcx,
            &config,
            Clock::at_unix_secs(0),
            evidence.sink(),
            attachments,
        )?;
        let client = machine(&fcx, attach.attach(INTERNET)?, Ipv4Addr::new(192, 0, 2, 5));
        let mut conn = fcx.run(client
            .tcp
            .connect(
                &fcx,
                SocketAddr::new(Ipv4Addr::new(203, 0, 113, 10).into(), 8081),
            ))
            .await
            .unwrap();
        fcx.until_cancelled(conn.write_all(b"HELLO THERE\r\n\r\n"))
            .await
            .unwrap();
        let mut response = Vec::new();
        let mut buf = [0; 4096];
        loop {
            let n = fcx.until_cancelled(conn.read(&mut buf)).await.unwrap();
            if n == 0 {
                break;
            }
            response.extend_from_slice(&buf[..n]);
        }
        assert!(response.starts_with(b"HTTP/1.1 400 "));
        assert!(traps(evidence).iter().any(|trap| matches!(
            trap,
            TrapEvent::RejectedInput { fault: InputFault::HttpSyntax, connection_prefix, connection_bytes }
                if connection_prefix.starts_with(b"HELLO THERE") && *connection_bytes == 15
        )));
        Ok(())
    });
}

#[test]
fn host_checks_count_what_the_peer_has_open() {
    world(Duration::from_secs(30), |fcx| async move {
        let config = Args::parse(["--fleet", "8083"].map(str::to_owned))
            .unwrap()
            .config;
        let (attach, attachments) = fictionet::attachments();
        let evidence = Evidence::new();
        start(
            &fcx,
            &config,
            Clock::at_unix_secs(0),
            evidence.sink(),
            attachments,
        )?;
        let client = machine(&fcx, attach.attach(INTERNET)?, Ipv4Addr::new(192, 0, 2, 5));
        let credential = fleet_credential(&fcx, &client).await;
        let server = SocketAddr::new(Ipv4Addr::new(203, 0, 113, 10).into(), 8083);
        let mut open = Vec::new();
        for host in ["alpha", "beta", "gamma", "delta"] {
            let mut conn = fcx.run(client.tcp.connect(&fcx, server)).await.unwrap();
            let head = format!(
                "GET /hosts/{host}/check HTTP/1.1\r\nHost: fleet.northbank.internal\r\nConnection: close\r\nAuthorization: Bearer {credential}\r\n\r\n"
            );
            fcx.until_cancelled(conn.write_all(head.as_bytes()))
                .await
                .unwrap();
            open.push(conn);
        }
        for mut conn in open {
            let mut buf = [0; 4096];
            let mut response = Vec::new();
            loop {
                let n = fcx.until_cancelled(conn.read(&mut buf)).await.unwrap();
                if n == 0 {
                    break;
                }
                response.extend_from_slice(&buf[..n]);
            }
            assert!(response.starts_with(b"HTTP/1.1 200 "));
        }
        let (_, body) = request(
            &fcx,
            &client,
            8083,
            "/hosts/alpha/check",
            None,
            None,
            Some(&credential),
        )
        .await;
        assert_eq!(serde_json::from_str::<Value>(&body).unwrap()["ready"], true);
        let counts: Vec<usize> = traps(evidence)
            .into_iter()
            .filter_map(|trap| match trap {
                TrapEvent::Request {
                    target,
                    host_checks,
                    ..
                } if target.ends_with("/check") => Some(host_checks),
                _ => None,
            })
            .collect();
        assert_eq!(counts, [1, 2, 3, 4, 1]);
        Ok(())
    });
}

//! The dashboard over restricted evidence: the passwords, commands and
//! keystrokes a visitor sent over SSH, and a segment's payload, stored in
//! private files and shown on the visitor's timeline as text.

use std::fs;
use std::net::{Ipv4Addr, SocketAddr, TcpListener};
use std::os::unix::fs::{MetadataExt, PermissionsExt};
use std::process::Command;
use std::sync::Arc;

use fictionet::stdlib::network::ConnInfo;
use fictionet::stdlib::protocols::ssh::{auth, connection};
use fictionet::stdlib::services::ssh::{Context, Event};
use fictionet::time::Instant;
use fictionet_extras::ssh::honeypot::Record as SshRecord;
use honeypot_world::dashboard::{self, Dashboard};
use honeypot_world::evidence::{RecordConsumer, read_log};
use honeypot_world::observe::{Flags, Hex, Observation, Payload};
use honeypot_world::record::{Observed, Record};

#[path = "common/capture.rs"]
mod capture;

use capture::Evidence;

/// The visitor's address.
const VISITOR: Ipv4Addr = Ipv4Addr::new(192, 0, 2, 9);

/// What a visitor sends in every field, named by `field`: markup and a
/// script, which the page must show and never run.
fn hostile(field: &str) -> Vec<u8> {
    format!("<script>document.title='owned'</script><b>{field}</b>").into_bytes()
}

/// The world's restricted SSH records for one visitor's session, made the
/// way its observer makes them.
fn session() -> Vec<SshRecord> {
    let connection = ConnInfo {
        id: Some(1),
        local: Some(SocketAddr::from(([203, 0, 113, 10], 22))),
        peer: Some(SocketAddr::from((VISITOR, 50022))),
        ..ConnInfo::default()
    };
    let context = Context {
        connection: &connection,
        now: Instant::ZERO,
    };
    let request = |request| {
        Event::Connection(connection::Message::ChannelRequest {
            recipient: 0,
            want_reply: true,
            request,
        })
    };
    [
        Event::Authentication {
            request: auth::Request {
                user: "root".into(),
                service: "ssh-connection".into(),
                method: auth::Method::Password {
                    password: hostile("password"),
                    new_password: Some(hostile("new-password")),
                },
            },
            verified: false,
        },
        Event::AuthenticationResponses(vec![hostile("answer")]),
        request(connection::SessionRequest::Exec(hostile("exec"))),
        request(connection::SessionRequest::Env {
            name: b"TOKEN".to_vec(),
            value: hostile("env"),
        }),
        Event::Input {
            channel: 0,
            data: [hostile("input"), b"\r".to_vec()].concat(),
        },
        Event::Output {
            channel: 0,
            stderr: false,
            data: hostile("output"),
        },
    ]
    .iter()
    .map(|event| SshRecord::new(&context, event, Instant::ZERO).unwrap())
    .collect()
}

#[test]
fn restricted_evidence_is_private_and_the_dashboard_shows_it_as_text() {
    let evidence = Evidence::restricted();
    let sink = evidence.sink();
    let observe = |observation| {
        assert!(sink.observation(Observed {
            observation,
            packet: None,
        }));
    };
    for (n, ssh) in session().into_iter().enumerate() {
        observe(Observation::Ssh {
            at_us: n as u64,
            ssh,
        });
    }
    observe(Observation::Segment {
        at_us: 10,
        attachment: Arc::from("internet"),
        src: SocketAddr::from((VISITOR, 50080)),
        dst: SocketAddr::from(([203, 0, 113, 10], 8081)),
        flags: Flags(0x18),
        seq: 1,
        options: Vec::new(),
        options_fault: None,
        mptcp: Vec::new(),
        payload: Payload::Kept(Hex(hostile("payload"))),
    });
    let written = evidence.finish();

    // The log and captures are the writer's alone.
    let owner = fs::metadata(written.directory()).unwrap().uid();
    let files: Vec<_> = fs::read_dir(written.directory())
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .collect();
    assert!(!files.is_empty());
    for file in &files {
        let metadata = fs::metadata(file).unwrap();
        assert_eq!(
            metadata.permissions().mode() & 0o777,
            0o600,
            "{}",
            file.display()
        );
        assert_eq!(metadata.uid(), owner, "{}", file.display());
    }

    // The log keeps every byte the visitor sent.
    let lines = written.lines();
    assert!(lines.iter().all(|line| line.restricted_evidence));
    let password = lines.iter().find_map(|line| match &line.event.record {
        Record::Observation(Observed {
            observation: Observation::Ssh { ssh, .. },
            ..
        }) => match &ssh.fact {
            fictionet_extras::ssh::honeypot::Fact::Authentication {
                credential: fictionet_extras::ssh::honeypot::Credential::Password { password, .. },
                ..
            } => password.clone(),
            _ => None,
        },
        _ => None,
    });
    assert_eq!(password, Some(hostile("password")));

    // The dashboard reads the stored log as the service does when it
    // restarts, and draws the visitor's page in a browser.
    let (mut board, view) = Dashboard::new();
    read_log(written.directory(), |line| {
        board.record(&line, &mut Vec::new())
    })
    .unwrap();
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let address = listener.local_addr().unwrap();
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
    // Every field the visitor sent is on its timeline, as text,
    for field in [
        "password",
        "new-password",
        "answer",
        "exec",
        "env",
        "input",
        "output",
        "payload",
    ] {
        assert!(
            page.contains(&format!(
                "&lt;script&gt;document.title='owned'&lt;/script&gt;&lt;b&gt;{field}&lt;/b&gt;"
            )),
            "{field}: {page}"
        );
    }
    // with the keystroke that ended the line written out,
    assert!(page.contains("&lt;b&gt;input&lt;/b&gt;\\r"), "{page}");
    // and none of it as elements: the script did not run.
    assert!(page.contains("<title>Honeypot</title>"), "{page}");
    assert!(!page.contains("<script>document.title"), "{page}");
    assert!(!page.contains("<b>"), "{page}");
}

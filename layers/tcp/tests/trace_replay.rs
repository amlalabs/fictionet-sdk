//! The native replay check of the clause checker's traces (feature
//! `trace`): every trace in `CLAUSE_TRACE_RAW` is replayed through this
//! crate's host (`trace::replay`), each line written again from what the
//! host answers. The lines that come back the same, from the first up to
//! the first that does not, are written to `CLAUSE_TRACE_OUT` under the same
//! name: that prefix is a run the native host makes from its inputs alone.
//! `SUMMARY.tsv` there lists every trace with how many lines came back the
//! same and the first that did not. Without `CLAUSE_TRACE_RAW` the test
//! records and replays one run of its own.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::fmt::Write as _;
use std::path::Path;

use fictionet_core::Address;
use fictionet_interface_streams::tcp::{TcpBound, TcpHostAnswer, TcpHostCall, TcpName, TcpSetting};
use fictionet_layer_tcp::trace::replay::{Heap, replay};
use fictionet_layer_tcp::{Arenas, Config, Conn, NO_RESET, RESETS, Run, Tcp, layout, runs_for};

mod wire;

fn host(seed: u32) -> Tcp<Heap> {
    let config = Config {
        connections: 1,
        receive_bytes: 2048,
        send_bytes: 2048,
        runs: runs_for(2048),
        early_runs: 4,
        resets: RESETS,
    };
    let need = layout(&config);
    let rows = (0..need.rows)
        .map(|_| {
            Conn::closed(
                vec![0; need.receive_bytes],
                vec![0; need.send_bytes],
                vec![Run::EMPTY; need.early],
                vec![Run::EMPTY; need.runs],
            )
        })
        .collect();
    let mut key = [0; 32];
    key[..4].copy_from_slice(&seed.to_le_bytes());
    Tcp::new(
        &config,
        Arenas {
            rows,
            owed: vec![NO_RESET; need.owed],
        },
        key,
    )
    .expect("fits")
}

/// SEND of `data`, written in the send room of `name`'s connection.
fn send(host: &mut Tcp<Heap>, name: TcpName, now: u64, data: &[u8]) {
    let (room, _) = host.send_room(name).expect("the send room");
    room[..data.len()].copy_from_slice(data);
    let answer = host.host_call(
        now,
        TcpHostCall::SendWritten {
            name,
            count: data.len(),
            urgent: false,
        },
    );
    assert_eq!(answer, TcpHostAnswer::Taken);
}

/// Every segment either host sends at `now`, until none goes.
fn settle(x: &mut Tcp<Heap>, y: &mut Tcp<Heap>, now: u64) {
    while wire::moved(x, y, now) | wire::moved(y, x, now) {}
}

/// One run of two hosts, through host calls and the network side.
fn own_run(dir: &Path) {
    let (a, b) = (0x0a00_0001u32, 0x0a00_0002u32);
    let mut x = host(1);
    let mut y = host(2);
    let TcpHostAnswer::Named(ny) = y.host_call(
        1,
        TcpHostCall::OpenPassive {
            row: 0,
            local_port: 80,
            bound: TcpBound::Any,
        },
    ) else {
        panic!("listen")
    };
    let TcpHostAnswer::Named(nx) = x.host_call(
        1,
        TcpHostCall::OpenActive {
            row: 0,
            local_address: Address::V4(a.to_be_bytes()),
            local_port: 5000,
            remote_address: Address::V4(b.to_be_bytes()),
            remote_port: 80,
        },
    ) else {
        panic!("connect")
    };
    for now in 1..5 {
        settle(&mut x, &mut y, now);
    }
    for setting in [
        TcpSetting::Nagle(false),
        TcpSetting::KeepAliveIntvlMs(80),
        TcpSetting::KeepAliveProbes(3),
    ] {
        assert_eq!(
            x.host_call(5, TcpHostCall::Set { name: nx, setting }),
            TcpHostAnswer::Taken
        );
    }
    send(&mut x, nx, 5, b"hello, row");
    send(&mut x, nx, 5, b"abc");
    for now in 5..400 {
        settle(&mut x, &mut y, now);
    }
    let r = y.host_call(
        400,
        TcpHostCall::ReceiveRead {
            name: ny,
            count: 64,
        },
    );
    assert_eq!(r, TcpHostAnswer::Received(13));
    assert_eq!(
        x.host_call(400, TcpHostCall::Close { name: nx }),
        TcpHostAnswer::Taken
    );
    for now in 400..800 {
        settle(&mut x, &mut y, now);
    }
    drop((x, y));
    let mut all = String::new();
    let mut n = 0;
    for e in std::fs::read_dir(dir).expect("the traces") {
        let p = e.expect("an entry").path();
        let mine = p
            .file_name()
            .is_some_and(|n| n.to_string_lossy().starts_with("trace_replay."));
        if !mine {
            continue;
        }
        let text = std::fs::read_to_string(&p).expect("a trace");
        let r = replay(&text);
        assert_eq!(r.differs, None, "{}", p.display());
        assert!(r.same > 100, "{}", p.display());
        all.push_str(&text);
        n += 1;
    }
    assert_eq!(n, 2);
    for line in [
        "set 0 1 nagle 0",
        "set 0 1 keepaliveintvl 80",
        "set 0 1 keepaliveprobes 3",
        "sw 0 1 10 0",
        "sw 0 1 3 0",
        "cl 0 1",
    ] {
        assert!(all.contains(line), "{line}");
    }
}

#[test]
fn native_replay() {
    let Some(raw) = std::env::var_os("CLAUSE_TRACE_RAW") else {
        // CLAUSE_TRACE_DIR is read once per process: this test runs alone
        // (`--test trace_replay`) with it set by the caller, or not at all.
        if let Some(dir) = std::env::var_os("CLAUSE_TRACE_DIR") {
            own_run(Path::new(&dir));
        }
        return;
    };
    let out = std::env::var_os("CLAUSE_TRACE_OUT").expect("CLAUSE_TRACE_OUT");
    let (raw, out) = (Path::new(&raw), Path::new(&out));
    std::fs::create_dir_all(out).expect("the output directory");
    let mut names: Vec<_> = std::fs::read_dir(raw)
        .expect("the raw traces")
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().is_some_and(|x| x == "trace"))
        .collect();
    names.sort();
    let mut summary =
        String::from("trace\tlines\tsame\tfirst_differing_line\trecorded\treplayed\tstopped\n");
    let (mut runs, mut whole, mut steps, mut lines) = (0usize, 0usize, 0usize, 0usize);
    for p in &names {
        let text = std::fs::read_to_string(p).expect("a trace");
        let r = replay(&text);
        let name = p
            .file_name()
            .expect("a name")
            .to_string_lossy()
            .into_owned();
        let stopped = std::fs::read_to_string(p.with_extension("stopped")).unwrap_or_default();
        lines += r.lines;
        if r.same >= 2 {
            let kept: Vec<&str> = text
                .lines()
                .filter(|l| !l.is_empty())
                .take(r.same)
                .collect();
            let mut body = kept.join("\n");
            body.push('\n');
            std::fs::write(out.join(&name), body).expect("the trace");
            runs += 1;
            steps += r.same - 1;
        }
        if r.differs.is_none() {
            whole += 1;
        }
        let (at, recorded, again) = r.differs.clone().map_or(
            (String::new(), String::new(), String::new()),
            |(a, x, y)| {
                (
                    a.to_string(),
                    x.chars().take(300).collect(),
                    y.chars().take(300).collect(),
                )
            },
        );
        let _ = writeln!(
            summary,
            "{name}\t{}\t{}\t{at}\t{recorded}\t{again}\t{}",
            r.lines,
            r.same,
            stopped.trim()
        );
    }
    std::fs::write(out.join("SUMMARY.tsv"), summary).expect("the summary");
    println!(
        "clause traces: {} recorded, {whole} replayed whole; {runs} runs and {steps} steps kept (of {} lines)",
        names.len(),
        lines.saturating_sub(names.len())
    );
}

//! User calls and per-connection settings across return to LISTEN,
//! retransmission timeout limits, and RECEIVE refusal.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::FireTimers;
use crate::common::Opens;
use fictionet_core::Address;
use fictionet_core::layer::{Layer, Pulled};
use fictionet_interface_streams::Notice;
use fictionet_interface_streams::tcp::{
    TcpBound, TcpHopLimit, TcpHostAnswer, TcpHostCall, TcpName, TcpReport, TcpSetting,
};
use fictionet_layer_tcp::{
    Arenas, Config, Conn, Ends, Memory, NO_RESET, Nagle, Owed, RESETS, Run, State, Syns, Tcp,
    layout,
};
use fictionet_proto_tcp::segment::Network;

struct Heap;

impl Memory for Heap {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = Vec<Owed>;
}

type Host = Tcp<Heap>;

const A_IP: u32 = 0x0a00_0001;
const B_IP: u32 = 0x0a00_0002;

fn make_host(rows: usize, seed: u32) -> Host {
    let config = Config {
        connections: rows,
        receive_bytes: 4096,
        send_bytes: 4096,
        runs: 8,
        early_runs: 8,
        resets: RESETS,
    };
    let need = layout(&config);
    let rows_vec = (0..need.rows)
        .map(|_| {
            Conn::closed(
                vec![0; need.receive_bytes],
                vec![0; need.send_bytes],
                vec![Run::EMPTY; need.early],
                vec![Run::EMPTY; need.runs],
            )
        })
        .collect();
    let mut key = [0u8; 32];
    key[..4].copy_from_slice(&seed.to_le_bytes());
    Tcp::new(
        &config,
        Arenas {
            rows: rows_vec,
            owed: vec![NO_RESET; need.owed],
        },
        key,
    )
    .expect("arenas fit layout")
}

fn settle(a: &mut Host, b: &mut Host, now: u64) {
    let mut out = vec![0u8; 1600];
    loop {
        let mut moved = false;
        while let Some(w) = crate::common::pull(a, &mut out, now) {
            let _ = b.take(&w.1, &out[..w.0], Syns::Taken, now);
            moved = true;
        }
        while let Some(w) = crate::common::pull(b, &mut out, now) {
            let _ = a.take(&w.1, &out[..w.0], Syns::Taken, now);
            moved = true;
        }
        if !moved {
            break;
        }
    }
}

fn ends_ab(local_port: u16) -> Ends {
    Ends {
        network: Network::V4 {
            source: A_IP,
            destination: B_IP,
        },
        local_port,
        remote_port: 80,
    }
}

/// A host call; a SEND's `data` is written at the start of the send room
/// first, and the SEND is of all of it.
fn call(h: &mut Host, now: u64, c: TcpHostCall, data: &[u8]) -> TcpHostAnswer {
    let c = match c {
        TcpHostCall::SendWritten { name, urgent, .. } => {
            let (first, second) = h.send_room(name).unwrap_or_default();
            let a = first.len().min(data.len());
            first[..a].copy_from_slice(&data[..a]);
            let b = second.len().min(data.len() - a);
            second[..b].copy_from_slice(&data[a..a + b]);
            TcpHostCall::SendWritten {
                name,
                count: data.len(),
                urgent,
            }
        }
        c => c,
    };
    h.host_call(now, c)
}

fn listen(h: &mut Host, now: u64) -> TcpName {
    let TcpHostAnswer::Named(n) = call(
        h,
        now,
        TcpHostCall::OpenPassive {
            row: 0,
            local_port: 80,
            bound: TcpBound::Any,
        },
        &[],
    ) else {
        panic!("passive OPEN refused");
    };
    n
}

/// A setting
/// made on the listener's name in SYN-RECEIVED persists across `listen_again`
/// onto the next connection on that listener.
#[test]
fn setting_made_in_syn_received_persists_across_return_to_listen() {
    let mut b = make_host(1, 2);
    let nb = listen(&mut b, 0);

    let mut a = make_host(1, 1);
    a.connect(0, ends_ab(10000), 1).expect("connect");
    let mut out = vec![0u8; 1600];
    let (n, net) = crate::common::pull(&mut a, &mut out, 1).expect("A's SYN");
    let _ = b.take(&net, &out[..n], Syns::Taken, 1);
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);

    assert_eq!(
        call(
            &mut b,
            2,
            TcpHostCall::Set {
                name: nb,
                setting: TcpSetting::Nagle(false),
            },
            &[],
        ),
        TcpHostAnswer::Taken
    );

    let (n, net) = crate::common::pull(&mut b, &mut out, 3).expect("B's SYN,ACK");
    let mut stranger = make_host(1, 9);
    let _ = stranger.take(&net, &out[..n], Syns::Taken, 3);
    let (n, net) = crate::common::pull(&mut stranger, &mut out, 3).expect("the stranger's RST");
    let _ = b.take(&net, &out[..n], Syns::Taken, 3);
    assert_eq!(b.rows[0].incarnation.state, State::Listen);

    let mut c = make_host(1, 3);
    c.connect(0, ends_ab(10001), 4).expect("connect");
    settle(&mut c, &mut b, 4);
    assert_eq!(b.rows[0].incarnation.state, State::Established);
    assert_eq!(b.rows[0].generation, nb.generation);
    assert_eq!(b.rows[0].settings.nagle, Nagle::Off);

    assert_eq!(
        call(
            &mut b,
            5,
            TcpHostCall::SendWritten {
                name: nb,
                count: 0,
                urgent: false,
            },
            &[1; 1000],
        ),
        TcpHostAnswer::Taken
    );
    let (n, _) = crate::common::pull(&mut b, &mut out, 5).expect("the 1000 octets");
    assert_eq!(n, 20 + 1000);
    assert_eq!(
        call(
            &mut b,
            5,
            TcpHostCall::SendWritten {
                name: nb,
                count: 0,
                urgent: false,
            },
            &[2; 10],
        ),
        TcpHostAnswer::Taken
    );
    let short = crate::common::pull(&mut b, &mut out, 5).map(|(n, _)| n);
    assert_eq!(
        short,
        Some(20 + 10),
        "Nagle off persisted across listen_again, so short segment goes immediately"
    );
}

/// R2 is greater than R1 (RFC 9293 section 3.8.3 (c)): an R2 time shorter
/// than R1 closes only once the time has passed and R1 plus one timeouts
/// have occurred, so the negative advice and the report owed at R1 come first.
#[test]
fn r2_set_below_r1_closes_after_r1_plus_one_timeouts() {
    let mut a = make_host(1, 1);
    let mut b = make_host(1, 2);
    let _ = listen(&mut b, 0);
    let TcpHostAnswer::Named(na) = call(
        &mut a,
        0,
        TcpHostCall::OpenActive {
            row: 0,
            local_address: Address::v4(A_IP),
            local_port: 10000,
            remote_address: Address::v4(B_IP),
            remote_port: 80,
        },
        &[],
    ) else {
        panic!("active OPEN refused");
    };
    settle(&mut a, &mut b, 0);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert_eq!(
        call(
            &mut a,
            0,
            TcpHostCall::Set {
                name: na,
                setting: TcpSetting::R2Ms(2000),
            },
            &[],
        ),
        TcpHostAnswer::Taken
    );
    assert_eq!(a.rows[0].settings.r2_ms, 2000, "R2 is the value set");
    assert_eq!(
        call(
            &mut a,
            0,
            TcpHostCall::SendWritten {
                name: na,
                count: 0,
                urgent: false,
            },
            &[7; 100],
        ),
        TcpHostAnswer::Taken
    );
    let mut out = vec![0u8; 1600];
    let mut reports = Vec::new();
    let mut sends = 0;
    let mut t = 0;
    let mut closed_at = None;
    let mut advice = Vec::new();
    while t <= 600_000 && closed_at.is_none() {
        a.fire_timers(t);
        while crate::common::take_advice(&mut a) {
            advice.push((t, sends));
        }
        while crate::common::pull(&mut a, &mut out, t).is_some() {
            sends += 1;
        }
        while let Pulled::Up(Notice::Report(r)) = a.pull_report() {
            reports.push(r.report);
        }
        if a.rows[0].incarnation.state == State::Closed {
            closed_at = Some(t);
        }
        t += 10;
    }
    while let Pulled::Up(Notice::Report(r)) = a.pull_report() {
        reports.push(r.report);
    }
    let closed_at = closed_at.expect("R2 closes the connection");
    assert_eq!(
        closed_at, 15_000,
        "close on the fourth timeout, the first after R1, once R2 time has elapsed"
    );
    assert_eq!(
        sends, 4,
        "original data and three retransmissions preceded the final timeout"
    );
    assert_eq!(
        a.rows[0].incarnation.retrans.retransmissions,
        fictionet_layer_tcp::R1_RETRANSMISSIONS + 1
    );
    assert_eq!(
        advice.first(),
        Some(&(7_000, 3)),
        "negative advice at R1, before the third retransmission"
    );
    assert_eq!(
        reports,
        [TcpReport::ExcessiveRetransmission, TcpReport::Aborted]
    );
}

/// Control: return to LISTEN without a setting keeps Nagle on.
#[test]
fn return_to_listen_without_a_setting_keeps_nagle_on() {
    let mut b = make_host(1, 2);
    let nb = listen(&mut b, 0);
    let mut a = make_host(1, 1);
    a.connect(0, ends_ab(10000), 1).expect("connect");
    let mut out = vec![0u8; 1600];
    let (n, net) = crate::common::pull(&mut a, &mut out, 1).expect("A's SYN");
    let _ = b.take(&net, &out[..n], Syns::Taken, 1);
    let (n, net) = crate::common::pull(&mut b, &mut out, 3).expect("B's SYN,ACK");
    let mut stranger = make_host(1, 9);
    let _ = stranger.take(&net, &out[..n], Syns::Taken, 3);
    let (n, net) = crate::common::pull(&mut stranger, &mut out, 3).expect("the stranger's RST");
    let _ = b.take(&net, &out[..n], Syns::Taken, 3);
    assert_eq!(b.rows[0].incarnation.state, State::Listen);
    let mut c = make_host(1, 3);
    c.connect(0, ends_ab(10001), 4).expect("connect");
    settle(&mut c, &mut b, 4);
    let send = |b: &mut Host, data: &[u8]| {
        call(
            b,
            5,
            TcpHostCall::SendWritten {
                name: nb,
                count: 0,
                urgent: false,
            },
            data,
        )
    };
    assert_eq!(send(&mut b, &[1; 1000]), TcpHostAnswer::Taken);
    assert!(crate::common::pull(&mut b, &mut out, 5).is_some());
    assert_eq!(send(&mut b, &[2; 10]), TcpHostAnswer::Taken);
    assert!(
        crate::common::pull(&mut b, &mut out, 5).is_none(),
        "Nagle holds the 10 octets"
    );
}

/// RFC 9293 3.10.3 CLOSED STATE: RECEIVE on a CLOSED row is refused
/// by the host call, and a setting on a CLOSED row is refused too.
#[test]
fn receive_after_the_connection_ended_is_refused_on_every_call_path() {
    use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall};
    use fictionet_layer_tcp::Bound;
    let mut a = make_host(1, 1);
    let mut b = make_host(1, 2);
    b.listen(0, 80, Bound::Any).expect("listen");
    let na = a.connect(0, ends_ab(10000), 0).expect("connect");
    settle(&mut a, &mut b, 0);
    assert_eq!(crate::common::row_send(&mut b, 0, &[3; 10]).unwrap(), 10);
    b.rows[0].close().unwrap();
    settle(&mut a, &mut b, 1);
    assert_eq!(a.rows[0].incarnation.state, State::CloseWait);
    a.rows[0].close().unwrap();
    settle(&mut a, &mut b, 2);
    assert_eq!(a.rows[0].incarnation.state, State::Closed);
    let got = a.host_call(
        3,
        TcpHostCall::ReceiveRead {
            name: na,
            count: 10,
        },
    );
    assert!(
        !matches!(got, TcpHostAnswer::Received(_)),
        "RECEIVE on a CLOSED connection was taken via host_call"
    );
    let set_closed = a.host_call(
        3,
        TcpHostCall::Set {
            name: na,
            setting: TcpSetting::Nagle(false),
        },
    );
    assert!(
        !matches!(set_closed, TcpHostAnswer::Taken),
        "a setting on a CLOSED connection was taken"
    );
}

/// Hop limit set in SYN-RECEIVED persists across return to LISTEN.
#[test]
fn ttl_set_in_syn_received_persists_across_return_to_listen() {
    let mut b = make_host(1, 2);
    let nb = listen(&mut b, 0);
    let mut a = make_host(1, 1);
    a.connect(0, ends_ab(10000), 1).expect("connect");
    let mut out = vec![0u8; 1600];
    let (n, net) = crate::common::pull(&mut a, &mut out, 1).expect("A's SYN");
    let _ = b.take(&net, &out[..n], Syns::Taken, 1);
    assert_eq!(
        call(
            &mut b,
            2,
            TcpHostCall::Set {
                name: nb,
                setting: TcpSetting::HopLimit(TcpHopLimit::Set(10)),
            },
            &[],
        ),
        TcpHostAnswer::Taken
    );
    let (n, net) = crate::common::pull(&mut b, &mut out, 3).expect("B's SYN,ACK");
    let mut stranger = make_host(1, 9);
    let _ = stranger.take(&net, &out[..n], Syns::Taken, 3);
    let (n, net) = crate::common::pull(&mut stranger, &mut out, 3).expect("the stranger's RST");
    let _ = b.take(&net, &out[..n], Syns::Taken, 3);
    assert_eq!(b.rows[0].incarnation.state, State::Listen);
    let mut c = make_host(1, 3);
    c.connect(0, ends_ab(10001), 4).expect("connect");
    let (n, net) = crate::common::pull(&mut c, &mut out, 4).expect("C's SYN");
    let _ = b.take(&net, &out[..n], Syns::Taken, 4);
    let hdr = b.prepare(4).expect("B's SYN,ACK");
    assert_eq!(
        hdr.requested.hop_limit,
        Some(10),
        "hop limit set on listener name persists across listen_again"
    );
}

/// RFC 1122 4.2.3.5: R1 is counted per stall. A processed zero-window ACK of
/// SND.UNA restarts the stall (with no zero-window probe running), so a later
/// R1 crossing in the new stall is reported again.
#[test]
fn zero_window_ack_restarts_the_stall_and_r1_is_reported_again() {
    use fictionet_proto_tcp::segment::{self, Outgoing, Summary};
    let mut a = make_host(1, 1);
    let mut b = make_host(1, 2);
    let _ = listen(&mut b, 0);
    let TcpHostAnswer::Named(na) = call(
        &mut a,
        0,
        TcpHostCall::OpenActive {
            row: 0,
            local_address: Address::v4(A_IP),
            local_port: 10000,
            remote_address: Address::v4(B_IP),
            remote_port: 80,
        },
        &[],
    ) else {
        panic!("active OPEN refused");
    };
    settle(&mut a, &mut b, 0);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert_eq!(
        call(
            &mut a,
            0,
            TcpHostCall::SendWritten {
                name: na,
                count: 0,
                urgent: false,
            },
            &[7; 100],
        ),
        TcpHostAnswer::Taken
    );
    let mut out = vec![0u8; 1600];
    // Every segment A sends is lost until A reports R1, then once more.
    let mut stall = |a: &mut Host, from: u64| {
        let mut t = from;
        while t <= from + 60_000 {
            a.fire_timers(t);
            while crate::common::pull(a, &mut out, t).is_some() {}
            while let Pulled::Up(Notice::Report(r)) = a.pull_report() {
                if r.report == TcpReport::ExcessiveRetransmission {
                    return Some(t);
                }
            }
            t += 10;
        }
        None
    };
    let first = stall(&mut a, 0).expect("R1 reported in the first stall");
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    // B acknowledges nothing new and closes its window, then opens it.
    let b_to_a = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let ack = |window: u16| {
        let seg = Outgoing {
            source_port: 80,
            destination_port: 10000,
            sequence: fictionet_layer_tcp::wire(b.rows[0].incarnation.send.next),
            acknowledgment: fictionet_layer_tcp::wire(b.rows[0].incarnation.recv.next),
            flags: 0x10,
            window,
            urgent: 0,
            options: Summary::absent(),
        };
        let header = segment::encode(&b_to_a, &seg, &[]).expect("fits");
        header.bytes[..header.len as usize].to_vec()
    };
    let at = first + 10;
    let _ = a.take(&b_to_a, &ack(0), Syns::Taken, at);
    assert_eq!(a.rows[0].incarnation.send.window, 0);
    assert_eq!(
        a.rows[0].incarnation.retrans.probe_since,
        fictionet_layer_tcp::FAR,
        "the peer closed its window before the first probe"
    );
    assert_eq!(a.rows[0].incarnation.retrans.retransmissions, 0);
    let _ = a.take(&b_to_a, &ack(65535), Syns::Taken, at);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert!(
        stall(&mut a, at).is_some(),
        "the new stall reached R1 again and was not reported"
    );
}

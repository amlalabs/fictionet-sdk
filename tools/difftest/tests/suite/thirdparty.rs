//! Third-party bugs the DST campaign found, each reduced to one smoltcp
//! (or lwIP, with `--features lwip`) host driven segment by segment (the
//! peer's segments are written here, no link, no harness clock). Each test
//! asserts what the RFCs require, so it fails while the bug is present:
//! run with `cargo test -p fictionet-difftest [--features lwip] --test
//! thirdparty -- --ignored` (the lwIP abort test alone: it ends the
//! process).
#![allow(missing_docs)]

use fictionet_difftest::scenarios::{SUBJECT_MAC, subject_host};
use fictionet_difftest::smol;
use fictionet_difftest::stack::{Stack, TcpOptions, TcpState};
use fictionet_difftest::wire::{self, Packet, Segment, Tcp, Transport, flag};
use fictionet_difftest_guest::{GUEST_MAC, GUEST_V4};

const PORT: u16 = 1000;
const PEER_PORT: u16 = 2000;
const PEER_ISN: u32 = 100;

/// One host at 10.0.0.1 and the peer's side written by hand.
struct Rig {
    host: Box<dyn Stack>,
    now: i64,
    socket: usize,
    /// smoltcp's ISN, from its SYN,ACK.
    iss: u32,
}

impl Rig {
    /// `host` with one socket of `tx`/`rx` buffers, the peer's link
    /// address already known (so no segment waits for ARP).
    fn on(mut host: Box<dyn Stack>, rx: usize, tx: usize) -> Self {
        let options = TcpOptions {
            rx_bytes: rx,
            tx_bytes: tx,
            nagle: false,
            ..TcpOptions::default()
        };
        let socket = host.tcp_socket(&options);
        host.receive(wire::build_arp_reply(
            GUEST_MAC,
            GUEST_V4,
            SUBJECT_MAC,
            [10, 0, 0, 1],
        ));
        host.poll(0, &mut Vec::new());
        Self {
            host,
            now: 0,
            socket,
            iss: 0,
        }
    }

    /// A listening smoltcp socket with `tx`/`rx` buffers.
    fn listen(rx: usize, tx: usize) -> Self {
        let mut rig = Self::on(Box::new(smol::Host::new(&subject_host(1), 0)), rx, tx);
        rig.host.tcp_listen(rig.socket, PORT).expect("listen");
        rig
    }

    /// Delivers one peer segment and runs the host; gives what it sent.
    fn send(&mut self, seq: u32, ack: u32, flags: u8, window: u16, len: usize) -> Vec<Tcp> {
        self.send_with(seq, ack, flags, window, len, Vec::new())
    }

    /// `send` with TCP options (encoded).
    fn send_with(
        &mut self,
        seq: u32,
        ack: u32,
        flags: u8,
        window: u16,
        len: usize,
        options: Vec<u8>,
    ) -> Vec<Tcp> {
        let segment = Segment {
            sport: PEER_PORT,
            dport: PORT,
            seq,
            ack,
            flags,
            window,
            options,
            payload: vec![7; len],
            ..Segment::default()
        };
        let frame = wire::build_tcp4((GUEST_MAC, SUBJECT_MAC), GUEST_V4, [10, 0, 0, 1], &segment);
        self.host.receive(frame);
        self.run(self.now)
    }

    /// Runs the host up to `until` us, answering ARP; gives its TCP segments.
    fn run(&mut self, until: i64) -> Vec<Tcp> {
        let mut seen = Vec::new();
        loop {
            let mut again = false;
            let mut out = Vec::new();
            self.host.poll(self.now, &mut out);
            for f in out {
                match wire::parse(&f).map(|f| f.packet) {
                    Some(Packet::Arp { op: 1, .. }) => {
                        self.host.receive(wire::build_arp_reply(
                            GUEST_MAC,
                            GUEST_V4,
                            SUBJECT_MAC,
                            [10, 0, 0, 1],
                        ));
                        again = true;
                    }
                    Some(Packet::Ip(ip)) => {
                        if let Transport::Tcp(t) = ip.transport {
                            seen.push(t);
                        }
                    }
                    _ => {}
                }
            }
            match self.host.poll_at(self.now) {
                _ if again => {}
                Some(t) if t <= self.now => {}
                Some(t) if t <= until => self.now = t,
                _ => break,
            }
        }
        self.now = until.max(self.now);
        seen
    }

    /// SYN (no options, window `window`), then the ACK of the SYN,ACK.
    fn establish(&mut self, window: u16) {
        let answer = self.send(PEER_ISN, 0, flag::SYN, window, 0);
        let syn_ack = answer
            .iter()
            .find(|t| t.flags & flag::SYN != 0)
            .expect("a SYN,ACK");
        self.iss = syn_ack.seq;
        self.send(PEER_ISN + 1, self.iss + 1, flag::ACK, window, 0);
        assert_eq!(self.host.tcp_state(self.socket), TcpState::Established);
    }
}

fn data(segments: &[Tcp]) -> Vec<(u32, usize)> {
    segments
        .iter()
        .filter(|t| !t.payload.is_empty())
        .map(|t| (t.seq, t.payload.len()))
        .collect()
}

/// SM-SKIP (seed 1404586): an ACK of data that is queued but not yet sent
/// is taken as acknowledging it. RFC 9293 3.10.7.4: "If the ACK acks
/// something not yet sent (SEG.ACK > SND.NXT), then send an ACK, drop the
/// segment, and return." smoltcp 0.14.0 bounds SEG.ACK by the whole send
/// buffer (`socket/tcp.rs:1673`), drops the octets from it and moves
/// SND.NXT past them, so they never leave.
#[test]
#[ignore = "smoltcp 0.14.0 bug SM-SKIP: fails while present"]
fn an_ack_of_unsent_data_skips_nothing() {
    let mut rig = Rig::listen(4096, 8192);
    rig.establish(100);
    assert_eq!(rig.host.tcp_send(rig.socket, &[1; 5000]), 5000);
    let first = data(&rig.run(rig.now));
    assert_eq!(first, vec![(rig.iss + 1, 100)], "the 100-octet window");
    // SND.NXT = ISS+101; SEG.ACK 1000 past it, within the queued data.
    let forged = data(&rig.send(PEER_ISN + 1, rig.iss + 1101, flag::ACK, 1000, 0));
    let relative: Vec<_> = forged
        .iter()
        .map(|(seq, len)| (seq.wrapping_sub(rig.iss), *len))
        .collect();
    assert!(
        forged.is_empty(),
        "an ACK of unsent data must draw an ACK only; sent (seq - ISS, len) {relative:?}"
    );
    let next = data(&rig.send(PEER_ISN + 1, rig.iss + 101, flag::ACK, 1000, 0));
    assert_eq!(
        next.first().map(|d| d.0),
        Some(rig.iss + 101),
        "data resumes at SND.NXT, not past the forged ACK: {next:?}"
    );
}

/// SM-CLOSE (seed 9106688): CLOSE in SYN-RECEIVED. RFC 9293 3.10.4: "If no
/// SENDs have been issued and there is no pending data to send, then form
/// a FIN segment and send it, and enter FIN-WAIT-1 state". smoltcp 0.14.0
/// enters FIN-WAIT-1 at once, takes the handshake's ACK (ACK = ISS+1) as
/// the ACK of its FIN, and never sends one.
#[test]
#[ignore = "smoltcp 0.14.0 bug SM-CLOSE: fails while present"]
fn close_in_syn_received_sends_a_fin() {
    let mut rig = Rig::listen(4096, 4096);
    let answer = rig.send(PEER_ISN, 0, flag::SYN, 4096, 0);
    rig.iss = answer
        .iter()
        .find(|t| t.flags & flag::SYN != 0)
        .expect("a SYN,ACK")
        .seq;
    rig.host.tcp_close(rig.socket);
    let mut sent = rig.run(rig.now);
    sent.extend(rig.send(PEER_ISN + 1, rig.iss + 1, flag::ACK, 4096, 0));
    sent.extend(rig.run(rig.now + 5_000_000));
    assert!(
        sent.iter().any(|t| t.flags & flag::FIN != 0),
        "no FIN in 5 s; state {:?}; sent {sent:?}",
        rig.host.tcp_state(rig.socket)
    );
}

/// Window 500, 500 octets sent, the update, then the next 500 lost: with
/// no stale ACK after the update, smoltcp resends (the control for the
/// test below).
fn lost_after_update(stale_zero: bool) -> Vec<Tcp> {
    let mut rig = Rig::listen(4096, 8192);
    rig.establish(500);
    assert_eq!(rig.host.tcp_send(rig.socket, &[1; 2000]), 2000);
    assert_eq!(data(&rig.run(rig.now)), vec![(rig.iss + 1, 500)]);
    let acked = rig.iss + 501;
    // The pair for the first 500 octets, the update first, then (when
    // `stale_zero`) the stale window 0 the receiver sent before it.
    let sent = data(&rig.send(PEER_ISN + 1, acked, flag::ACK, 500, 0));
    assert_eq!(sent, vec![(acked, 500)], "the next 500 into the update");
    if stale_zero {
        rig.send(PEER_ISN + 1, acked, flag::ACK, 0, 0);
    }
    // That segment is lost: no ACK ever comes.
    rig.run(rig.now + 60_000_000)
}

#[test]
fn a_lost_segment_is_resent_without_a_stale_ack() {
    let later = lost_after_update(false);
    assert!(!later.is_empty(), "the control: smoltcp resends in 60 s");
}

/// SM-LOST / SM-ZW / SM-STALL (seeds 2111263, 9104957, 10002302): the
/// receiver answers a full window with two ACKs at one instant, window 0
/// then the update; the link delivers them the other way round, and the
/// segment sent into the update is lost. RFC 6298 5.1-5.7: the
/// retransmission timer keeps running while data is outstanding (and RFC
/// 9293 3.8.6.1: a zero window is probed). smoltcp 0.14.0 takes the stale
/// window 0 (`socket/tcp.rs:2068-2070`), its timeout sends nothing into
/// it and leaves no timer (`:2473-2512`), so the segment is never resent.
#[test]
#[ignore = "smoltcp 0.14.0 bug SM-LOST: fails while present"]
fn a_lost_segment_after_a_reordered_window_update_is_resent() {
    // Within 60 s the segment must be resent (or the zero window probed).
    let later = lost_after_update(true);
    assert!(
        !later.is_empty(),
        "nothing sent in 60 s with 500 octets outstanding"
    );
}

/// SM-PANIC (seed 1300037 and 7 more with reused Linux guests): a SYN
/// arrives in SYN-SENT (simultaneous open) while smoltcp cannot send yet
/// (the peer's link address is unknown, so its own SYN never left).
/// smoltcp 0.14.0 enters SYN-RECEIVED with `remote_last_ack = SEG.SEQ`
/// (`socket/tcp.rs:1970`), one short of the RCV.NXT it just set, and
/// `remote_last_win = 0`; `poll_at` then asks `window_to_update`, whose
/// `last_ack + last_win - next_ack` (`:782`) is -1 and panics in
/// `wire/tcp.rs:73`. A crash is never allowed (RFC 9293 3.10.7.3 says to
/// answer with a SYN,ACK).
#[test]
#[ignore = "smoltcp 0.14.0 bug SM-PANIC: fails while present"]
fn a_syn_in_syn_sent_before_arp_resolves_does_not_panic() {
    let mut host = smol::Host::new(&subject_host(1), 0);
    let socket = host.tcp_socket(&TcpOptions::default());
    host.tcp_connect(socket, "10.0.0.2:2000".parse().expect("address"), PORT)
        .expect("connect");
    // No ARP reply: the SYN waits for the peer's link address.
    let mut out = Vec::new();
    host.poll(0, &mut out);
    assert!(
        out.iter()
            .all(|f| matches!(wire::parse(f).map(|f| f.packet), Some(Packet::Arp { .. }))),
        "only ARP before the neighbor is known"
    );
    let syn = Segment {
        sport: PEER_PORT,
        dport: PORT,
        seq: PEER_ISN,
        flags: flag::SYN,
        window: 65535,
        ..Segment::default()
    };
    host.receive(wire::build_tcp4(
        (GUEST_MAC, SUBJECT_MAC),
        GUEST_V4,
        [10, 0, 0, 1],
        &syn,
    ));
    host.poll(1000, &mut Vec::new());
    assert_eq!(host.tcp_state(socket), TcpState::SynReceived);
    let _ = host.poll_at(1000);
}

/// An lwIP socket connecting from port 1000 to the peer's port 2000; gives
/// the rig with lwIP's ISS learned from its SYN.
#[cfg(feature = "lwip")]
fn lwip_connect(rx: usize, tx: usize) -> Rig {
    use fictionet_difftest::lwip;
    use fictionet_difftest::suite::Turns;
    // The test runs alone in its process (`super::alone`): its own turns.
    let host = lwip::Host::new(&subject_host(1), 0, &Turns::default());
    let mut rig = Rig::on(Box::new(host), rx, tx);
    rig.host
        .tcp_connect(rig.socket, "10.0.0.2:2000".parse().expect("address"), PORT)
        .expect("connect");
    let syn = rig.run(0);
    rig.iss = syn
        .iter()
        .find(|t| t.flags & flag::SYN != 0)
        .expect("a SYN")
        .seq;
    rig
}

/// LW-4 (seeds 5100472, 5102549): in SYN-SENT, an acceptable ACK (SEG.ACK
/// = ISS+1) without SYN, here the FIN,ACK of a peer that closes in
/// SYN-RECEIVED after its SYN,ACK was lost. RFC 9293 3.10.7.3 (SYN-SENT):
/// "fifth, if neither of the SYN or RST bits is set, then drop the segment
/// and return." lwIP (2.1.3 to master a33328d0ee) resets it
/// (`tcp_in.c:920-933`) and tears the connection down.
#[cfg(feature = "lwip")]
#[test]
#[ignore = "lwIP bug LW-4: fails while present"]
fn lwip_syn_sent_drops_an_acceptable_ack_without_syn() {
    super::alone(
        module_path!(),
        "lwip_syn_sent_drops_an_acceptable_ack_without_syn",
        || {
            let mut rig = lwip_connect(4096, 4096);
            let answer = rig.send(PEER_ISN + 1, rig.iss + 1, flag::FIN | flag::ACK, 4096, 0);
            assert!(
                answer.iter().all(|t| t.flags & flag::RST == 0),
                "an acceptable ACK without SYN in SYN-SENT must be dropped, not reset: {answer:?}"
            );
        },
    );
}

/// LW-1 and LW-2 (seeds 6102352, 6103062, 8100759, 8102418; 8006505):
/// while the largest window the peer ever offered is 0 or 1 octet,
/// `tcp_write` cuts segments at `pcb->mss`: `mss_local = MIN(pcb->mss,
/// snd_wnd_max / 2)` is 0 and falls back to `pcb->mss` (`tcp_out.c:420-421`).
/// Once the window grows (here to 100), `mss_local` is 50, below the
/// segment already queued, and the next write trips `LWIP_ASSERT("mss_local
/// is too small", ...)` (`tcp_out.c:489`; with an unsent segment that has
/// oversize, "inconsistent oversize vs. space", `:507`): the process aborts
/// (SIGABRT ends the process the test runs alone in).
#[cfg(feature = "lwip")]
#[test]
#[ignore = "lwIP bug LW-1: aborts the process while present; run alone"]
fn lwip_write_after_the_window_grows_from_one_octet_does_not_abort() {
    super::alone(
        module_path!(),
        "lwip_write_after_the_window_grows_from_one_octet_does_not_abort",
        || {
            let mut rig = lwip_connect(4096, 16384);
            // SYN,ACK: window 1, MSS 1460.
            rig.send_with(
                PEER_ISN,
                rig.iss + 1,
                flag::SYN | flag::ACK,
                1,
                0,
                vec![2, 4, 0x05, 0xb4],
            );
            assert_eq!(rig.host.tcp_state(rig.socket), TcpState::Established);
            let queued = rig.host.tcp_send(rig.socket, &[1; 1000]);
            assert!(queued > 0, "lwIP took the first write");
            rig.run(rig.now + 1000);
            // The window opens to 100 octets, acknowledging nothing new.
            rig.send(PEER_ISN + 1, rig.iss + 1, flag::ACK, 100, 0);
            let more = rig.host.tcp_send(rig.socket, &[2; 10]);
            rig.run(rig.now + 1000);
            assert!(more > 0, "lwIP took the second write");
        },
    );
}

/// LW-1 with lwIP's assertions compiled out (`--features lwip-noassert`):
/// the SYN,ACK offers window 1 and MSS 1460, lwIP takes a 1,000-octet
/// write, an ACK opens the window to 100 (`mss_local` becomes 50, below the
/// 1,000-octet segment queued), then a second write of `second` octets: the
/// place where `tcp_write` asserts `mss_local is too small`. Then the peer
/// offers `window` and acknowledges everything that arrives, for up to 200
/// rounds of 300 ms. Every IP packet lwIP sends is printed. Gives the
/// problems seen: a TCP segment over the MSS, an IP fragment, octets past
/// the window, a gap, octets resent with other content, and the stream not
/// both writes in order.
#[cfg(feature = "lwip-noassert")]
fn lwip_noassert_lw1(second: usize, window: u16) -> Vec<String> {
    let mut rig = lwip_connect(4096, 65535);
    let iss = rig.iss;
    let mut problems = Vec::new();
    let mut stream: Vec<u8> = Vec::new();
    let mut acked = iss.wrapping_add(1);
    let mut right_edge = 1usize;
    // Polls lwIP up to `until`, answering ARP; checks and prints each packet.
    let mut step = |rig: &mut Rig,
                    until: i64,
                    acked: u32,
                    right_edge: usize,
                    stream: &mut Vec<u8>| {
        loop {
            let mut again = false;
            let mut out = Vec::new();
            rig.host.poll(rig.now, &mut out);
            for f in out {
                let Some(frame) = wire::parse(&f) else {
                    continue;
                };
                match frame.packet {
                    Packet::Arp { op: 1, .. } => {
                        rig.host.receive(wire::build_arp_reply(
                            GUEST_MAC,
                            GUEST_V4,
                            SUBJECT_MAC,
                            [10, 0, 0, 1],
                        ));
                        again = true;
                    }
                    Packet::Ip(ip) => {
                        if let Some((offset, more, id)) = ip.fragment {
                            eprintln!(
                                "{} us lwIP: IP fragment offset {offset} more {more} id {id} total_len {} frame {}",
                                rig.now,
                                ip.total_len,
                                f.len()
                            );
                            problems.push(format!(
                                "IP fragment (offset {offset}, more {more}, {} octets)",
                                ip.total_len
                            ));
                            if offset != 0 {
                                continue;
                            }
                        }
                        let Transport::Tcp(t) = ip.transport else {
                            continue;
                        };
                        let start = t.seq.wrapping_sub(iss.wrapping_add(1)) as usize;
                        let end = start + t.payload.len();
                        eprintln!(
                            "{} us lwIP: flags {:#04x} rel seq {start} len {} ip total_len {} frame {} (acked {}, right edge {right_edge})",
                            rig.now,
                            t.flags,
                            t.payload.len(),
                            ip.total_len,
                            f.len(),
                            acked.wrapping_sub(iss.wrapping_add(1)),
                        );
                        if t.payload.is_empty() || ip.fragment.is_some() {
                            continue;
                        }
                        if t.payload.len() > 1460 {
                            problems.push(format!(
                                "TCP segment of {} octets over MSS 1460 (rel seq {start})",
                                t.payload.len()
                            ));
                        }
                        if end > right_edge && t.payload.len() > 1 {
                            problems.push(format!(
                                "octets {start}..{end} past the right edge {right_edge}"
                            ));
                        }
                        if start > stream.len() {
                            problems.push(format!(
                                "gap: segment at {start}, stream at {}",
                                stream.len()
                            ));
                            continue;
                        }
                        let overlap = end.min(stream.len());
                        if start < overlap && stream[start..overlap] != t.payload[..overlap - start]
                        {
                            problems.push(format!(
                                "octets {start}..{overlap} resent with other content"
                            ));
                        }
                        if end > stream.len() {
                            let fresh = t.payload[stream.len() - start..].to_vec();
                            stream.extend_from_slice(&fresh);
                        }
                    }
                    _ => {}
                }
            }
            match rig.host.poll_at(rig.now) {
                _ if again => {}
                Some(t) if t <= rig.now => {}
                Some(t) if t <= until => rig.now = t,
                _ => break,
            }
        }
        rig.now = until.max(rig.now);
    };
    let deliver = |rig: &mut Rig, ack: u32, flags: u8, win: u16, options: Vec<u8>| {
        let segment = Segment {
            sport: PEER_PORT,
            dport: PORT,
            seq: if flags & flag::SYN != 0 {
                PEER_ISN
            } else {
                PEER_ISN + 1
            },
            ack,
            flags,
            window: win,
            options,
            payload: Vec::new(),
            ..Segment::default()
        };
        rig.host.receive(wire::build_tcp4(
            (GUEST_MAC, SUBJECT_MAC),
            GUEST_V4,
            [10, 0, 0, 1],
            &segment,
        ));
    };
    deliver(
        &mut rig,
        acked,
        flag::SYN | flag::ACK,
        1,
        vec![2, 4, 0x05, 0xb4],
    );
    let until = rig.now;
    step(&mut rig, until, acked, right_edge, &mut stream);
    assert_eq!(rig.host.tcp_state(rig.socket), TcpState::Established);
    assert_eq!(rig.host.tcp_send(rig.socket, &[1; 1000]), 1000);
    let until = rig.now + 1000;
    step(&mut rig, until, acked, right_edge, &mut stream);
    right_edge = 100;
    deliver(&mut rig, acked, flag::ACK, 100, Vec::new());
    let until = rig.now;
    step(&mut rig, until, acked, right_edge, &mut stream);
    let payload: Vec<u8> = (0..second).map(|i| 2 + (i % 200) as u8).collect();
    let more = rig.host.tcp_send(rig.socket, &payload);
    eprintln!("second write of {second} took {more}");
    let until = rig.now + 1000;
    step(&mut rig, until, acked, right_edge, &mut stream);
    for _ in 0..200 {
        acked = iss.wrapping_add(1).wrapping_add(stream.len() as u32);
        right_edge = stream.len() + window as usize;
        deliver(&mut rig, acked, flag::ACK, window, Vec::new());
        let before = stream.len();
        let until = rig.now + 300_000;
        step(&mut rig, until, acked, right_edge, &mut stream);
        if stream.len() >= 1000 + more && stream.len() == before {
            break;
        }
    }
    let mut want = vec![1u8; 1000];
    want.extend_from_slice(&payload[..more]);
    eprintln!("stream {} octets, want {}", stream.len(), want.len());
    if stream != want {
        problems.push(format!(
            "stream of {} octets, want {} (first difference at {:?})",
            stream.len(),
            want.len(),
            stream.iter().zip(&want).position(|(a, b)| a != b)
        ));
    }
    problems.dedup();
    problems
}

/// LW-1, a second write of 10 octets, then a window of 4096.
#[cfg(feature = "lwip-noassert")]
#[test]
#[ignore = "lwIP LW-1 with LWIP_NOASSERT: what lwIP sends past the assertion"]
fn lwip_noassert_lw1_ten_octets_then_window_4096() {
    super::alone(
        module_path!(),
        "lwip_noassert_lw1_ten_octets_then_window_4096",
        || {
            let problems = lwip_noassert_lw1(10, 4096);
            assert!(problems.is_empty(), "lwIP: {problems:?}");
        },
    );
}

/// LW-1, a second write of 8,000 octets, then a window of 65535.
#[cfg(feature = "lwip-noassert")]
#[test]
#[ignore = "lwIP LW-1 with LWIP_NOASSERT: what lwIP sends past the assertion"]
fn lwip_noassert_lw1_8000_octets_then_window_65535() {
    super::alone(
        module_path!(),
        "lwip_noassert_lw1_8000_octets_then_window_65535",
        || {
            let problems = lwip_noassert_lw1(8000, 65535);
            assert!(problems.is_empty(), "lwIP: {problems:?}");
        },
    );
}

/// LW-1, a second write of 8,000 octets, then a window of 4096.
#[cfg(feature = "lwip-noassert")]
#[test]
#[ignore = "lwIP LW-1 with LWIP_NOASSERT: what lwIP sends past the assertion"]
fn lwip_noassert_lw1_8000_octets_then_window_4096() {
    super::alone(
        module_path!(),
        "lwip_noassert_lw1_8000_octets_then_window_4096",
        || {
            let problems = lwip_noassert_lw1(8000, 4096);
            assert!(problems.is_empty(), "lwIP: {problems:?}");
        },
    );
}

/// lwIP connects; the SYN,ACK offers window 65535, MSS `mss` and a TSopt
/// (Timestamps agreed, so each segment carries 12 octets of options); lwIP
/// takes one write of 1,000 octets, and the peer then acknowledges whatever
/// arrives for 60 s. Gives the data octets lwIP sent.
#[cfg(feature = "lwip")]
fn lwip_one_write_with_peer_mss(mss: u16) -> usize {
    let mut rig = lwip_connect(4096, 16384);
    let [hi, lo] = mss.to_be_bytes();
    let options = vec![2, 4, hi, lo, 1, 1, 8, 10, 0, 0, 0, 1, 0, 0, 0, 0];
    let mut sent = rig.send_with(
        PEER_ISN,
        rig.iss + 1,
        flag::SYN | flag::ACK,
        65535,
        0,
        options,
    );
    assert_eq!(rig.host.tcp_state(rig.socket), TcpState::Established);
    assert_eq!(rig.host.tcp_send(rig.socket, &[1; 1000]), 1000);
    let mut octets = 0usize;
    for _ in 0..120 {
        let until = rig.now + 500_000;
        sent.extend(rig.run(until));
        for t in &sent {
            let end = t.seq.wrapping_sub(rig.iss + 1) as usize + t.payload.len();
            octets = octets.max(end);
            eprintln!(
                "lwIP: flags {:#04x} rel seq {} len {}",
                t.flags,
                t.seq.wrapping_sub(rig.iss + 1),
                t.payload.len()
            );
        }
        let ack = rig.iss.wrapping_add(1).wrapping_add(octets as u32);
        sent = rig.send_with(
            PEER_ISN + 1,
            ack,
            flag::ACK,
            65535,
            0,
            vec![1, 1, 8, 10, 0, 0, 0, 2, 0, 0, 0, 0],
        );
    }
    octets
}

/// Control: with a peer MSS of 100, lwIP sends the whole write.
#[cfg(feature = "lwip")]
#[test]
fn lwip_one_write_with_peer_mss_100_is_sent() {
    super::alone(
        module_path!(),
        "lwip_one_write_with_peer_mss_100_is_sent",
        || {
            assert_eq!(lwip_one_write_with_peer_mss(100), 1000);
        },
    );
}

/// A peer MSS of 4, below the 12 octets of TSopt every segment carries:
/// `tcp_write` computes `max_len = mss_local - optlen` in `u16_t`
/// (`tcp_out.c:603`), which wraps, so the 1,000 octets go into one segment
/// no assertion checks. Its length is over the congestion window lwIP
/// starts with (4 x MSS = 16 octets), so `tcp_output` cannot send it, and
/// the persist timer is armed only when the send window, not the congestion
/// window, is what limits (`tcp_out.c:1316`): nothing is ever sent and no
/// timer is left. RFC 9293 3.7.1 lets a sender go below the MSS but not stop.
#[cfg(feature = "lwip")]
#[test]
#[ignore = "lwIP: fails while a peer MSS below the option length stalls the sender"]
fn lwip_one_write_with_peer_mss_4_is_sent() {
    super::alone(
        module_path!(),
        "lwip_one_write_with_peer_mss_4_is_sent",
        || {
            assert_eq!(lwip_one_write_with_peer_mss(4), 1000);
        },
    );
}

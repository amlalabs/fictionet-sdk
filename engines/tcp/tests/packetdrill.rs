//! packetdrill scripts against the engine.
//!
//! packetdrill (github.com/google/packetdrill) and Linux's
//! tools/testing/selftests/net/packetdrill describe TCP conversations as
//! timed scripts: packets the peer sends, packets the stack must answer
//! with, and socket calls. `packetdrill/run.rs` plays such a script against
//! one engine and checks only what the RFCs fix (see its header).
//!
//! Two kinds of test live here:
//! - `corpus` runs every script under the directories in
//!   `PACKETDRILL_CORPUS` (colon separated) and writes one line per script
//!   to `PACKETDRILL_REPORT`. The scripts are GPL and stay outside this
//!   tree, so the test is ignored unless asked for.
//! - The named tests are scenarios from the corpus, written again here as
//!   our own scripts: each states what the RFC requires of the conversation.

mod support;

#[path = "packetdrill/parse.rs"]
mod parse;
#[path = "packetdrill/run.rs"]
mod run;

use std::fs;
use std::path::{Path, PathBuf};
use std::string::String;
use std::vec::Vec;

use run::{Verdict, linux_config, pass, pass_within, run};

fn scripts(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut entries: Vec<PathBuf> = entries.filter_map(|e| e.ok().map(|e| e.path())).collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            scripts(&p, out);
        } else if p.extension().is_some_and(|e| e == "pkt") {
            out.push(p);
        }
    }
}

/// One tab-separated field: no tabs or line breaks.
fn field(s: &str) -> String {
    s.replace(['\t', '\n'], " ")
}

#[test]
#[ignore = "reads the GPL packetdrill corpus outside the tree: set PACKETDRILL_CORPUS and PACKETDRILL_REPORT, run with --ignored"]
fn corpus() {
    let dirs = std::env::var("PACKETDRILL_CORPUS").expect("PACKETDRILL_CORPUS");
    let report = std::env::var("PACKETDRILL_REPORT").expect("PACKETDRILL_REPORT");
    let mut all = Vec::new();
    for d in dirs.split(':') {
        scripts(Path::new(d), &mut all);
    }
    assert!(!all.is_empty(), "no .pkt scripts under {dirs}");
    let mut lines = String::new();
    let (mut passed, mut stopped, mut diverged) = (0, 0, 0);
    for path in &all {
        let text = fs::read_to_string(path).expect("script");
        let out = std::panic::catch_unwind(|| run(&text, linux_config()));
        let (verdict, line, why, ran) = match out {
            Ok(o) => match o.verdict {
                Verdict::Pass if o.review.is_empty() => {
                    passed += 1;
                    ("pass", 0, String::new(), o.ran)
                }
                Verdict::Pass => {
                    diverged += 1;
                    ("review", 0, o.review.join(" | "), o.ran)
                }
                Verdict::Stopped { line, why } => {
                    stopped += 1;
                    ("stopped", line, why, o.ran)
                }
                Verdict::Diverged { line, what } => {
                    diverged += 1;
                    ("diverged", line, what, o.ran)
                }
            },
            Err(_) => {
                diverged += 1;
                ("panic", 0, String::from("the runner or engine panicked"), 0)
            }
        };
        lines.push_str(&std::format!(
            "{verdict}\t{}\t{line}\t{}\t{ran} statements held\n",
            path.display(),
            field(&why)
        ));
    }
    fs::write(&report, lines).expect("report");
    std::println!(
        "{} scripts: {passed} pass, {stopped} stopped at something the engine does not have, {diverged} diverged",
        all.len()
    );
}

#[test]
#[ignore = "runs one GPL corpus script outside the tree: set PACKETDRILL_SCRIPT (and PACKETDRILL_TRACE to see each segment), run with --ignored"]
fn one() {
    let path = std::env::var("PACKETDRILL_SCRIPT").expect("PACKETDRILL_SCRIPT");
    let out = run(&fs::read_to_string(&path).expect("script"), linux_config());
    for n in &out.notes {
        std::println!("note: {n}");
    }
    std::println!("verdict: {:?}\nreview: {:?}", out.verdict, out.review);
}

#[test]
fn reader_and_runner_agree_on_a_handshake() {
    // Passive open with every option, one segment of data each way, close
    // from the peer first: RFC 9293 sections 3.5 and 3.6.
    pass(
        "0 socket(..., SOCK_STREAM, IPPROTO_TCP) = 3
+0 setsockopt(3, SOL_SOCKET, SO_REUSEADDR, [1], 4) = 0
+0 bind(3, ..., ...) = 0
+0 listen(3, 1) = 0
+0 < S 0:0(0) win 32792 <mss 1000,sackOK,TS val 100 ecr 0,nop,wscale 7>
+0 > S. 0:0(0) ack 1 <...>
+.01 < . 1:1(0) ack 1 win 257 <nop,nop,TS val 110 ecr 0>
+0 accept(3, ..., ...) = 4
+0 < P. 1:201(200) ack 1 win 257 <nop,nop,TS val 120 ecr 0>
+0 > . 1:1(0) ack 201 <nop,nop,TS val 0 ecr 120>
+0 read(4, ..., 200) = 200
+0 write(4, ..., 300) = 300
+0 > P. 1:301(300) ack 201 <nop,nop,TS val 0 ecr 120>
+.01 < F. 201:201(0) ack 301 win 257 <nop,nop,TS val 130 ecr 0>
+0 > . 301:301(0) ack 202 <nop,nop,TS val 0 ecr 130>
+0 read(4, ..., 10) = 0
+0 close(4) = 0
+0 > F. 301:301(0) ack 202 <nop,nop,TS val 0 ecr 130>
+.01 < . 202:202(0) ack 302 win 257 <nop,nop,TS val 140 ecr 0>
",
        linux_config(),
    );
}

// ---- Scenarios from the corpus, written again as our own scripts. Each
// names the corpus script it follows and the RFC text it checks.

/// A listener on fd 3, made with the settings in force.
const LISTEN: &str = "0 socket(..., SOCK_STREAM, IPPROTO_TCP) = 3
+0 setsockopt(3, SOL_SOCKET, SO_REUSEADDR, [1], 4) = 0
+0 bind(3, ..., ...) = 0
+0 listen(3, 1) = 0
";

/// Timestamps off, so segments carry no TSopt unless a test asks.
const NO_TS: &str = "`sysctl -q net.ipv4.tcp_timestamps=0`\n";

/// A connection accepted on fd 4 with MSS 1000, SACK and window scale 7
/// from the peer and no timestamps.
fn accepted() -> String {
    std::format!(
        "{NO_TS}{LISTEN}+0 < S 0:0(0) win 32792 <mss 1000,sackOK,nop,nop,nop,wscale 7>
+0 > S. 0:0(0) ack 1 <...>
+.01 < . 1:1(0) ack 1 win 257
+0 accept(3, ..., ...) = 4
"
    )
}

/// Immediate answers: RFC 9293 sections 3.10.7.4 and RFC 5961 say "send"
/// an ACK; no delay is permitted for these.
const NOW: Option<u64> = Some(0);

#[test]
fn rfc9293_active_open_then_local_close() {
    // close/close-local-close-then-remote-fin and tcp_basic_client: RFC 9293
    // sections 3.5 and 3.6, with RFC 7323 section 3.2: the SYN-ACK carried
    // no TSopt, so no later segment may carry one. A FIN retransmitted in
    // TIME-WAIT is acknowledged again (section 3.10.7.4, eighth check).
    pass(
        "0 socket(..., SOCK_STREAM, IPPROTO_TCP) = 3
+0 connect(3, ..., ...) = 0
+0 > S 0:0(0) <...>
+.05 < S. 0:0(0) ack 1 win 20000 <mss 1000,nop,nop,sackOK,nop,wscale 6>
+0 > . 1:1(0) ack 1
+0 write(3, ..., 1000) = 1000
+0 > P. 1:1001(1000) ack 1
+.05 < . 1:1(0) ack 1001 win 300
+0 close(3) = 0
+0 > F. 1001:1001(0) ack 1
+.05 < . 1:1(0) ack 1002 win 300
+0 < F. 1:1(0) ack 1002 win 300
+0 > . 1002:1002(0) ack 2
+.5 < F. 1:1(0) ack 1002 win 300
+0 > . 1002:1002(0) ack 2
",
        linux_config(),
    );
}

#[test]
fn rfc9293_close_in_syn_sent_then_synack_is_reset() {
    // close/close-on-syn-sent: CLOSE in SYN-SENT deletes the TCB (RFC 9293
    // section 3.10.4); a SYN-ACK then finds no connection, and an ACK-bearing
    // segment there draws <SEQ=SEG.ACK><CTL=RST> (section 3.10.7.1).
    pass_within(
        "0 socket(..., SOCK_STREAM, IPPROTO_TCP) = 3
+0 fcntl(3, F_SETFL, O_RDWR|O_NONBLOCK) = 0
+0 connect(3, ..., ...) = -1 EINPROGRESS (Operation now in progress)
+0 > S 0:0(0) <...>
+0 close(3) = 0
+.1 < S. 0:0(0) ack 1 win 32000 <mss 1460,nop,wscale 7>
+0 > R 1:1(0)
",
        linux_config(),
        NOW,
    );
}

#[test]
fn rfc9293_segment_without_ack_is_dropped() {
    // validate/validate-established-no-flags: in ESTABLISHED a segment with
    // the ACK bit off is dropped (RFC 9293 section 3.10.7.4, fifth check);
    // the same text with ACK is taken.
    pass_within(
        &std::format!(
            "{}+.01 < - 1:1001(1000) win 20000
+0 ioctl(4, SIOCINQ, [0]) = 0
+.01 < . 1:1001(1000) ack 1 win 257
+0 > . 1:1(0) ack 1001
+0 ioctl(4, SIOCINQ, [1000]) = 0
",
            accepted()
        ),
        linux_config(),
        NOW,
    );
}

#[test]
fn rfc9293_ack_of_unsent_data_is_answered_and_dropped() {
    // rfc5961/ack-out-of-window, first half: SEG.ACK > SND.NXT in
    // ESTABLISHED: "send an ACK, drop the segment, and return" (RFC 9293
    // section 3.10.7.4; RFC 5961 section 5.2).
    pass_within(
        &std::format!(
            "{}+0 < P. 1:101(100) ack 2 win 257
+0 > . 1:1(0) ack 1
+0 ioctl(4, SIOCINQ, [0]) = 0
+0 < P. 1:101(100) ack 1 win 257
+0 > . 1:1(0) ack 101
+0 read(4, ..., 1000) = 100
",
            accepted()
        ),
        linux_config(),
        NOW,
    );
}

#[test]
fn rfc5961_ack_below_the_window_is_challenged() {
    // rfc5961/ack-out-of-window, second half: an ACK below
    // SND.UNA - MAX.SND.WND is discarded with an ACK (RFC 5961 section 5.2).
    // MAX.SND.WND here is 1000: the peer offered no more.
    pass_within(
        &std::format!(
            "{NO_TS}`sysctl -q net.ipv4.tcp_invalid_ratelimit=0`
{LISTEN}+0 < S 0:0(0) win 1000 <mss 1000,sackOK,nop,nop,nop,wscale 0>
+0 > S. 0:0(0) ack 1 <...>
+.1 < . 1:1(0) ack 1 win 1000
+0 accept(3, ..., ...) = 4
+0 write(4, ..., 1000) = 1000
+0 > P. 1:1001(1000) ack 1
+.01 < . 1:1(0) ack 1001 win 1000
+0 write(4, ..., 1000) = 1000
+0 > P. 1001:2001(1000) ack 1
+.01 < . 1:1(0) ack 2001 win 1000
+0 < . 1:1(0) ack 1000 win 1000
+0 > . 2001:2001(0) ack 1
"
        ),
        linux_config(),
        NOW,
    );
}

#[test]
fn rfc5961_text_with_an_ancient_ack_is_not_taken() {
    // rfc5961/reject-old-ack: text whose ACK lies far below SND.UNA is
    // discarded with an ACK (RFC 5961 section 5.2); its octets are not
    // delivered, so RCV.NXT stays.
    pass_within(
        &std::format!(
            "{NO_TS}`sysctl -q net.ipv4.tcp_invalid_ratelimit=0`
{LISTEN}+0 < S 0:0(0) win 65535
+0 > S. 0:0(0) ack 1 <...>
+0 < . 1:1(0) ack 1 win 65535
+0 accept(3, ..., ...) = 4
+0 < P. 1:501(500) ack 1 win 65535
+0 > . 1:1(0) ack 501
+0 < P. 501:1501(1000) ack 2794967397 win 65535
+0 > . 1:1(0) ack 501
+0 read(4, ..., 2000) = 500
"
        ),
        linux_config(),
        NOW,
    );
}

#[test]
fn rfc5961_syn_in_established_is_challenged() {
    // RFC 5961 section 4.2 (RFC 9293 section 3.10.7.4, fourth check): a SYN
    // in a synchronized state draws a challenge ACK and changes nothing.
    pass_within(
        &std::format!(
            "{}+.1 < S 0:0(0) win 1000 <mss 1000>
+0 > . 1:1(0) ack 1
+.1 < . 1:1(0) ack 1 win 257
+0 write(4, ..., 10) = 10
+0 > P. 1:11(10) ack 1
+.01 < . 1:1(0) ack 11 win 257
",
            accepted()
        ),
        linux_config(),
        NOW,
    );
}

/// The listener of tcp_rfc5961_rst-syn-recv after its SYN-ACK.
fn syn_received() -> String {
    std::format!(
        "{NO_TS}0 socket(..., SOCK_STREAM|SOCK_NONBLOCK, IPPROTO_TCP) = 3
+0 setsockopt(3, SOL_SOCKET, SO_REUSEADDR, [1], 4) = 0
+0 bind(3, ..., ...) = 0
+0 listen(3, 1) = 0
+0 < S 0:0(0) win 1000 <mss 1000,sackOK,nop,nop,nop,wscale 0>
+0 > S. 0:0(0) ack 1 <...>
"
    )
}

#[test]
fn rfc9293_reset_at_rcv_nxt_in_syn_received_returns_to_listen() {
    // tcp_rfc5961_rst-syn-recv, part 1: an RST with SEG.SEQ = RCV.NXT in
    // SYN-RECEIVED from a passive OPEN returns to LISTEN (RFC 9293 section
    // 3.10.7.4, second check; RFC 5961 section 3.2). The handshake's ACK
    // then meets LISTEN and is answered <SEQ=SEG.ACK><CTL=RST> (section
    // 3.10.7.2).
    pass_within(
        &std::format!(
            "{}+0 < R 1:1(0) win 1000
+.1 < . 1:1(0) ack 1 win 1000
+0 > R 1:1(0)
+0 close(3) = 0
",
            syn_received()
        ),
        linux_config(),
        NOW,
    );
}

#[test]
fn rfc5961_reset_inside_the_window_in_syn_received_is_challenged() {
    // tcp_rfc5961_rst-syn-recv, parts 2 and 3: an RST in the window but not
    // at RCV.NXT draws a challenge ACK and leaves the connection (RFC 5961
    // section 3.2), with or without the ACK bit.
    for rst in ["R 2:2(0)", "R. 2:2(0) ack 100"] {
        pass_within(
            &std::format!(
                "{}+0 < {rst} win 1000
+0 > . 1:1(0) ack 1
+0 < . 1:1(0) ack 1 win 1000
+0 accept(3, ..., ...) = 4
",
                syn_received()
            ),
            linux_config(),
            NOW,
        );
    }
}

#[test]
fn rfc9293_reset_outside_the_window_is_ignored() {
    // tcp_rfc5961_rst-syn-recv, part 4: an RST outside the window is
    // dropped without an answer (RFC 9293 section 3.10.7.4, first check;
    // RFC 5961 section 3.2), and the handshake completes.
    pass_within(
        &std::format!(
            "{}+0 < R 100001:100001(0) win 1000
+.1 < . 1:1(0) ack 1 win 1000
+0 accept(3, ..., ...) = 4
",
            syn_received()
        ),
        linux_config(),
        NOW,
    );
}

#[test]
fn rfc9293_fin_wait_takes_an_out_of_order_ack_then_the_fin() {
    // tcp_disorder_fin_in_FIN_WAIT: after SHUT_WR the peer's ACK of our FIN
    // arrives with SEG.SEQ past RCV.NXT, inside the window; it is acceptable
    // (section 3.10.7.4, first check) and its ACK is processed. The FIN at
    // RCV.NXT is then acknowledged.
    pass(
        &std::format!(
            "{}+0 shutdown(4, SHUT_WR) = 0
+0 > F. 1:1(0) ack 1
+0 < . 2:2(0) ack 2 win 257
+0 < F. 1:1(0) ack 2 win 257
+0 > . 2:2(0) ack 2
",
            accepted()
        ),
        linux_config(),
    );
}

#[test]
fn rfc9293_half_close_still_receives() {
    // shutdown/shutdown-wr-close: after our FIN, FIN-WAIT-1 and FIN-WAIT-2
    // still take text (RFC 9293 section 3.10.7.4, seventh check); a write
    // after CLOSE is refused (section 3.10.2, "connection closing").
    pass(
        &std::format!(
            "{}+.01 shutdown(4, SHUT_WR) = 0
+0 > F. 1:1(0) ack 1
+0 < . 1:1(0) ack 2 win 257
+0 write(4, ..., 1000) = -1 EPIPE (Broken pipe)
+.01 < . 1:1001(1000) ack 2 win 257
+0 > . 2:2(0) ack 1001
+0 read(4, ..., 1000) = 1000
+.01 < F. 1001:1001(0) ack 2 win 257
+0 > . 2:2(0) ack 1002
+0 read(4, ..., 1000) = 0
",
            accepted()
        ),
        linux_config(),
    );
}

#[test]
fn rfc9293_simultaneous_close_passes_through_closing() {
    // RFC 9293 section 3.6, figure 13: each side's FIN crosses the other's;
    // each is acknowledged.
    pass(
        &std::format!(
            "{}+0 close(4) = 0
+0 > F. 1:1(0) ack 1
+0 < F. 1:1(0) ack 1 win 257
+0 > . 2:2(0) ack 2
+0 < . 2:2(0) ack 2 win 257
",
            accepted()
        ),
        linux_config(),
    );
}

#[test]
fn rfc9293_close_after_reading_everything_sends_fin() {
    // tcp_close_no_rst: CLOSE with nothing unread sends FIN, not RST (RFC
    // 9293 section 3.10.4).
    pass(
        &std::format!(
            "{}+0 < . 1:1001(1000) ack 1 win 257
+0 > . 1:1(0) ack 1001
+0 read(4, ..., 1000) = 1000
+0 < F. 1001:2001(1000) ack 1 win 257
+0 > . 1:1(0) ack 2002
+0 read(4, ..., 1000) = 1000
+0 read(4, ..., 1000) = 0
+0 close(4) = 0
+0 > F. 1:1(0) ack 2002
",
            accepted()
        ),
        linux_config(),
    );
}

#[test]
fn rfc9293_text_past_the_window_is_answered_not_taken() {
    // tcp_rcv_big_endseq: text wholly past RCV.NXT + RCV.WND is not
    // acceptable: it draws an ACK and is dropped (RFC 9293 section
    // 3.10.7.4, first check). Here the window is closed by a full buffer.
    pass_within(
        &std::format!(
            "{NO_TS}0 socket(..., SOCK_STREAM, IPPROTO_TCP) = 3
+0 setsockopt(3, SOL_SOCKET, SO_REUSEADDR, [1], 4) = 0
+0 setsockopt(3, SOL_SOCKET, SO_RCVBUF, [2000], 4) = 0
+0 bind(3, ..., ...) = 0
+0 listen(3, 1) = 0
+0 < S 0:0(0) win 32792 <mss 1000,nop,wscale 7>
+0 > S. 0:0(0) ack 1 <...>
+.1 < . 1:1(0) ack 1 win 257
+0 accept(3, ..., ...) = 4
+0 < P. 1:2001(2000) ack 1 win 257
+0 > . 1:1(0) ack 2001
+0 < P. 3001:4001(1000) ack 1 win 257
+0 > . 1:1(0) ack 2001
+0 read(4, ..., 5000) = 2000
"
        ),
        linux_config(),
        NOW,
    );
}

#[test]
fn rfc7323_synack_carries_only_options_the_syn_had() {
    // tcp_basic_server with an MSS-only SYN: Window Scale and TSopt appear
    // on a SYN-ACK only if the SYN carried them (RFC 7323 sections 2.2 and
    // 3.2), and then on no later segment.
    pass(
        &std::format!(
            "{LISTEN}+0 < S 0:0(0) win 20000 <mss 1000>
+0 > S. 0:0(0) ack 1 <...>
+.01 < . 1:1(0) ack 1 win 20000
+0 accept(3, ..., ...) = 4
+0 < P. 1:101(100) ack 1 win 20000
+0 > . 1:1(0) ack 101
+0 write(4, ..., 100) = 100
+0 > P. 1:101(100) ack 101
"
        ),
        linux_config(),
    );
}

#[test]
fn rfc7323_ts_recent_comes_only_from_in_order_segments() {
    // tcp_old_ack_ts: a segment past Last.ACK.sent does not set TS.Recent
    // (RFC 7323 section 4.3, rule 2), so the ACK it draws echoes the older
    // TSval; it carries the out-of-order block first (RFC 2018 section 4)
    // and is sent at once (RFC 5681 section 4.2). The segment that fills the
    // hole then sets TS.Recent, and the next ACK echoes it.
    pass_within(
        &std::format!(
            "{LISTEN}+.1 < S 0:0(0) win 20000 <mss 1000,sackOK,TS val 900 ecr 0>
+0 > S. 0:0(0) ack 1 <mss 1460,sackOK,TS val 100 ecr 900>
+.1 < . 1:1(0) ack 1 win 20000 <nop,nop,TS val 1000 ecr 100>
+0 accept(3, ..., ...) = 4
+.1 write(4, ..., 17) = 17
+0 > P. 1:18(17) ack 1 <nop,nop,TS val 300 ecr 1000>
+.01 < P. 18:35(17) ack 18 win 20000 <nop,nop,TS val 301001 ecr 300>
+0 > . 18:18(0) ack 1 <nop,nop,TS val 310 ecr 1000,nop,nop,sack 18:35>
+.01 < P. 1:18(17) ack 18 win 20000 <nop,nop,TS val 301000 ecr 300>
+0 > . 18:18(0) ack 35 <nop,nop,TS val 320 ecr 301000>
+0 read(4, ..., 34) = 34
"
        ),
        linux_config(),
        NOW,
    );
}

#[test]
fn rfc7323_paws_drops_a_segment_with_an_old_tsval() {
    // RFC 7323 section 5.3, R1: SEG.TSval < TS.Recent makes the segment
    // unacceptable: it draws an ACK and its text is dropped.
    pass_within(
        &std::format!(
            "{LISTEN}+0 < S 0:0(0) win 20000 <mss 1000,sackOK,TS val 1000 ecr 0>
+0 > S. 0:0(0) ack 1 <mss 1460,sackOK,TS val 100 ecr 1000>
+.01 < . 1:1(0) ack 1 win 20000 <nop,nop,TS val 1010 ecr 100>
+0 accept(3, ..., ...) = 4
+0 < P. 1:101(100) ack 1 win 20000 <nop,nop,TS val 2000 ecr 100>
+0 > . 1:1(0) ack 101 <nop,nop,TS val 110 ecr 2000>
+0 < P. 101:201(100) ack 1 win 20000 <nop,nop,TS val 1500 ecr 100>
+0 > . 1:1(0) ack 101 <nop,nop,TS val 110 ecr 2000>
+0 read(4, ..., 1000) = 100
"
        ),
        linux_config(),
        NOW,
    );
}

#[test]
fn rfc7323_ack_echoes_the_latest_in_order_tsval() {
    // ts_recent/reset_tsval and ts_recent/fin_tsval, the RFC part: each
    // ACK echoes TS.Recent, the TSval of the latest in-order segment (RFC
    // 7323 section 4.3), and our FIN carries TSopt too.
    pass(
        &std::format!(
            "{LISTEN}+0 < S 0:0(0) win 20000 <mss 1000,sackOK,TS val 100 ecr 0>
+0 > S. 0:0(0) ack 1 <mss 1460,sackOK,TS val 100 ecr 100>
+.1 < . 1:1(0) ack 1 win 20000 <nop,nop,TS val 200 ecr 100>
+0 accept(3, ..., ...) = 4
+0 < . 1:1001(1000) ack 1 win 20000 <nop,nop,TS val 201 ecr 100>
+0 > . 1:1(0) ack 1001 <nop,nop,TS val 200 ecr 201>
+0 read(4, ..., 1000) = 1000
+1 close(4) = 0
+0 > F. 1:1(0) ack 1001 <nop,nop,TS val 1200 ecr 201>
"
        ),
        linux_config(),
    );
}

#[test]
fn rfc2018_first_block_holds_the_segment_that_drew_the_ack() {
    // tcp_dsack_mult, its RFC 2018 part: each ACK for out-of-order text is
    // sent at once (RFC 5681 section 4.2), and its first SACK block is the
    // block holding the segment just received (RFC 2018 section 4, MUST).
    pass_within(
        &std::format!(
            "{}+0 < P. 1001:2001(1000) ack 1 win 257
+0 > . 1:1(0) ack 1 <nop,nop,sack 1001:2001>
+0 < P. 2001:3001(1000) ack 1 win 257
+0 > . 1:1(0) ack 1 <nop,nop,sack 1001:3001>
+0 < P. 4001:5001(1000) ack 1 win 257
+0 > . 1:1(0) ack 1 <nop,nop,sack 4001:5001 1001:3001>
+0 < P. 7001:8001(1000) ack 1 win 257
+0 > . 1:1(0) ack 1 <nop,nop,sack 7001:8001 4001:5001 1001:3001>
+0 < P. 1:1001(1000) ack 1 win 257
+0 > . 1:1(0) ack 3001 <nop,nop,sack 4001:5001 7001:8001>
+0 < P. 3001:4001(1000) ack 1 win 257
+0 > . 1:1(0) ack 5001 <nop,nop,sack 7001:8001>
+0 < P. 5001:7001(2000) ack 1 win 257
+0 > . 1:1(0) ack 8001
+0 read(4, ..., 10000) = 8000
",
            accepted()
        ),
        linux_config(),
        NOW,
    );
}

#[test]
fn rfc5681_three_duplicate_acks_retransmit_at_once() {
    // fast_retransmit/fr-4pkt: the third duplicate ACK retransmits the
    // segment it names without waiting for the timer (RFC 5681 section
    // 3.2, step 2). Four segments fit the initial window (section 3.1).
    pass_within(
        &std::format!(
            "{NO_TS}`sysctl -q net.ipv4.tcp_sack=0`
{LISTEN}+.1 < S 0:0(0) win 32792 <mss 1000,nop,wscale 7>
+0 > S. 0:0(0) ack 1 <...>
+.1 < . 1:1(0) ack 1 win 257
+0 accept(3, ..., ...) = 4
+0 write(4, ..., 4000) = 4000
+0 > P. 1:4001(4000) ack 1
+.1 < . 1:1(0) ack 1001 win 257
+0 < . 1:1(0) ack 1001 win 257
+0 < . 1:1(0) ack 1001 win 257
+0 < . 1:1(0) ack 1001 win 257
+0 > . 1001:2001(1000) ack 1
+.1 < . 1:1(0) ack 4001 win 257
"
        ),
        linux_config(),
        NOW,
    );
}

#[test]
fn rfc9293_urgent_pointer_names_the_octet_after_the_urgent_data() {
    // tcp_urg_ptr_retransmit, its RFC part: urgent data sent with the
    // pointer at the octet after the last urgent octet, and the pointer
    // carried again on a retransmission (RFC 9293 section 3.8.5; RFC 6093
    // section 4).
    pass(
        &std::format!(
            "{}+0 write(4, ..., 3000) = 3000
+0 > P. 1:3001(3000) ack 1
+0 send(4, ..., 1, MSG_OOB) = 1
+0 > PU. 3001:3002(1) ack 1 urg 1
+.05 < . 1:1(0) ack 3002 win 257
",
            accepted()
        ),
        linux_config(),
    );
}

/// The times, in milliseconds, at which `host` sends a segment with SYN,
/// until `count` are seen or ten minutes pass. Runs the clock from one
/// deadline to the next.
fn syn_times(host: &mut support::Host, count: usize) -> Vec<u64> {
    let mut times = Vec::new();
    let end = host.now + 600_000;
    loop {
        for s in host.sent() {
            if s.flags & fictionet_engine_tcp::flags::SYN != 0 {
                times.push(host.now);
            }
        }
        if times.len() >= count || host.now >= end {
            return times;
        }
        match host.tcp.wake_at() {
            Some(fictionet_core::Time(t)) if t > host.now => host.advance(t - host.now),
            Some(_) => host.advance(1),
            None => return times,
        }
    }
}

/// RFC 6298 sections 2.1 and 5.5: the first retransmission waits at
/// least the initial RTO of one second, and each later one at least
/// twice as long as the one before, up to the maximum (at least 60 s,
/// section 2.5).
fn backs_off(times: &[u64], ceiling: u64) {
    assert!(times.len() >= 4, "too few retransmissions: {times:?}");
    for (i, w) in times.windows(2).enumerate() {
        let gap = w[1] - w[0];
        let floor = (1000u64 << i).min(ceiling);
        assert!(
            gap >= floor,
            "retransmission {} after {gap} ms, below {floor} ms: {times:?}",
            i + 1
        );
    }
}

#[test]
fn rfc6298_syn_retransmissions_back_off() {
    // blocking/blocking-connect with no answer: the SYN is retransmitted
    // on the RFC 6298 timer.
    let config = linux_config();
    let mut host = support::Host::new(config, run::ISS);
    assert!(host.command(fictionet_engine_tcp::Command::ActiveOpen {
        broadcast_remote: false
    }));
    let times = syn_times(&mut host, 5);
    backs_off(&times, config.ceiling.unwrap_or(u64::MAX));
}

#[test]
fn rfc6298_synack_retransmissions_back_off() {
    // tcp_rto_synack_rto_max, second half, with the default maximum: the
    // SYN-ACK is retransmitted on the same timer.
    let config = linux_config();
    let mut host = support::Host::new(config, run::ISS);
    assert!(host.command(fictionet_engine_tcp::Command::PassiveOpen));
    let mut syn = support::segment(
        run::PEER_ISN,
        0,
        fictionet_engine_tcp::flags::SYN,
        1000,
        &[],
    );
    syn.options.mss = Some(1460);
    syn.options.sack_permitted = true;
    assert!(host.arrive(syn));
    let times = syn_times(&mut host, 5);
    backs_off(&times, config.ceiling.unwrap_or(u64::MAX));
}

#[test]
fn rfc7323_ts_recent_is_saved_before_the_ack_check() {
    // ts_recent/invalid_ack, as RFC 7323 has it: TS.Recent is saved in the
    // sequence-number check (Appendix D; section 4.3, rule 2: SEG.TSval >=
    // TS.Recent and SEG.SEQ <= Last.ACK.sent), before the ACK field is
    // checked. So the ACK that answers a FIN acknowledging unsent data
    // (RFC 9293 section 3.10.7.4; RFC 5961 section 5.2) echoes that FIN's
    // TSval. Linux skips the update for an invalid ACK and echoes the older
    // TSval: a reference deviation, see the findings file.
    pass_within(
        &std::format!(
            "{LISTEN}+.1 < S 0:0(0) win 20000 <mss 1000,sackOK,TS val 100 ecr 0>
+0 > S. 0:0(0) ack 1 <mss 1460,sackOK,TS val 100 ecr 100>
+.1 < . 1:1(0) ack 1 win 20000 <nop,nop,TS val 200 ecr 100>
+0 accept(3, ..., ...) = 4
+0 < F. 1:1(0) ack 9999 win 20000 <nop,nop,TS val 200000 ecr 100>
+0 > . 1:1(0) ack 1 <nop,nop,TS val 200 ecr 200000>
+0 < . 1:1001(1000) ack 1 win 20000 <nop,nop,TS val 200001 ecr 100>
+0 > . 1:1(0) ack 1001 <nop,nop,TS val 200 ecr 200001>
+0 read(4, ..., 1000) = 1000
"
        ),
        linux_config(),
        NOW,
    );
}

#[test]
fn rfc9293_fin_into_a_zero_window_waits_for_the_window() {
    // tcp_rcv_zero_wnd_fin, as RFC 9293 has it: with RCV.WND = 0 a segment
    // with SEG.LEN > 0 is not acceptable, and a FIN counts in SEG.LEN
    // (sections 3.4 and 3.10.7.4, first check): it draws an ACK of RCV.NXT
    // and is dropped. Linux takes it. This engine delivers text as it
    // arrives, so the window is held shut with HoldWindow; once released,
    // the peer's retransmitted FIN is taken.
    use fictionet_engine_tcp::{Command, Notice, flags};
    let config = fictionet_engine_tcp::Config {
        receive_capacity: 2000,
        ..support::plain()
    };
    let mut c = support::passive(
        config,
        run::ISS,
        run::PEER_ISN,
        fictionet_engine_tcp::Options::absent(),
    );
    let (iss, peer) = (c.iss.wrapping_add(1), c.peer_next);
    let h = &mut c.host;
    assert!(h.command(Command::HoldWindow(true)));
    h.sent();
    assert!(h.arrive(support::segment(
        peer,
        iss,
        flags::ACK | flags::PSH,
        65535,
        &[7; 2000]
    )));
    let acks = h.sent();
    support::acknowledges(&acks, iss, peer.wrapping_add(2000));
    assert_eq!(h.tcp.rcv_wnd(), 0, "the held window is shut");
    let fin = peer.wrapping_add(2000);
    assert!(h.arrive(support::segment(
        fin,
        iss,
        flags::ACK | flags::FIN,
        65535,
        &[]
    )));
    let acks = h.sent();
    support::acknowledges(&acks, iss, fin);
    assert!(
        acks.iter().all(|a| a.ack == fin),
        "the FIN was taken into a zero window"
    );
    assert!(!h.was_told(|n| matches!(n, Notice::EndOfStream)));
    assert!(h.command(Command::HoldWindow(false)));
    assert!(h.tcp.rcv_wnd() > 0);
    h.sent();
    assert!(h.arrive(support::segment(
        fin,
        iss,
        flags::ACK | flags::FIN,
        65535,
        &[]
    )));
    support::acknowledges(&h.sent(), iss, fin.wrapping_add(1));
    assert!(h.was_told(|n| matches!(n, Notice::EndOfStream)));
}

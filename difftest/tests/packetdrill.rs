//! The optional adapter executes the real stack and rejects unsupported setup.
#![cfg(feature = "packetdrill")]
#![allow(missing_docs)]

use fictionet_difftest::{ours, packetdrill, scenarios};

const CLOSE: &str = "\
0 socket(..., SOCK_STREAM, IPPROTO_TCP) = 3
+0 fcntl(3, F_SETFL, O_RDWR|O_NONBLOCK) = 0
+0 connect(3, ..., ...) = -1 EINPROGRESS (Operation now in progress)
+0 > S 0:0(0) <...>
+0 close(3) = 0
+.1 < S. 0:0(0) ack 1 win 32000 <mss 1460,nop,wscale 7>
+0 > R 1:1(0)
";

#[test]
fn close_before_handshake_matches_every_wire_assertion() {
    let script = packetdrill::parse(CLOSE).expect("supported fixture");
    let mut subject = ours::Host::new(&scenarios::subject_host(1), 0);
    packetdrill::run(&script, &mut subject).expect("exact wire and timing assertions");
}

#[test]
fn wrong_reset_sequence_fails() {
    let source = CLOSE.replace("> R 1:1(0)", "> R 2:2(0)");
    let script = packetdrill::parse(&source).expect("supported negative fixture");
    let mut subject = ours::Host::new(&scenarios::subject_host(1), 0);
    assert!(packetdrill::run(&script, &mut subject).is_err());
}

#[test]
fn shell_and_embedded_code_are_not_executed() {
    for source in [
        "`touch forbidden`",
        "0 %{ assert(1) }%",
        "0 ioctl(3, SIOCINQ, [0]) = 0",
        "0 < S 0:0(0) <...>",
        "-0.1 socket(..., SOCK_STREAM, IPPROTO_TCP) = 3",
        "++0 socket(..., SOCK_STREAM, IPPROTO_TCP) = 3",
    ] {
        assert!(packetdrill::parse(source).is_err());
    }
}

#[test]
fn audited_setup_accepts_only_the_bounded_handshake_port() {
    let source = format!("`../common/defaults.sh`\n{CLOSE}");
    assert!(packetdrill::parse(&source).is_err());
    assert!(packetdrill::audited_syn_close(&source).is_ok());
    assert!(packetdrill::audited_syn_close(&source.replace("+.1", "+1")).is_err());
    assert!(
        packetdrill::audited_syn_close(&source.replace("defaults.sh`", "defaults.sh; id`"))
            .is_err()
    );
}

#[test]
fn wrong_packet_time_and_unconsumed_output_fail() {
    for source in [
        CLOSE.replace("+0 > R", "+.001 > R"),
        CLOSE.replace("+0 > R 1:1(0)\n", ""),
    ] {
        let script = packetdrill::parse(&source).expect("supported negative fixture");
        let mut subject = ours::Host::new(&scenarios::subject_host(1), 0);
        assert!(packetdrill::run(&script, &mut subject).is_err());
    }
}

#[test]
fn socket_options_observe_the_descriptor_flags() {
    let source = CLOSE
        .replace(
            "SOCK_STREAM, IPPROTO_TCP) = 3",
            "SOCK_STREAM|SOCK_NONBLOCK, IPPROTO_TCP) = 3",
        )
        .replace(
            "+0 fcntl(3, F_SETFL, O_RDWR|O_NONBLOCK) = 0",
            "+0 setsockopt(3, SOL_SOCKET, SO_REUSEADDR, [1], 4) = 0\n+0 fcntl(3, F_GETFL) = 0x802 (flags O_RDWR|O_NONBLOCK)",
        );
    let script = packetdrill::parse(&source).expect("nonblocking socket and flags");
    let mut subject = ours::Host::new(&scenarios::subject_host(1), 0);
    packetdrill::run(&script, &mut subject).expect("flags match");

    let source = source.replace("0x802 (flags O_RDWR|O_NONBLOCK)", "0x2 (flags O_RDWR)");
    let script = packetdrill::parse(&source).expect("valid flag assertion syntax");
    let mut subject = ours::Host::new(&scenarios::subject_host(1), 0);
    let error = packetdrill::run(&script, &mut subject).expect_err("flags do not match");
    assert!(error.message.contains("F_GETFL flags differ"));
}

#[test]
fn nonblocking_connect_and_descriptor_lifetime_are_checked() {
    for source in [
        CLOSE.replace("+0 fcntl(3, F_SETFL, O_RDWR|O_NONBLOCK) = 0\n", ""),
        format!("{CLOSE}+0 close(3) = 0\n"),
    ] {
        let script = packetdrill::parse(&source).expect("supported negative fixture");
        let mut subject = ours::Host::new(&scenarios::subject_host(1), 0);
        assert!(packetdrill::run(&script, &mut subject).is_err());
    }
}

const CONNECT: &str = "\
0 socket(..., SOCK_STREAM, IPPROTO_TCP) = 3
+.1...0.200 connect(3, ..., ...) = 0
+0 > S 0:0(0) <...>
+.1 < S. 0:0(0) ack 1 win 5792 <mss 1460,nop,wscale 2,nop,nop,sackOK>
+0 > . 1:1(0) ack 1
";

#[test]
fn blocking_connect_completes_only_after_the_real_handshake() {
    let script = packetdrill::parse(CONNECT).expect("supported blocking handshake");
    let mut subject = ours::Host::new(&scenarios::subject_host(1), 0);
    packetdrill::run(&script, &mut subject).expect("handshake completes in syscall interval");
    let source = CONNECT.replace("+.1 < S.", "+.101 < S.");
    let script = packetdrill::parse(&source).expect("late handshake fixture");
    let mut subject = ours::Host::new(&scenarios::subject_host(1), 0);
    assert!(packetdrill::run(&script, &mut subject).is_err());
}

#[test]
fn outgoing_timestamp_origin_is_normalized_without_reordering_options() {
    let source = CONNECT.replace("<...>", "<mss 1460,wscale 0,TS val 100 ecr 0,sackOK,eol>");
    let script = packetdrill::parse(&source).expect("explicit options fixture");
    let mut subject = ours::Host::new(&scenarios::subject_host(1), 0);
    packetdrill::run(&script, &mut subject).expect("normalized timestamp and exact option order");
    let reordered = source.replace("mss 1460,wscale 0", "wscale 0,mss 1460");
    let script = packetdrill::parse(&reordered).expect("option order negative");
    let mut subject = ours::Host::new(&scenarios::subject_host(1), 0);
    assert!(packetdrill::run(&script, &mut subject).is_err());
}

const LOCAL_CLOSE: &str = "\
`../common/defaults.sh`
0 socket(..., SOCK_STREAM, IPPROTO_TCP) = 3
+.01...0.011 connect(3, ..., ...) = 0
+0 > S 0:0(0) <...>
+0 < S. 0:0(0) ack 1 win 32768 <mss 1000,nop,wscale 6,nop,nop,sackOK>
+0 > . 1:1(0) ack 1
+0 write(3, ..., 1000) = 1000
+0 > P. 1:1001(1000) ack 1
+0 < . 1:1(0) ack 1001 win 257
+0 close(3) = 0
+0 > F. 1001:1001(0) ack 1
+0 < . 1:1(0) ack 1002 win 257
+0 < F. 1:1(0) ack 1002 win 257
+0 > . 1002:1002(0) ack 2
";

#[test]
fn full_write_and_local_close_exchange_preserves_wire_assertions() {
    let script = packetdrill::audited_local_close(LOCAL_CLOSE).expect("reviewed exchange");
    let mut subject = ours::Host::new(&scenarios::subject_host(1), 0);
    packetdrill::run(&script, &mut subject).expect("write and both FIN transitions");
    let source = LOCAL_CLOSE.replace("> F. 1001:1001(0)", "> F. 1002:1002(0)");
    let script = packetdrill::audited_local_close(&source).expect("same audited envelope");
    let mut subject = ours::Host::new(&scenarios::subject_host(1), 0);
    assert!(packetdrill::run(&script, &mut subject).is_err());
}

#[test]
fn blocking_connect_prevents_later_syscalls_until_completion() {
    let source = CONNECT.replace("+0 > S", "+0 close(3) = 0\n+0 > S");
    let script = packetdrill::parse(&source).expect("syntactically valid overlapping calls");
    let mut subject = ours::Host::new(&scenarios::subject_host(1), 0);
    let failure = packetdrill::run(&script, &mut subject).expect_err("connect is still blocked");
    assert!(failure.message.contains("blocking connect completion"));
}

const SERVER: &str = "\
0 socket(..., SOCK_STREAM, IPPROTO_TCP) = 3
+0 setsockopt(3, SOL_SOCKET, SO_REUSEADDR, [1], 4) = 0
+0 bind(3, ..., ...) = 0
+0 listen(3, 1) = 0
+0 < S 0:0(0) win 32792 <mss 1000,nop,wscale 7>
+0 > S. 0:0(0) ack 1 <...>
+.01 < . 1:1(0) ack 1 win 257
+0 accept(3, ..., ...) = 4
+0 < P. 1:1001(1000) ack 1 win 257
+0 read(4, ..., 2000) = 1000
+0 write(4, ..., 500) = 500
+0 > P. 1:501(500) ack 1001
+0 < . 1001:1001(0) ack 501 win 257 <sack 1:501,nop,nop>
+0 close(4) = 0
+0 > F. 501:501(0) ack 1001
+0 < F. 1001:1001(0) ack 502 win 257
+0 > . 502:502(0) ack 1002
+0 close(3) = 0
";

fn run_ours(source: &str) -> Result<(), packetdrill::Diagnostic> {
    let script = packetdrill::parse(source)?;
    let mut subject = ours::Host::new(&scenarios::subject_host(1), 0);
    packetdrill::run(&script, &mut subject)
}

#[test]
fn passive_open_runs_bind_listen_accept_read_and_write_on_the_stack() {
    run_ours(SERVER).expect("server exchange");
    for (from, to) in [
        // The stack received 1000 octets, not 999.
        ("read(4, ..., 2000) = 1000", "read(4, ..., 2000) = 999"),
        // Accept needs the completed handshake.
        (
            "+.01 < . 1:1(0) ack 1 win 257\n+0 accept(3, ..., ...) = 4",
            "+0 accept(3, ..., ...) = 4\n+.01 < . 1:1(0) ack 1 win 257",
        ),
        // The listening descriptor stays open, so closing the accepted one twice fails.
        ("+0 close(3) = 0\n", "+0 close(4) = 0\n"),
    ] {
        assert!(SERVER.contains(from));
        let failure = run_ours(&SERVER.replace(from, to)).expect_err(to);
        assert_eq!(failure.kind, packetdrill::Kind::Failed, "{failure}");
    }
}

#[test]
fn a_bind_the_stack_never_exercises_is_unsupported() {
    let source = "0 socket(..., SOCK_STREAM, IPPROTO_TCP) = 3\n+0 bind(3, ..., ...) = 0\n";
    let failure = run_ours(source).expect_err("no LISTEN or OPEN took the port");
    assert_eq!(failure.kind, packetdrill::Kind::Unsupported);
}

#[test]
fn peer_sequence_numbers_count_from_its_syn() {
    let source = CONNECT.replace("< S. 0:0(0) ack 1", "< S. 7:7(0) ack 1");
    run_ours(&source).expect("ACK relative to the peer SYN");
    let source = CONNECT.replace("< S. 0:0(0) ack 1", "< S. 7:7(0) ack 1");
    let source = source.replace("+0 > . 1:1(0) ack 1", "+0 > . 1:1(0) ack 8");
    assert!(run_ours(&source).is_err());
}

#[test]
fn offload_lines_join_only_contiguous_segments_sent_together() {
    let source = SERVER
        .replace("write(4, ..., 500) = 500", "write(4, ..., 2000) = 2000")
        .replace("> P. 1:501(500) ack 1001", "> P. 1:2001(2000) ack 1001")
        .replace("ack 501 win 257 <sack 1:501,nop,nop>", "ack 2001 win 257")
        .replace("> F. 501:501(0)", "> F. 2001:2001(0)")
        .replace("ack 502 win", "ack 2002 win")
        .replace("> . 502:502(0)", "> . 2002:2002(0)");
    run_ours(&source).expect("two segments stand for one offload packet");
    let longer = source.replace("> P. 1:2001(2000)", "> P. 1:2101(2100)");
    assert!(run_ours(&longer).is_err());
}

#[test]
fn any_option_order_still_compares_every_option_value() {
    let exact = CONNECT.replace("<...>", "<mss 1460,sackOK,TS val 100 ecr 0,nop,wscale 0>");
    let script = packetdrill::parse(&exact).expect("explicit options");
    let mut subject = ours::Host::new(&scenarios::subject_host(1), 0);
    assert!(packetdrill::run(&script, &mut subject).is_err());
    let script = packetdrill::parse(&exact)
        .expect("explicit options")
        .with_any_option_order();
    let mut subject = ours::Host::new(&scenarios::subject_host(1), 0);
    let failure = packetdrill::run(&script, &mut subject).expect_err("buffer sets a larger shift");
    assert!(failure.message.contains("options mismatch"), "{failure}");
}

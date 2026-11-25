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

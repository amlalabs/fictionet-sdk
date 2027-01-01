//! smoltcp 0.14's TCP socket tests (`socket::tcp::test`) that read what
//! a connection agreed, its sequence variables and its congestion state,
//! ported from `net`'s (`crates/net/src/iface/tcp_tests*.rs`), whose other tests
//! see only what the socket and the segments show. Each drives one host
//! through segments in and out, as smoltcp's tests do, and reads the row
//! here, inside the crate.
//!
//! The harness is `net`'s: one row, segments handed up as IP hands them
//! (`Takes::arrive`) and taken as IP takes them (`Layer::prepare`,
//! `Layer::emit`), as smoltcp's `TcpRepr`s. This end's ISS is seated at
//! smoltcp's 10000 before its first SYN goes.
#![allow(
    missing_docs,
    clippy::pedantic,
    clippy::nursery,
    clippy::too_many_lines,
    clippy::unreadable_literal,
    clippy::doc_markdown
)]

use crate::common::{Host, Opens, made, row_send};
use fictionet_core::Address;
use fictionet_core::layer::{Layer, Takes};
use fictionet_interface_datagrams::{Datagram, Specific, Up, Upward};
use fictionet_interface_packets::LinkCast;
use fictionet_layer_tcp::{Bound, Conn, Ends, Run, Sack, Scaling, State};
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Permitted, Summary, Timestamps};

const LOCAL_PORT: u16 = 80;
const REMOTE_PORT: u16 = 49500;
const LOCAL_ADDR: [u8; 4] = [192, 168, 1, 1];
const REMOTE_ADDR: [u8; 4] = [192, 168, 1, 2];
/// This end's ISS, as smoltcp's tests have it.
const LOCAL_SEQ: u32 = 10000;
/// The peer's ISS, smoltcp's `TcpSeqNumber(-10001)`.
const REMOTE_SEQ: u32 = 0u32.wrapping_sub(10001);
const BASE_MSS: u16 = 1460;

/// A segment's control, as smoltcp's `TcpControl`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Control {
    None,
    Psh,
    Syn,
    Fin,
    Rst,
}

/// A segment, as smoltcp's `TcpRepr`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Repr {
    src_port: u16,
    dst_port: u16,
    control: Control,
    seq_number: u32,
    ack_number: Option<u32>,
    window_len: u16,
    window_scale: Option<u8>,
    max_seg_size: Option<u16>,
    sack_permitted: bool,
    timestamp: Option<(u32, u32)>,
    payload: Vec<u8>,
}

/// What the peer sends.
const SEND_TEMPL: Repr = Repr {
    src_port: REMOTE_PORT,
    dst_port: LOCAL_PORT,
    control: Control::None,
    seq_number: 0,
    ack_number: Some(0),
    window_len: 256,
    window_scale: None,
    max_seg_size: None,
    sack_permitted: false,
    timestamp: None,
    payload: Vec::new(),
};

/// What this end sends.
const RECV_TEMPL: Repr = Repr {
    src_port: LOCAL_PORT,
    dst_port: REMOTE_PORT,
    control: Control::None,
    seq_number: 0,
    ack_number: Some(0),
    window_len: 64,
    window_scale: None,
    max_seg_size: None,
    sack_permitted: false,
    timestamp: None,
    payload: Vec::new(),
};

const FIN: u8 = 0x01;
const SYN: u8 = 0x02;
const RST: u8 = 0x04;
const PSH: u8 = 0x08;
const ACK: u8 = 0x10;

const fn inbound() -> Network {
    Network::V4 {
        source: u32::from_be_bytes(REMOTE_ADDR),
        destination: u32::from_be_bytes(LOCAL_ADDR),
    }
}

const fn outbound() -> Network {
    Network::V4 {
        source: u32::from_be_bytes(LOCAL_ADDR),
        destination: u32::from_be_bytes(REMOTE_ADDR),
    }
}

impl Repr {
    fn encode(&self, network: &Network) -> Vec<u8> {
        let mut flags = match self.control {
            Control::None => 0,
            Control::Psh => PSH,
            Control::Syn => SYN,
            Control::Fin => FIN,
            Control::Rst => RST,
        };
        if self.ack_number.is_some() {
            flags |= ACK;
        }
        let mut options = Summary::absent();
        options.mss = self.max_seg_size;
        options.window_scale = self.window_scale;
        options.sack_permitted = if self.sack_permitted {
            Permitted::Yes
        } else {
            Permitted::No
        };
        options.timestamps = self
            .timestamp
            .map(|(value, echo)| Timestamps { value, echo });
        let outgoing = Outgoing {
            source_port: self.src_port,
            destination_port: self.dst_port,
            sequence: self.seq_number,
            acknowledgment: self.ack_number.unwrap_or(0),
            flags,
            window: self.window_len,
            urgent: 0,
            options,
        };
        let header = segment::encode(network, &outgoing, &self.payload).expect("encodes");
        let mut octets = header.bytes[..usize::from(header.len)].to_vec();
        octets.extend_from_slice(&self.payload);
        octets
    }

    fn decode(network: &Network, octets: &[u8]) -> Self {
        let d = segment::decode(network, octets).expect("decodes");
        let f = d.fields;
        let control = if f.flags & SYN != 0 {
            Control::Syn
        } else if f.flags & FIN != 0 {
            Control::Fin
        } else if f.flags & RST != 0 {
            Control::Rst
        } else if f.flags & PSH != 0 {
            Control::Psh
        } else {
            Control::None
        };
        Self {
            src_port: f.source_port,
            dst_port: f.destination_port,
            control,
            seq_number: f.sequence,
            ack_number: if f.flags & ACK != 0 {
                Some(f.acknowledgment)
            } else {
                None
            },
            window_len: f.window,
            window_scale: d.options.window_scale,
            max_seg_size: d.options.mss,
            sack_permitted: matches!(d.options.sack_permitted, Permitted::Yes),
            timestamp: d.options.timestamps.map(|t| (t.value, t.echo)),
            payload: octets[4 * usize::from(f.data_offset)..].to_vec(),
        }
    }
}

/// One host with one row, as `net`'s test socket.
struct TestSocket {
    host: Host,
}

impl TestSocket {
    /// The row.
    fn row(&self) -> &Conn<Vec<u8>, Vec<Run>> {
        &self.host.rows[0]
    }

    /// The row's state.
    fn state(&self) -> State {
        self.row().incarnation.state
    }

    /// The octets queued to send, sent or not.
    fn send_queue(&self) -> usize {
        self.row().send_buffer.len
    }

    /// SEND of `data` (smoltcp's `send_slice`).
    fn send_slice(&mut self, data: &[u8]) -> Result<usize, fictionet_layer_tcp::CallError> {
        row_send(&mut self.host, 0, data)
    }

    /// A passive OPEN on `LOCAL_PORT`.
    fn listen(&mut self) {
        self.host
            .listen(0, LOCAL_PORT, Bound::Any)
            .expect("the passive OPEN");
    }

    /// An active OPEN to the peer at `now`, this end's ISS seated.
    fn connect(&mut self, now: u64) {
        let ends = Ends {
            network: outbound(),
            local_port: LOCAL_PORT,
            remote_port: REMOTE_PORT,
        };
        Opens::connect(&mut self.host, 0, ends, now).expect("the active OPEN");
        self.seat_iss();
    }

    /// Seats `LOCAL_SEQ` as this end's ISS while its first SYN is still to
    /// go (smoltcp's tests draw it as 10000).
    fn seat_iss(&mut self) {
        let row = &self.host.rows[0];
        if row.syn_unsent() || row.syn_ack_unsent() {
            self.host.rows[0].seat_iss(LOCAL_SEQ);
        }
    }

    /// Takes `repr` from the peer at `time` (ms), as IP hands it up.
    #[track_caller]
    fn send(&mut self, time: u64, repr: &Repr) {
        self.send_on_device(time, repr, 0);
    }

    /// As [`TestSocket::send`], the segment coming in on a device whose IP
    /// MTU `mtu` sets this end's MSS (`Tcp::set_device_mtu`; 0 for none).
    fn send_on_device(&mut self, time: u64, repr: &Repr, mtu: u32) {
        let mut packet = vec![0u8; 20];
        packet[0] = 0x45;
        packet[9] = fictionet_layer_tcp::PROTOCOL;
        packet[12..16].copy_from_slice(&REMOTE_ADDR);
        packet[16..20].copy_from_slice(&LOCAL_ADDR);
        packet.extend_from_slice(&repr.encode(&inbound()));
        let endpoints = crate::common::endpoints(&packet);
        let d = Datagram {
            endpoints,
            traffic_class: packet[1],
            delivery: endpoints.delivery(LinkCast::Unicast, false),
            source_class: endpoints.source_class(false, false),
            packet: &packet[..],
            start: 20,
            end: u32::try_from(packet.len()).unwrap_or(u32::MAX),
            specific: Specific::Destination,
            link: LinkCast::Unicast,
            reply_allowed: true,
            directed_broadcast: false,
            source_directed_broadcast: false,
            from_outside: true,
            source_anycast: false,
            options_start: 20,
            options_apart: 0,
        };
        let protocol = fictionet_layer_tcp::PROTOCOL;
        let _ = crate::common::on_device(&mut self.host, mtu, |h| {
            Takes::arrive(h, time, Up::Upward(Upward::Transport { protocol, d }))
        });
        // A SYN taken in LISTEN chose an ISS: `LOCAL_SEQ` takes its place
        // before the SYN,ACK goes.
        self.seat_iss();
    }

    /// The next segment this end sends at `time` (ms), if any.
    #[track_caller]
    fn pull(&mut self, time: u64) -> Option<Repr> {
        let header = Layer::prepare(&mut self.host, time)?;
        assert_eq!(
            (header.requested.source, header.requested.destination),
            (Address::V4(LOCAL_ADDR), Address::V4(REMOTE_ADDR)),
            "addresses"
        );
        let mut out = vec![0u8; header.len];
        Layer::emit(&mut self.host, time, &mut out);
        Some(Repr::decode(&outbound(), &out))
    }
}

/// smoltcp's `recv!`: each segment in turn, then nothing more. PSH is
/// quashed, as smoltcp's tests do.
#[track_caller]
fn recv(s: &mut TestSocket, time: u64, expected: &[Repr]) {
    for (i, e) in expected.iter().enumerate() {
        let got = s.pull(time).map(|mut r| {
            if r.control == Control::Psh {
                r.control = Control::None;
            }
            r
        });
        assert_eq!(got.as_ref(), Some(e), "segment {i} at {time} ms");
    }
    recv_nothing(s, time);
}

/// smoltcp's `recv!` of one segment, exact (PSH kept), without checking
/// that nothing follows.
#[track_caller]
fn recv_exact(s: &mut TestSocket, time: u64, expected: &Repr) {
    assert_eq!(s.pull(time).as_ref(), Some(expected), "at {time} ms");
}

/// smoltcp's `recv_nothing!`.
#[track_caller]
fn recv_nothing(s: &mut TestSocket, time: u64) {
    assert_eq!(s.pull(time), None, "nothing should go at {time} ms");
}

/// A closed row on buffers of `bytes` octets each, the key all zero, as
/// `net`'s test socket has it.
fn socket_with_buffer_sizes(tx_len: usize, rx_len: usize) -> TestSocket {
    assert_eq!(tx_len, rx_len, "one size for both buffers");
    TestSocket {
        host: made(tx_len, 0),
    }
}

fn their_syn() -> Repr {
    Repr {
        control: Control::Syn,
        seq_number: REMOTE_SEQ,
        ack_number: None,
        ..SEND_TEMPL
    }
}

fn our_syn(_time: u32) -> Repr {
    Repr {
        control: Control::Syn,
        seq_number: LOCAL_SEQ,
        ack_number: None,
        max_seg_size: Some(BASE_MSS),
        window_scale: Some(0),
        sack_permitted: true,
        timestamp: None,
        ..RECV_TEMPL
    }
}

fn our_syn_ack() -> Repr {
    Repr {
        control: Control::Syn,
        seq_number: LOCAL_SEQ,
        ack_number: Some(REMOTE_SEQ + 1),
        max_seg_size: Some(BASE_MSS),
        ..RECV_TEMPL
    }
}

fn socket_listen() -> TestSocket {
    let mut s = socket_with_buffer_sizes(64, 64);
    s.listen();
    s
}

/// SYN-SENT, the SYN not yet sent.
fn socket_syn_sent_with_buffer_sizes(tx_len: usize, rx_len: usize) -> TestSocket {
    let mut s = socket_with_buffer_sizes(tx_len, rx_len);
    s.connect(0);
    s
}

fn socket_syn_sent() -> TestSocket {
    socket_syn_sent_with_buffer_sizes(64, 64)
}

/// ESTABLISHED from a passive open, nothing owed.
fn socket_established() -> TestSocket {
    let mut s = socket_listen();
    s.send(0, &their_syn());
    assert_eq!(s.state(), State::SynReceived);
    recv(&mut s, 0, &[our_syn_ack()]);
    s.send(
        0,
        &Repr {
            seq_number: REMOTE_SEQ + 1,
            ack_number: Some(LOCAL_SEQ + 1),
            ..SEND_TEMPL
        },
    );
    assert_eq!(s.state(), State::Established);
    s
}

/// ESTABLISHED from a passive open with an SMSS of `mss`: the SYN offered
/// `mss` and came in on a device whose MTU leaves this end an MSS of `mss`
/// (`mss + 40`), since a peer's MSS alone counts at least `MIN_SEND_MSS`.
fn established_mss(mss: u16, tx: usize, rx: usize) -> TestSocket {
    let mut s = socket_with_buffer_sizes(tx, rx);
    s.listen();
    s.send_on_device(
        0,
        &Repr {
            max_seg_size: Some(mss),
            ..their_syn()
        },
        u32::from(mss) + 40,
    );
    recv(
        &mut s,
        0,
        &[Repr {
            control: Control::Syn,
            seq_number: LOCAL_SEQ,
            ack_number: Some(REMOTE_SEQ + 1),
            max_seg_size: Some(mss),
            window_len: u16::try_from(rx).unwrap_or(u16::MAX),
            ..RECV_TEMPL
        }],
    );
    s.send(0, &ack(0, 256));
    assert_eq!(s.state(), State::Established);
    s
}

fn ack(sent: u32, window: u16) -> Repr {
    Repr {
        seq_number: REMOTE_SEQ + 1,
        ack_number: Some(LOCAL_SEQ + 1 + sent),
        window_len: window,
        ..SEND_TEMPL
    }
}

fn ours(sent: u32, got: u32) -> Repr {
    Repr {
        seq_number: LOCAL_SEQ + 1 + sent,
        ack_number: Some(REMOTE_SEQ + 1 + got),
        ..RECV_TEMPL
    }
}

fn text(sent: u32, payload: &[u8]) -> Repr {
    Repr {
        payload: payload.to_vec(),
        ..ours(sent, 0)
    }
}

fn data(at: u32, payload: &[u8]) -> Repr {
    Repr {
        seq_number: REMOTE_SEQ + 1 + at,
        ack_number: Some(LOCAL_SEQ + 1),
        payload: payload.to_vec(),
        ..SEND_TEMPL
    }
}

/// smoltcp's `test_listen_syn_tiny_mss_is_clamped`: smoltcp raises an MSS
/// below its minimum; here a peer's MSS below `MIN_SEND_MSS` is taken as
/// 48 (Linux `tcp_min_snd_mss`).
#[test]
fn test_listen_syn_tiny_mss_is_clamped() {
    let mut s = socket_listen();
    s.send(
        0,
        &Repr {
            max_seg_size: Some(10),
            ..their_syn()
        },
    );
    assert_eq!(s.state(), State::SynReceived);
    assert_eq!(s.row().incarnation.agreed.send_mss, 48);
}

#[test]
fn test_syn_received_no_window_scaling() {
    let mut s = socket_listen();
    s.send(0, &their_syn());
    assert_eq!(s.state(), State::SynReceived);
    let ends = s.row().incarnation.ends;
    assert_eq!(
        (ends.network, ends.local_port, ends.remote_port),
        (outbound(), LOCAL_PORT, REMOTE_PORT)
    );
    recv(&mut s, 0, &[our_syn_ack()]);
    s.send(
        0,
        &Repr {
            seq_number: REMOTE_SEQ + 1,
            ack_number: Some(LOCAL_SEQ + 1),
            ..SEND_TEMPL
        },
    );
    assert_eq!(s.row().incarnation.agreed.send_shift, 0);
    assert_eq!(s.row().incarnation.agreed.scaling, Scaling::Off);
}

#[test]
fn test_syn_received_window_scaling() {
    for scale in 0..14 {
        let mut s = socket_listen();
        s.send(
            0,
            &Repr {
                window_scale: Some(scale),
                ..their_syn()
            },
        );
        assert_eq!(s.state(), State::SynReceived);
        recv(
            &mut s,
            0,
            &[Repr {
                window_scale: Some(0),
                ..our_syn_ack()
            }],
        );
        s.send(
            0,
            &Repr {
                seq_number: REMOTE_SEQ + 1,
                ack_number: Some(LOCAL_SEQ + 1),
                ..SEND_TEMPL
            },
        );
        assert_eq!(s.row().incarnation.agreed.send_shift, scale);
        assert_eq!(s.row().incarnation.agreed.scaling, Scaling::On);
    }
}

/// smoltcp's `test_connect_synack_tiny_mss_is_clamped`: the peer's 10 is
/// raised to `MIN_SEND_MSS`, 48 (Linux `tcp_min_snd_mss`), as smoltcp
/// raises it to its minimum.
#[test]
fn test_connect_synack_tiny_mss_is_clamped() {
    let mut s = socket_with_buffer_sizes(64, 64);
    s.connect(0);
    recv(&mut s, 0, &[our_syn(0)]);
    s.send(
        0,
        &Repr {
            control: Control::Syn,
            seq_number: REMOTE_SEQ,
            ack_number: Some(LOCAL_SEQ + 1),
            max_seg_size: Some(10),
            window_scale: Some(0),
            ..SEND_TEMPL
        },
    );
    assert_eq!(s.state(), State::Established);
    assert_eq!(s.row().incarnation.agreed.send_mss, 48);
}

/// smoltcp's `test_syn_sent_sack_option`: negotiates SACK when the peer's
/// SYN,ACK carries SACK-Permitted (RFC 2018 section 2).
#[test]
fn test_syn_sent_sack_option() {
    for offered in [true, false] {
        let mut s = socket_syn_sent();
        recv(&mut s, 0, &[our_syn(0)]);
        s.send(
            0,
            &Repr {
                control: Control::Syn,
                seq_number: REMOTE_SEQ,
                ack_number: Some(LOCAL_SEQ + 1),
                max_seg_size: Some(BASE_MSS - 80),
                window_scale: Some(0),
                sack_permitted: offered,
                ..SEND_TEMPL
            },
        );
        assert_eq!(s.state(), State::Established);
        assert_eq!(
            s.row().incarnation.agreed.sack,
            if offered { Sack::On } else { Sack::Off }
        );
    }
}

#[test]
fn test_syn_sent_syn_ack_no_window_scaling() {
    let mut s = socket_syn_sent_with_buffer_sizes(1048576, 1048576);
    recv(
        &mut s,
        0,
        &[Repr {
            // Scaling does not apply to the window of a SYN.
            window_len: 65535,
            window_scale: Some(5),
            ..our_syn(0)
        }],
    );
    s.send(
        0,
        &Repr {
            control: Control::Syn,
            seq_number: REMOTE_SEQ,
            ack_number: Some(LOCAL_SEQ + 1),
            max_seg_size: Some(BASE_MSS - 80),
            window_scale: None,
            window_len: 42,
            ..SEND_TEMPL
        },
    );
    assert_eq!(s.state(), State::Established);
    assert_eq!(s.row().incarnation.agreed.receive_shift, 0);
    assert_eq!(s.row().incarnation.agreed.scaling, Scaling::Off);
    assert_eq!(s.row().incarnation.send.window, 42);
}

#[test]
fn test_syn_sent_syn_ack_window_scaling() {
    let mut s = socket_syn_sent();
    recv(&mut s, 0, &[our_syn(0)]);
    s.send(
        0,
        &Repr {
            control: Control::Syn,
            seq_number: REMOTE_SEQ,
            ack_number: Some(LOCAL_SEQ + 1),
            max_seg_size: Some(BASE_MSS - 80),
            window_scale: Some(7),
            window_len: 42,
            ..SEND_TEMPL
        },
    );
    assert_eq!(s.state(), State::Established);
    assert_eq!(s.row().incarnation.agreed.send_shift, 7);
    // Scaling does not apply to the window of a SYN.
    assert_eq!(s.row().incarnation.send.window, 42);
}

#[test]
fn test_established_bad_ack() {
    let mut s = socket_established();
    // Below anything this end sent (its ISS): outside the ACK range, which
    // is capped at the octets acknowledged (Linux tcp_ack), so answered with
    // an ACK and dropped (RFC 5961 section 5.2). smoltcp ignores it.
    s.send(
        0,
        &Repr {
            ack_number: Some(LOCAL_SEQ - 1),
            ..ack(0, 256)
        },
    );
    recv(&mut s, 0, &[ours(0, 0)]);
    let past_end = Repr {
        ack_number: Some(LOCAL_SEQ + 10),
        ..ack(0, 256)
    };
    for now in [0, 499] {
        s.send(now, &past_end);
        recv_nothing(&mut s, now);
    }
    s.send(500, &past_end);
    recv(&mut s, 500, &[ours(0, 0)]);
    assert_eq!(s.row().incarnation.send.una, s.row().incarnation.send.next);
}

/// smoltcp's `test_fast_retransmit_after_triple_duplicate_ack`, with an
/// SMSS of 3: the initial window is four segments. `aaa` is acknowledged
/// (cwnd 15), so `eee` and `FFF` go, and the duplicate ACKs of `BBB` cover
/// more than recover, which starts at the ISS (RFC 6582 section 3.2 steps
/// 1 and 2). The third duplicate ACK resends `BBB` alone (RFC 5681 section
/// 3.2, step 3); ssthresh is 7 and the window inflated to ssthresh + 3 SMSS
/// = 16 leaves no room past the 15 octets in flight. Under RFC 5681
/// section 4.3, at most half the outstanding segments (5 / 2 = 2) may be
/// sent per RTT during loss recovery: a fourth duplicate ACK inflates cwnd
/// and `ggg` goes, a fifth inflates it again while holding `HHH`. The
/// partial ACK resends `FFF` (RFC 6582 section 3.2 step 5); the full ACK
/// ends recovery and `HHH` goes.
#[test]
fn test_fast_retransmit_after_triple_duplicate_ack() {
    let mut s = established_mss(3, 64, 64);
    s.send_slice(b"aaaBBBcccDDDeeeFFFgggHHH").unwrap();
    recv_exact(
        &mut s,
        1000,
        &Repr {
            control: Control::None,
            ..text(0, b"aaa")
        },
    );
    recv_exact(
        &mut s,
        1005,
        &Repr {
            control: Control::None,
            ..text(3, b"BBB")
        },
    );
    recv_exact(
        &mut s,
        1010,
        &Repr {
            control: Control::None,
            ..text(6, b"ccc")
        },
    );
    recv_exact(
        &mut s,
        1015,
        &Repr {
            control: Control::None,
            ..text(9, b"DDD")
        },
    );
    recv_nothing(&mut s, 1015);
    s.send(1050, &ack(3, 256));
    recv(&mut s, 1050, &[text(12, b"eee"), text(15, b"FFF")]);
    for time in [1055, 1060, 1065] {
        s.send(time, &ack(3, 256));
    }
    recv(&mut s, 1100, &[text(3, b"BBB")]);
    assert_eq!(s.row().incarnation.congestion.ssthresh, 7);
    assert_eq!(s.row().incarnation.congestion.cwnd, 16);
    let cwnd_before = s.row().incarnation.congestion.cwnd;
    s.send(1102, &ack(3, 256));
    assert_eq!(s.row().incarnation.congestion.cwnd, cwnd_before + 3);
    recv(&mut s, 1110, &[text(18, b"ggg")]);
    s.send(1112, &ack(3, 256));
    assert_eq!(s.row().incarnation.congestion.cwnd, cwnd_before + 6);
    recv_nothing(&mut s, 1113);
    s.send(1115, &ack(15, 256));
    recv(&mut s, 1116, &[text(15, b"FFF")]);
    s.send(1120, &ack(21, 256));
    recv(&mut s, 1121, &[text(21, b"HHH")]);
    s.send(1130, &ack(24, 256));
    assert_eq!(s.send_queue(), 0);
}

/// smoltcp's `test_fast_retransmit_duplicate_detection_with_data`: a
/// segment with data is not a duplicate ACK (RFC 5681 section 2, (b)); it
/// is answered. RFC 5681 counts duplicate ACKs without asking that they
/// be consecutive, so it leaves the count as it was (smoltcp resets it).
#[test]
fn test_fast_retransmit_duplicate_detection_with_data() {
    let mut s = socket_established();
    s.send_slice(b"abc").unwrap();
    recv(&mut s, 1000, &[text(0, b"abc")]);
    s.send(1000, &ack(0, 256));
    s.send(1000, &ack(0, 256));
    assert_eq!(s.row().incarnation.congestion.duplicate_acks, 2);
    s.send(1000, &data(0, b"xxxxxx"));
    recv(
        &mut s,
        1000,
        &[Repr {
            window_len: 58,
            ..ours(3, 6)
        }],
    );
    assert_eq!(s.row().incarnation.congestion.duplicate_acks, 2);
}

/// smoltcp's `test_fast_retransmit_duplicate_detection_with_window_update`:
/// a changed window is not a duplicate (RFC 5681 section 2, (e)).
#[test]
fn test_fast_retransmit_duplicate_detection_with_window_update() {
    let mut s = socket_established();
    s.send_slice(b"abc").unwrap();
    recv(&mut s, 1000, &[text(0, b"abc")]);
    s.send(1000, &ack(0, 256));
    s.send(1000, &ack(0, 256));
    assert_eq!(s.row().incarnation.congestion.duplicate_acks, 2);
    s.send(1000, &ack(0, 400));
    assert_eq!(s.row().incarnation.congestion.duplicate_acks, 2);
    // The next duplicate (window 400 again) is the third. It acknowledges
    // only the SYN, so it does not cover more than recover, which starts
    // at the ISS (RFC 6582 section 3.2 steps 1 and 2): no fast retransmit.
    s.send(1000, &ack(0, 400));
    assert_eq!(s.row().incarnation.congestion.duplicate_acks, 3);
    recv_nothing(&mut s, 1000);
}

#[test]
fn test_fast_retransmit_duplicate_detection() {
    let mut s = established_mss(6, 64, 64);
    // Nothing outstanding: not a duplicate (RFC 5681 section 2, (a)).
    s.send(0, &ack(0, 256));
    assert_eq!(s.row().incarnation.congestion.duplicate_acks, 0);
    s.send_slice(b"xxxxxxyyyyyywwwwwwzzzzzz").unwrap();
    for i in 0..4u64 {
        let _ = s.pull(1000 + 5 * i);
    }
    s.send(1050, &ack(0, 256));
    s.send(1055, &ack(0, 256));
    assert_eq!(s.row().incarnation.congestion.duplicate_acks, 2);
    // A new ACK ends the count.
    s.send(1060, &ack(18, 256));
    assert_eq!(s.row().incarnation.congestion.duplicate_acks, 0);
    s.send(1120, &ack(24, 256));
    assert_eq!(s.send_queue(), 0);
}

/// smoltcp's `test_fast_retransmit_dup_acks_counter`: the count does not
/// overflow (it is a `u64`, and fast recovery inflates rather than counts
/// past three).
#[test]
fn test_fast_retransmit_dup_acks_counter() {
    let mut s = socket_established();
    s.send_slice(b"abc").unwrap();
    recv(&mut s, 0, &[text(0, b"abc")]);
    for _ in 0..300 {
        s.send(0, &ack(0, 256));
    }
    assert_eq!(s.row().incarnation.congestion.duplicate_acks, 300);
}

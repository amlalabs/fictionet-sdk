//! The peer's old SYN with text in SYN-RECEIVED: the SYN is before the window
//! and the rest counts (RFC 9293 section 3.10.7.4), but the header's other
//! fields still are those of a segment with a SYN at SEG.SEQ.

use crate::common::{
    A_TO_B, B_TO_A, F_ACK, F_CWR, F_ECE, F_FIN, F_PSH, F_RST, F_SYN, F_URG, Host, Opens, bytes_of,
    drain, fix, made, made_rows, received, row_send, row_set, text_len,
};
use fictionet_core::layer::{Layer, Pulled};
use fictionet_interface_streams::Notice;
use fictionet_interface_streams::tcp::{TcpReport, TcpRowReport, TcpSetting, TcpState};
use fictionet_layer_tcp::{Arrived, Bound, Ends, Syns};
use fictionet_proto_tcp::segment::{self, Decoded, Outgoing, Summary, Timestamps};

/// The peer's initial sequence number.
const IRS: u32 = 7_000;

/// The peer's segment with these fields and `text`.
fn segment(
    (sequence, flags): (u32, u8),
    acknowledgment: u32,
    (window, urgent): (u16, u16),
    stamps: Option<Timestamps>,
    text: &[u8],
) -> Vec<u8> {
    let mut options = Summary::absent();
    options.timestamps = stamps;
    if flags & F_SYN != 0 {
        options.mss = Some(1_460);
        options.window_scale = Some(7);
    }
    let out = Outgoing {
        source_port: 10_000,
        destination_port: 80,
        sequence,
        acknowledgment,
        flags,
        window,
        urgent,
        options,
    };
    bytes_of(&A_TO_B, &out, text)
}

fn read(bytes: &[u8]) -> Decoded {
    segment::decode(&B_TO_A, bytes).expect("the host's segment")
}

/// A listener with buffers of `bytes` octets that took the peer's SYN with the control bits `more` and sent
/// its SYN,ACK: the host and that SYN,ACK.
fn half_open(bytes: usize, more: u8, stamps: Option<Timestamps>) -> (Host, Decoded) {
    let mut b = made_rows(2, bytes, 2);
    let _ = b.listen(0, 80, Bound::Any).expect("a free place");
    row_set(&mut b, 0, TcpSetting::Ecn(true));
    row_set(&mut b, 0, TcpSetting::Timestamps(true));
    let syn = segment((IRS, F_SYN | more), 0, (60_000, 0), stamps, &[]);
    let _ = b.take(&A_TO_B, &syn, Syns::Taken, 0, 1, 0);
    let sent = drain(&mut b, 1);
    assert_eq!(sent.len(), 1);
    let reply = read(&sent[0]);
    assert_eq!(reply.fields.flags & (F_SYN | F_ACK), F_SYN | F_ACK);
    (b, reply)
}

/// The octets the host sends of 60,000, and whether one segment has CWR,
/// after the peer's segment with `flags`, `window` and one octet of text
/// acknowledged its SYN,ACK.
fn sends_after(sequence: u32, flags: u8, window: u16) -> (usize, bool) {
    let (mut b, reply) = half_open(65_536, F_ECE | F_CWR, None);
    let ack = reply.fields.sequence.wrapping_add(1);
    let seg = segment((sequence, flags), ack, (window, 0), None, &[7]);
    let _ = b.take(&A_TO_B, &seg, Syns::Taken, 0, 2, 0);
    assert_eq!(row_send(&mut b, 0, &vec![9; 60_000]), Ok(60_000));
    let sent = drain(&mut b, 2);
    (
        sent.iter().map(|s| text_len(s)).sum(),
        sent.iter().any(|s| read(s).fields.flags & F_CWR != 0),
    )
}

/// RFC 7323 section 2.2: "The window field in a segment where the SYN bit is
/// set (i.e., a <SYN> or <SYN,ACK>) MUST NOT be scaled."
#[test]
fn its_window_is_not_scaled() {
    for window in [0, 1_460, 2_920] {
        assert_eq!(
            sends_after(IRS, F_SYN | F_ACK, window),
            (usize::from(window), false)
        );
    }
}

/// RFC 7323 section 2.2 asks whether both sides sent Window Scale, and both did:
/// the peer in its first SYN. An old SYN,ACK without the option changes nothing,
/// so the window after it is still scaled.
#[test]
fn one_without_window_scale_leaves_the_agreed_scale() {
    let (mut b, reply) = half_open(65_536, 0, None);
    assert!(reply.options.window_scale.is_some());
    let ack = reply.fields.sequence.wrapping_add(1);
    let old = Outgoing {
        source_port: 10_000,
        destination_port: 80,
        sequence: IRS,
        acknowledgment: ack,
        flags: F_SYN | F_ACK,
        window: 0,
        urgent: 0,
        options: Summary::absent(),
    };
    let _ = b.take(
        &A_TO_B,
        &bytes_of(&A_TO_B, &old, &[7]),
        Syns::Taken,
        0,
        2,
        0,
    );
    let next = segment((IRS + 2, F_ACK), ack, (100, 0), None, &[]);
    let _ = b.take(&A_TO_B, &next, Syns::Taken, 0, 2, 0);
    assert_eq!(row_send(&mut b, 0, &vec![9; 60_000]), Ok(60_000));
    let octets: usize = drain(&mut b, 2).iter().map(|s| text_len(s)).sum();
    assert!(octets > 100, "{octets} octets went");
}

/// RFC 3168 section 6.1.1: ECE on a SYN,ACK answers the ECN offer. It is no
/// ECN-Echo: as much goes out as after the same text without it, and no
/// segment says the window was reduced.
#[test]
fn its_ecn_bits_report_no_congestion() {
    let plain = sends_after(IRS + 1, F_ACK, 60_000 >> 7);
    assert!(plain.0 > 1_460);
    for ecn in [0, F_ECE, F_CWR, F_ECE | F_CWR] {
        assert_eq!(sends_after(IRS, F_SYN | F_ACK | ecn, 60_000), plain);
    }
}

/// RFC 3168 section 6.1.1: "If a host has received at least one non-ECN-setup
/// SYN or non-ECN-setup SYN-ACK packet, then it SHOULD NOT set ECT on data
/// packets", and a SYN,ACK is ECN-setup with "only the ECE flag set but the
/// CWR flag not set".
#[test]
fn its_ecn_bits_decide_whether_text_is_marked() {
    for (ecn, mark) in [(F_ECE, 2), (0, 0), (F_CWR, 0), (F_ECE | F_CWR, 0)] {
        let (mut b, reply) = half_open(4_096, F_ECE | F_CWR, None);
        let ack = reply.fields.sequence.wrapping_add(1);
        let flags = F_SYN | F_ACK | ecn;
        let seg = segment((IRS, flags), ack, (60_000, 0), None, &[7]);
        let _ = b.take(&A_TO_B, &seg, Syns::Taken, 0, 2, 0);
        assert_eq!(row_send(&mut b, 0, &[9; 1_000]), Ok(1_000));
        let text = Layer::prepare(&mut b, 2).expect("the text");
        assert_eq!(text.requested.tos, mark, "control bits {flags:#x}");
    }
}

/// RFC 3168 section 6.1.1 lets a host that got a non-ECN-setup SYN,ACK out of
/// ECN: a CE mark on the text of one is not echoed, and no segment after it is
/// ECN-capable or has ECE, though the peer goes on marking. With an ECN-setup
/// SYN,ACK both hold (section 6.1.3).
#[test]
fn a_congestion_mark_on_its_text_is_echoed_while_ecn_is_agreed() {
    for (ecn, echo) in [(F_ECE, F_ECE), (0, 0), (F_CWR, 0), (F_ECE | F_CWR, 0)] {
        let (mut b, reply) = half_open(4_096, F_ECE | F_CWR, None);
        let ack = reply.fields.sequence.wrapping_add(1);
        let seg = segment((IRS, F_SYN | F_ACK | ecn), ack, (60_000, 0), None, b"abc");
        b.take(&A_TO_B, &seg, Syns::Taken, 3, 2, 0);
        assert_eq!(received(&b), b"abc");
        let sent = drain(&mut b, 1_000);
        assert_eq!(sent.len(), 1);
        let answer = read(&sent[0]).fields;
        assert_eq!(answer.acknowledgment, IRS + 4);
        assert_eq!(answer.flags & F_ECE, echo, "control bits {ecn:#x}");
        let mark = if echo == F_ECE { 2 } else { 0 };
        for round in 0..3 {
            assert_eq!(row_send(&mut b, 0, &[9; 100]), Ok(100));
            let header = Layer::prepare(&mut b, 1_000).expect("the text");
            assert_eq!(header.requested.tos, mark, "control bits {ecn:#x}");
            let mut bytes = vec![0; header.len];
            Layer::emit(&mut b, 1_000, &mut bytes);
            let sent = read(&bytes).fields;
            assert_eq!(sent.flags & F_ECE, echo, "control bits {ecn:#x}");
            let ours = sent.sequence.wrapping_add(100);
            let next = segment((IRS + 4 + round, F_ACK), ours, (60_000, 0), None, b"d");
            b.take(&A_TO_B, &next, Syns::Taken, 3, 1_000, 0);
        }
    }
}

/// The SYN counts one: the octets start at SEG.SEQ + 1 and the FIN is after
/// them (RFC 9293 section 3.4).
#[test]
fn its_octets_and_fin_come_after_the_syn() {
    let (mut b, reply) = half_open(4_096, 0, None);
    let ack = reply.fields.sequence.wrapping_add(1);
    let flags = F_SYN | F_ACK | F_FIN;
    let seg = segment((IRS, flags), ack, (60_000, 0), None, b"abc");
    let _ = b.take(&A_TO_B, &seg, Syns::Taken, 0, 2, 0);
    assert_eq!(received(&b), b"abc");
    let sent = drain(&mut b, 1_000);
    assert_eq!(sent.len(), 1);
    assert_eq!(read(&sent[0]).fields.acknowledgment, IRS + 5);
}

/// RFC 7323 section 4.3 (2): "If: SEG.TSval >= TS.Recent and SEG.SEQ <=
/// Last.ACK.sent then SEG.TSval is copied to TS.Recent". The ACK of its text
/// echoes its `TSval`.
#[test]
fn its_timestamp_is_echoed() {
    let stamp = |value, echo| Some(Timestamps { value, echo });
    let (mut b, reply) = half_open(4_096, 0, stamp(100, 0));
    let own = reply.options.timestamps.expect("Timestamps agreed");
    assert_eq!(own.echo, 100);
    let ack = reply.fields.sequence.wrapping_add(1);
    let stamps = stamp(150, own.value);
    let seg = segment((IRS, F_SYN | F_ACK), ack, (60_000, 0), stamps, b"abc");
    let _ = b.take(&A_TO_B, &seg, Syns::Taken, 0, 2, 0);
    let sent = drain(&mut b, 1_000);
    assert_eq!(sent.len(), 1);
    let answer = read(&sent[0]);
    assert_eq!(answer.fields.acknowledgment, IRS + 4);
    assert_eq!(answer.options.timestamps.expect("a stamp").echo, 150);
}

/// RFC 9293 section 3.1: the urgent pointer is "a positive offset from the
/// sequence number in this segment", so three from the SYN is two from the
/// first octet.
#[test]
fn its_urgent_pointer_counts_from_the_syn() {
    let told = |sequence, flags, urgent| {
        let (mut b, reply) = half_open(4_096, 0, None);
        let ack = reply.fields.sequence.wrapping_add(1);
        let flags = flags | F_ACK | F_URG;
        let seg = segment((sequence, flags), ack, (400, urgent), None, b"abcdef");
        let _ = b.take(&A_TO_B, &seg, Syns::Taken, 0, 2, 0);
        let mut told = Vec::new();
        while let Pulled::Up(notice) = b.pull_report() {
            if let Notice::Report(TcpRowReport {
                report: TcpReport::Urgent { remaining },
                ..
            }) = notice
            {
                told.push(remaining);
            }
        }
        told
    };
    let plain = told(IRS + 1, 0, 2);
    assert_eq!(plain, [2]);
    assert_eq!(told(IRS, F_SYN, 3), plain);
}

/// The peer's SYN again with a PSH, an URG or a FIN and more text than the
/// window: the SYN,ACK goes again (Linux `tcp_check_req`, "Check for pure
/// retransmitted SYN"), and the ACK of it brings the first octets.
#[test]
fn the_syn_again_with_text_past_the_window_is_answered_again() {
    for more in [F_PSH, F_URG, F_FIN] {
        let (mut b, reply) = half_open(4_096, 0, None);
        let iss = reply.fields.sequence;
        let again = segment((IRS, F_SYN | more), 0, (400, 2), None, &[7; 5_000]);
        let _ = b.take(&A_TO_B, &again, Syns::Taken, 0, 1_000, 0);
        let sent = drain(&mut b, 1_000);
        assert_eq!(sent.len(), 1, "control bits {more:#x}");
        let second = read(&sent[0]).fields;
        assert_eq!((second.flags, second.sequence), (reply.fields.flags, iss));
        let ack = segment(
            (IRS + 1, F_ACK),
            iss.wrapping_add(1),
            (400, 0),
            None,
            b"abc",
        );
        let _ = b.take(&A_TO_B, &ack, Syns::Taken, 0, 1_001, 0);
        assert_eq!(received(&b), b"abc", "control bits {more:#x}");
    }
}

/// An old SYN,ACK with more text than the window: the window is filled.
#[test]
fn its_text_past_the_window_is_cut() {
    let (mut b, reply) = half_open(4_096, 0, None);
    let ack = reply.fields.sequence.wrapping_add(1);
    let seg = segment((IRS, F_SYN | F_ACK), ack, (400, 0), None, &[7; 5_000]);
    let _ = b.take(&A_TO_B, &seg, Syns::Taken, 0, 2, 0);
    assert_eq!(received(&b), [7; 4_096]);
}

/// A SYN three before the peer's own with ten octets: three of them are old,
/// seven are at RCV.NXT and new. Without an ACK they are dropped; with the
/// right one they are taken.
#[test]
fn a_syn_before_the_peers_own_counts_as_its_new_text() {
    let (mut b, reply) = half_open(4_096, 0, None);
    let ack = reply.fields.sequence.wrapping_add(1);
    let older = |flags, ack| segment((IRS - 3, flags), ack, (400, 0), None, b"0123456789");
    let _ = b.take(&A_TO_B, &older(F_SYN, 0), Syns::Taken, 0, 1_000, 0);
    assert_eq!(drain(&mut b, 1_000).len(), 0);
    let _ = b.take(
        &A_TO_B,
        &older(F_SYN | F_ACK, ack),
        Syns::Taken,
        0,
        1_001,
        0,
    );
    assert_eq!(received(&b), b"3456789");
}

/// Without text or a FIN an old SYN,ACK ends before the window, so it is not
/// acceptable (RFC 9293 section 3.10.7.4, first check): it gets an ACK and
/// changes nothing. The next good ACK opens the connection.
#[test]
fn a_bare_one_gets_an_ack_and_opens_nothing() {
    for sequence in [IRS, IRS - 3] {
        let (mut b, reply) = half_open(4_096, 0, None);
        let ours = reply.fields.sequence.wrapping_add(1);
        let old = segment((sequence, F_SYN | F_ACK), ours, (60_000, 0), None, &[]);
        let _ = b.take(&A_TO_B, &old, Syns::Taken, 0, 600, 0);
        assert_eq!(b.row_state(0), Some(TcpState::SynReceived));
        let sent = drain(&mut b, 600);
        assert_eq!(sent.len(), 1);
        let answer = read(&sent[0]).fields;
        assert_eq!(answer.flags, F_ACK);
        assert_eq!((answer.sequence, answer.acknowledgment), (ours, IRS + 1));
        let good = segment((IRS + 1, F_ACK), ours, (60_000, 0), None, &[]);
        let _ = b.take(&A_TO_B, &good, Syns::Taken, 0, 601, 0);
        assert_eq!(b.row_state(0), Some(TcpState::Established));
    }
}

/// A SYN,ACK three before the peer's own SYN with three old octets and a FIN:
/// the FIN is at RCV.NXT, so the ACK opens the connection and the FIN is taken.
#[test]
fn one_before_the_peers_own_brings_its_fin() {
    let (mut b, reply) = half_open(4_096, 0, None);
    let ours = reply.fields.sequence.wrapping_add(1);
    let flags = F_SYN | F_ACK | F_FIN;
    let old = segment((IRS - 3, flags), ours, (60_000, 0), None, b"abc");
    let _ = b.take(&A_TO_B, &old, Syns::Taken, 0, 600, 0);
    assert_eq!(b.row_state(0), Some(TcpState::CloseWait));
    assert_eq!(received(&b), b"");
    let sent = drain(&mut b, 600);
    assert_eq!(sent.len(), 1);
    assert_eq!(read(&sent[0]).fields.acknowledgment, IRS + 2);
}

/// A listener without a free place answers a SYN with a cookie. The SYN
/// again with text gets the cookie again, and its ACK opens a connection.
#[test]
fn a_syn_again_with_text_gets_its_cookie_again() {
    let (mut b, _) = half_open(4_096, 0, None);
    b.set_cookie_key(fictionet_core::CookieKey::new([11; 32]));
    let other = |sequence, flags, ack, text: &[u8]| {
        let mut seg = segment((sequence, flags), ack, (400, 0), None, text);
        seg[..2].copy_from_slice(&10_001u16.to_be_bytes());
        fix(&A_TO_B, &mut seg);
        seg
    };
    let mut cookie = |now, text: &[u8]| {
        let syn = other(IRS, F_SYN, 0, text);
        assert_eq!(
            b.take(&A_TO_B, &syn, Syns::Taken, 0, now, 0),
            Arrived::Cookie
        );
        let sent = drain(&mut b, now);
        assert_eq!(sent.len(), 1);
        read(&sent[0]).fields.sequence
    };
    let first = cookie(2, &[]);
    assert_eq!(cookie(3, b"abc"), first);
    let _ = b.listen(1, 80, Bound::Any).expect("a free place");
    let ack = first.wrapping_add(1);
    for (now, text) in [(4, &b""[..]), (5, b"abc")] {
        let seg = other(IRS + 1, F_ACK, ack, text);
        assert_eq!(
            b.take(&A_TO_B, &seg, Syns::Taken, 0, now, 0),
            Arrived::Row(1)
        );
        let _ = drain(&mut b, now);
    }
    assert_eq!(b.row_unread(1), 3);
}

/// Both ends sent a SYN: the connection was opened actively, so the SYN
/// again gets an ACK (RFC 5961 section 4.2) and changes nothing.
#[test]
fn the_syn_again_after_a_simultaneous_open_gets_an_ack() {
    let mut b = made(4_096, 2);
    let ends = Ends {
        network: B_TO_A,
        local_port: 80,
        remote_port: 10_000,
    };
    let _ = b.connect(0, ends, 1).expect("a free place");
    let iss = read(&drain(&mut b, 1)[0]).fields.sequence;
    let syn = |text: &[u8]| segment((IRS, F_SYN), 0, (400, 0), None, text);
    let _ = b.take(&A_TO_B, &syn(&[]), Syns::Taken, 0, 2, 0);
    assert_eq!(read(&drain(&mut b, 2)[0]).fields.flags, F_SYN | F_ACK);
    let _ = b.take(&A_TO_B, &syn(b"abc"), Syns::Taken, 0, 1_000, 0);
    let sent = drain(&mut b, 1_000);
    assert_eq!(sent.len(), 1);
    assert_eq!(read(&sent[0]).fields.flags & (F_ACK | F_RST), F_ACK);
    let ack = segment(
        (IRS + 1, F_ACK),
        iss.wrapping_add(1),
        (400, 0),
        None,
        b"abc",
    );
    let _ = b.take(&A_TO_B, &ack, Syns::Taken, 0, 1_001, 0);
    assert_eq!(received(&b), b"abc");
}

/// The host's segments at `now`: the control bits, whether text is on it,
/// and the ECN field of the packet it asks IP for.
fn with_ecn_field(b: &mut Host, now: u64) -> Vec<(u8, bool, u8)> {
    let mut sent = Vec::new();
    while let Some(header) = b.prepare(now) {
        let mut bytes = vec![0; header.len];
        b.emit(now, &mut bytes);
        let ecn = header.requested.tos & 3;
        sent.push((read(&bytes).fields.flags, text_len(&bytes) > 0, ecn));
    }
    sent
}

/// RFC 3168 section 6.1.1.1, the example: "(3) Host A: Sends a non-ECN-setup
/// SYN. (4) Host B: Sends a non-ECN-setup SYN/ACK. We note that in this case,
/// following the procedures above, neither Host A nor Host B may set the ECT
/// bit on data packets." Only a SYN with both bits is an ECN-setup SYN, and a
/// later one does not take back the refusal.
#[test]
fn the_syn_again_without_ecn_turns_ecn_off() {
    let setup = F_ECE | F_CWR;
    for (again, on) in [
        (&[setup][..], true),
        (&[0], false),
        (&[F_ECE], false),
        (&[F_CWR], false),
        (&[0, setup], false),
    ] {
        let (mut b, reply) = half_open(4_096, setup, None);
        assert_eq!(reply.fields.flags, F_SYN | F_ACK | F_ECE);
        let mut now = 1;
        for more in again {
            now += 1_000;
            let syn = segment((IRS, F_SYN | more), 0, (60_000, 0), None, &[]);
            let _ = b.take(&A_TO_B, &syn, Syns::Taken, 0, now, 0);
        }
        let echo = if on { F_ECE } else { 0 };
        assert_eq!(
            with_ecn_field(&mut b, now),
            [(F_SYN | F_ACK | echo, false, 0)],
            "{again:?}"
        );
        let ack = reply.fields.sequence.wrapping_add(1);
        let seg = segment((IRS + 1, F_ACK), ack, (60_000 >> 7, 0), None, &[]);
        let _ = b.take(&A_TO_B, &seg, Syns::Taken, 0, now + 1, 0);
        assert_eq!(row_send(&mut b, 0, b"abc"), Ok(3));
        let sent = with_ecn_field(&mut b, now + 1);
        assert_eq!(sent.len(), 1);
        assert_eq!((sent[0].1, sent[0].2), (true, if on { 2 } else { 0 }));
    }
}

/// The same when the SYN again comes before the SYN,ACK has gone, and when
/// it comes too soon after an answer to be answered itself.
#[test]
fn the_syn_again_without_ecn_counts_when_it_gets_no_answer_of_its_own() {
    let setup = F_ECE | F_CWR;
    let mut b = made_rows(2, 4_096, 2);
    let _ = b.listen(0, 80, Bound::Any).expect("a free place");
    row_set(&mut b, 0, TcpSetting::Ecn(true));
    for more in [setup, 0] {
        let syn = segment((IRS, F_SYN | more), 0, (60_000, 0), None, &[]);
        let _ = b.take(&A_TO_B, &syn, Syns::Taken, 0, 1, 0);
    }
    assert_eq!(with_ecn_field(&mut b, 1), [(F_SYN | F_ACK, false, 0)]);

    let (mut b, reply) = half_open(4_096, setup, None);
    for (now, more) in [(1_001, setup), (1_002, 0)] {
        let syn = segment((IRS, F_SYN | more), 0, (60_000, 0), None, &[]);
        let _ = b.take(&A_TO_B, &syn, Syns::Taken, 0, now, 0);
        let _ = drain(&mut b, now);
    }
    let ack = reply.fields.sequence.wrapping_add(1);
    let seg = segment((IRS + 1, F_ACK), ack, (60_000 >> 7, 0), None, &[]);
    let _ = b.take(&A_TO_B, &seg, Syns::Taken, 0, 1_003, 0);
    assert_eq!(row_send(&mut b, 0, b"abc"), Ok(3));
    let sent = with_ecn_field(&mut b, 1_003);
    assert_eq!(sent.len(), 1);
    assert_eq!((sent[0].1, sent[0].2), (true, 0));
}

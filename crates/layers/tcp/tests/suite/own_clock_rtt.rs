//! Tests for own-clock RTT sampling (Karn) when Timestamps are agreed,
//! with TSecr used as a fallback only when Karn does not time the ACKed data.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::{A_TO_B, B_TO_A, F_ACK, F_SYN, Opens, Opts, drain, made, pair};
use fictionet_layer_tcp::{Ends, Stamps, State, Syns};
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Summary, Timestamps};

fn seg_bytes(net: &Network, out: &Outgoing) -> Vec<u8> {
    let header = segment::encode(net, out, &[]).expect("fits");
    header.bytes[..header.len as usize].to_vec()
}

fn stamps(value: u32, echo: u32) -> Summary {
    let mut s = Summary::absent();
    s.timestamps = Some(Timestamps { value, echo });
    s
}

fn from_b(seq: u32, ack: u32, flags: u8, options: Summary) -> Outgoing {
    Outgoing {
        source_port: 80,
        destination_port: 10000,
        sequence: seq,
        acknowledgment: ack,
        flags,
        window: 65535,
        urgent: 0,
        options,
    }
}

/// An ACK of new, never retransmitted data whose TSecr is far older than
/// the data (a broken middlebox or peer that rewrites TSecr). Our own
/// clock measures data sent once even with Timestamps agreed, so one such
/// ACK does not set the RTO to its 60 s ceiling.
#[test]
fn an_ack_with_a_stale_echo_does_not_inflate_the_rto() {
    let opts = Opts {
        ts: true,
        ..Opts::PLAIN
    };
    let (mut a, b) = pair(opts, 1_000);
    let before = a.rows[0].rto_ms();
    let _ = crate::common::row_send(&mut a, 0, b"hello");
    let sent = drain(&mut a, 1_010);
    let raw = sent
        .iter()
        .find(|d| d[13] & F_ACK != 0)
        .expect("A sent the text");
    let data = segment::decode(&A_TO_B, raw).expect("decodes");
    let tsval = data.options.timestamps.expect("stamps on").value;
    let b_tsval = b.rows[0].tx_tsval();
    let ack = seg_bytes(
        &B_TO_A,
        &from_b(
            data.fields.acknowledgment,
            data.fields.sequence.wrapping_add(5),
            F_ACK,
            stamps(b_tsval, tsval.wrapping_sub(1 << 30)),
        ),
    );
    let _ = a.take(&B_TO_A, &ack, Syns::Taken, 0, 1_030, 0);
    let after = a.rows[0].rto_ms();
    assert!(
        after < 60_000,
        "a 20 ms exchange with a stale TSecr left the RTO at {after} ms (was {before} ms)"
    );
}

/// Retransmitting a segment clears Karn's marker even when Timestamps were
/// agreed: an echo outside the modular half-range leaves RTT state untouched,
/// while an echo of an actual wrapped TSval = 0 sent on the wire produces the
/// exact elapsed sample (here 15 ms), and a nonzero echo works as fallback too.
#[test]
fn resend_clears_karn_with_timestamps_and_falls_back_to_echo() {
    let ends = Ends {
        network: A_TO_B,
        local_port: 10000,
        remote_port: 80,
    };
    // Probe ts_offset for this seed + four-tuple so we can start right before TSval wraps to 0.
    let mut probe = made(65536, 2_000);
    probe.connect(0, ends, 1_000).unwrap();
    let ts_offset = probe.rows[0].incarnation.send_cold.ts_offset;
    let wrap_t = (1u64 << 32) + u64::from(0u32.wrapping_sub(ts_offset));
    let start = wrap_t - 5_000;

    let mut a = made(65536, 2_000);
    let mut b = made(65536, 902_000);
    fictionet_layer_tcp::Tcp::listen(&mut b, 0, 80, fictionet_layer_tcp::Bound::Any).unwrap();
    a.connect(0, ends, start).unwrap();
    a.rows[0].set_timestamps(true);
    b.rows[0].set_timestamps(true);
    for pkt in drain(&mut a, start) {
        let _ = b.take(&A_TO_B, &pkt, Syns::Taken, 0, start + 20, 0);
    }
    for pkt in drain(&mut b, start + 20) {
        let _ = a.take(&B_TO_A, &pkt, Syns::Taken, 0, start + 40, 0);
    }
    for pkt in drain(&mut a, start + 40) {
        let _ = b.take(&A_TO_B, &pkt, Syns::Taken, 0, start + 60, 0);
    }
    a.rows[0].set_nagle(false);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert_eq!(a.rows[0].incarnation.min_rtt_sample, Some(40));
    assert_eq!(a.rows[0].incarnation.rtt.smoothed_rtt(), Some(40));

    // Send "hello" so its first RTO deadline lands exactly at `wrap_t`.
    let rto = a.rows[0].rto_ms();
    let t_send = wrap_t - rto;
    let _ = crate::common::row_send(&mut a, 0, b"hello");
    let sent = drain(&mut a, t_send);
    assert!(
        a.rows[0].incarnation.karn.active,
        "sending fresh data arms Karn even with Timestamps on"
    );
    let data = segment::decode(&A_TO_B, &sent[0]).expect("decodes");
    assert_eq!(a.rows[0].incarnation.timers.wake, wrap_t);

    // Retransmit at `wrap_t`: actually sends TSval = 0 on the wire and clears Karn.
    let resent = drain(&mut a, wrap_t);
    assert_eq!(resent.len(), 1);
    assert!(
        !a.rows[0].incarnation.karn.active,
        "retransmitting must clear Karn's active marker with Timestamps on"
    );
    let re_dec = segment::decode(&A_TO_B, &resent[0]).expect("decodes");
    let re_tsval = re_dec.options.timestamps.expect("TSopt").value;
    assert_eq!(
        re_tsval, 0,
        "retransmission sent at wrap must carry TSval = 0"
    );

    // 1. Echo outside the modular half-range (>= 2^31) leaves RTT observation and estimator untouched.
    let rto_before = a.rows[0].incarnation.rtt.rto();
    let srtt_before = a.rows[0].incarnation.rtt.smoothed_rtt();
    let ack_old = seg_bytes(
        &B_TO_A,
        &from_b(
            data.fields.acknowledgment,
            data.fields.sequence.wrapping_add(1),
            F_ACK,
            stamps(999, 10u32.wrapping_sub(0x8000_0000)),
        ),
    );
    let _ = a.take(&B_TO_A, &ack_old, Syns::Taken, 0, wrap_t + 10, 0);
    assert_eq!(a.rows[0].incarnation.min_rtt_sample, Some(40));
    assert_eq!(a.rows[0].incarnation.rtt.smoothed_rtt(), srtt_before);
    assert_eq!(a.rows[0].incarnation.rtt.rto(), rto_before);

    // 2. Echoing the wrapped TSval = 0 actually sent at `wrap_t` produces the 15 ms RTT sample.
    let ack_zero = seg_bytes(
        &B_TO_A,
        &from_b(
            data.fields.acknowledgment,
            data.fields.sequence.wrapping_add(3),
            F_ACK,
            stamps(1_000, re_tsval),
        ),
    );
    let _ = a.take(&B_TO_A, &ack_zero, Syns::Taken, 0, wrap_t + 15, 0);
    assert_eq!(
        a.rows[0].incarnation.min_rtt_sample,
        Some(15),
        "wrapped TSval = 0 fallback must observe the 15 ms sample"
    );
    assert!(a.rows[0].incarnation.rtt.smoothed_rtt().unwrap() < 40);

    // 3. Subsequent advancing ACK echoing a nonzero TSval also updates RTT (e.g. 5 ms).
    let ack_nonzero = seg_bytes(
        &B_TO_A,
        &from_b(
            data.fields.acknowledgment,
            data.fields.sequence.wrapping_add(5),
            F_ACK,
            stamps(1_001, 15u32),
        ),
    );
    let _ = a.take(&B_TO_A, &ack_nonzero, Syns::Taken, 0, wrap_t + 20, 0);
    assert_eq!(a.rows[0].incarnation.min_rtt_sample, Some(5));
}

/// Resending a SYN,ACK after a crossing SYN agreed Timestamps clears Karn's
/// marker. An ACK with an unsent echo leaves the active open in SYN-SENT.
/// A later accepted echo still uses the local clock for a once-sent SYN.
#[test]
fn syn_ack_resend_after_crossing_clears_karn_and_once_sent_syn_uses_clock() {
    let now = 5_000;
    let mut a = made(65536, 3_000);
    let ends = Ends {
        network: A_TO_B,
        local_port: 10000,
        remote_port: 80,
    };
    a.connect(0, ends, now).unwrap();
    a.rows[0].set_timestamps(true);
    let syn_raw = drain(&mut a, now);
    assert_eq!(syn_raw.len(), 1);
    assert!(a.rows[0].incarnation.karn.active);
    let syn = segment::decode(&A_TO_B, &syn_raw[0]).expect("decodes");
    let syn_ts = syn.options.timestamps.expect("TSopt").value;
    let syn_ack = |echo| {
        seg_bytes(
            &B_TO_A,
            &from_b(
                77_000,
                syn.fields.sequence.wrapping_add(1),
                F_SYN | F_ACK,
                stamps(900, echo),
            ),
        )
    };
    let stale = syn_ack(syn_ts.wrapping_sub(1 << 30));
    let _ = a.take(&B_TO_A, &stale, Syns::Taken, 0, now + 10, 0);
    assert_eq!(a.rows[0].incarnation.state, State::SynSent);
    assert_eq!(a.rows[0].incarnation.min_rtt_sample, None);
    assert_eq!(drain(&mut a, now + 10).len(), 1);

    // A timestamp inside the opening interval gives an echo sample of 24 ms.
    // The once-sent SYN must instead use its first send time.
    let within_range = syn_ack(syn_ts.wrapping_add(1));
    let _ = a.take(&B_TO_A, &within_range, Syns::Taken, 0, now + 25, 0);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert_eq!(a.rows[0].incarnation.min_rtt_sample, Some(25));
    assert!(a.rows[0].rto_ms() < 60_000);

    // 2. Crossing SYN agrees Timestamps, then emitting SYN,ACK (seq == iss < max) clears Karn.
    let mut c = made(65536, 4_000);
    c.connect(0, ends, now).unwrap();
    c.rows[0].set_timestamps(true);
    let _ = drain(&mut c, now);
    assert!(c.rows[0].incarnation.karn.active);
    let peer_syn = seg_bytes(&B_TO_A, &from_b(88_000, 0, F_SYN, stamps(1234, 0)));
    let _ = c.take(&B_TO_A, &peer_syn, Syns::Taken, 0, now + 5, 0);
    assert_eq!(c.rows[0].incarnation.state, State::SynReceived);
    assert_eq!(c.rows[0].incarnation.agreed.stamps, Stamps::On);
    let _ = drain(&mut c, now + 5);
    assert!(
        !c.rows[0].incarnation.karn.active,
        "resending SYN,ACK after crossing SYN agreed Timestamps must clear Karn"
    );
}

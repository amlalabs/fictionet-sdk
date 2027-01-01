//! Packet count boundaries that take too many packets to reach one at a time.

use super::send::{accepted, flush, messages};
use super::*;

fn connected() -> Engine {
    let mut e = engine();
    keyed(&mut e);
    userauth(&mut e, b"secret");
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::UserauthSuccess))
    );
    notices(&mut e);
    e
}

/// RFC 4344 section 3.1: implementations "SHOULD also attempt to rekey before
/// receiving more than 2**32 packets since the last rekey operation. The
/// preferred way to do this is to rekey after receiving more than 2**31
/// packets"; RFC 4251 section 9.3.3: "peers MUST rekey before a wrap of the
/// sequence numbers". OpenSSH counts both directions (packet.c
/// ssh_packet_need_rekeying, max_blocks_in). A peer that sends 2^31 IGNORE
/// packets and never rekeys gets a KEXINIT from the server. The seed stands
/// for those packets: the receive sequence moves as if they had arrived,
/// and nothing the server sends counts towards its own limit.
#[test]
fn receiving_two_to_the_31_packets_starts_a_rekey() {
    let mut e = connected();
    e.receive_sequence = e.receive_sequence.wrapping_add(1 << 31);
    receive(&mut e, Msg::Ignore { data: b(b"") });
    e.step(Time::from_micros(e.now().as_micros() + 1000));
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::Kexinit(_))),
        "the server starts an exchange"
    );
}

/// RFC 4251 section 9.3.3: sequence numbers must not wrap without changing keys.
#[test]
fn stalled_rekey_cannot_wrap_sequence_under_unchanged_keys() {
    let mut e = connected();
    accepted(&mut e, Command::Rekey);
    messages(&mut e);
    // Seed a sequence already used under these keys, compressing the preceding packets.
    let compressed = (1u64 << 32) - u64::from(e.send_sequence);
    e.transmitted += compressed * 64;
    e.sent_under_keys += compressed;
    e.send_sequence = 0;
    accepted(&mut e, Command::SendGeneric(Msg::Ignore { data: b(b"") }));
    let epoch = e.send_epoch();
    assert!(
        flush(&mut e).iter().any(
            |o| matches!(o, TransportOutput::Packet(p) if p.sequence == 0 && p.epoch == epoch)
        )
    );
    // Compress a full cycle of generic packets while the peer withholds its KEXINIT.
    // Accounting cannot start another exchange while this one remains active.
    let compressed = u64::from(u32::MAX) - u64::from(e.send_sequence);
    e.transmitted += compressed * 64;
    e.sent_under_keys += compressed;
    e.send_sequence = u32::MAX;
    let mut out = Vec::new();
    for _ in 0..2 {
        let _ = e.take_above(e.now(), Command::SendGeneric(Msg::Ignore { data: b(b"") }));
        out.extend(flush(&mut e));
    }
    assert!(
        !out.iter().any(
            |o| matches!(o, TransportOutput::Packet(p) if p.sequence == 0 && p.epoch == epoch)
        )
    );
}

/// RFC 4251 section 9.3.3: while the peer withholds its KEXINIT, the last sequence
/// number left under the current keys carries DISCONNECT KEY_EXCHANGE_FAILED (RFC 4253
/// section 11.1), and no packet repeats a sequence number under those keys.
#[test]
fn stalled_rekey_spends_last_sequence_on_disconnect() {
    let mut e = connected();
    accepted(&mut e, Command::Rekey);
    messages(&mut e);
    let epoch = e.send_epoch();
    // The first sequence number stamped under these keys.
    let first = e.send_sequence.wrapping_sub(e.sent_under_keys as u32);
    // Compress generic packets until two sequence numbers are left under these keys.
    let compressed = (1u64 << 32) - 2 - e.sent_under_keys;
    e.transmitted += compressed * 64;
    e.sent_under_keys += compressed;
    e.send_sequence = e.send_sequence.wrapping_add(compressed as u32);
    let mut out = Vec::new();
    for _ in 0..3 {
        let _ = e.take_above(e.now(), Command::SendGeneric(Msg::Ignore { data: b(b"") }));
        out.extend(flush(&mut e));
    }
    let sent: Vec<_> = out
        .iter()
        .filter_map(|o| match o {
            TransportOutput::Packet(p) if p.epoch == epoch => Some(p),
            _ => None,
        })
        .collect();
    assert!(sent.iter().all(|p| p.sequence != first));
    assert!(
        sent.windows(2)
            .all(|w| w[1].sequence == w[0].sequence.wrapping_add(1))
    );
    assert!(matches!(
        sent.last().map(|p| &p.message),
        Some(Msg::Disconnect { reason: 3, .. })
    ));
    assert!(e.is_closed());
}

/// RFC 4251 section 9.3.2: "rekeying SHOULD happen after 2**28 packets at the very
/// most". The seed adds packets but no bytes, so only the packet count can start the
/// exchange.
#[test]
fn rekey_begins_after_two_to_the_28_packets() {
    let mut e = connected();
    let compressed = (1u64 << 28) - 2 - e.sent_under_keys;
    e.sent_under_keys += compressed;
    e.send_sequence = e.send_sequence.wrapping_add(compressed as u32);
    accepted(&mut e, Command::SendGeneric(Msg::Ignore { data: b(b"") }));
    assert!(
        !messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::Kexinit(_)))
    );
    accepted(&mut e, Command::SendGeneric(Msg::Ignore { data: b(b"") }));
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::Kexinit(_)))
    );
}

//! Key exchange scenarios from OpenSSH's and russh's tests: strict KEX (the
//! Terrapin countermeasure, draft-miller-sshm-strict-kex-01), extension
//! negotiation (RFC 8308), the key exchange methods RFC 9142 requires, and
//! rekeying from either side (RFC 4253 sections 7 and 9).

use crate::support;

use support::*;

const STRICT_S: &[u8] = b"kex-strict-s-v00@openssh.com";
const STRICT_C: &[u8] = b"kex-strict-c-v00@openssh.com";

/// `list` with `names` added at its end, as OpenSSH adds its markers.
fn with(mut list: Vec<Buf>, names: &[&[u8]]) -> Vec<Buf> {
    list.extend(names.iter().map(|n| b(n)));
    list
}

/// The server's lists with the pre-standard strict KEX marker (draft
/// section 3.1).
fn strict_server_offer() -> KexInit<Buf> {
    let mut k = offer();
    k.kex = with(k.kex, &[STRICT_S]);
    k
}

/// A client's lists as OpenSSH sends them: its methods, then "ext-info-c"
/// (RFC 8308 section 2.1) and the strict KEX marker.
fn strict_client_offer() -> KexInit<Buf> {
    let mut k = offer();
    k.kex = with(k.kex, &[b"ext-info-c", STRICT_C]);
    k
}

fn strict_server() -> Engine {
    identified_offering(strict_server_offer())
}

/// The sequence number the engine gives the next packet it receives, as its
/// UNIMPLEMENTED reply to an unassigned transport message number reports it
/// (RFC 4253 sections 11.4 and 12).
fn next_receive_sequence(e: &mut Engine) -> u32 {
    process(
        e,
        Msg::Unrecognized {
            number: 19,
            body: b(b""),
        },
    );
    let found: Vec<u32> = messages(e)
        .iter()
        .filter_map(|m| match m {
            Msg::Unimplemented { sequence } => Some(*sequence),
            _ => None,
        })
        .collect();
    assert_eq!(found.len(), 1, "one UNIMPLEMENTED answers the packet");
    found[0]
}

/// Runs a whole exchange the client starts, during the connection.
fn peer_rekey(e: &mut Engine, client: KexInit<Buf>) {
    let epochs = (e.send_epoch(), e.receive_epoch());
    exchange(e, client);
    assert_eq!(
        (e.send_epoch(), e.receive_epoch()),
        (epochs.0 + 1, epochs.1 + 1)
    );
}

/// Runs a whole exchange the server starts.
fn local_rekey(e: &mut Engine, client: KexInit<Buf>) {
    let epochs = (e.send_epoch(), e.receive_epoch());
    accepted(e, Command::Rekey);
    assert!(
        messages(e).iter().any(|m| matches!(m, Msg::Kexinit(_))),
        "the server sends its KEXINIT first"
    );
    exchange(e, client);
    assert_eq!(
        (e.send_epoch(), e.receive_epoch()),
        (epochs.0 + 1, epochs.1 + 1)
    );
}

// Strict KEX: russh src/tests.rs raw_no_crypto tests and
// tests/test_rekey_strict_kex.rs; OpenSSH PROTOCOL section 1.10.

fn generic_packets() -> [Msg<Buf, u64>; 2] {
    [
        Msg::Ignore { data: b(b"pad") },
        Msg::Debug {
            always: false,
            text: b(b"hello"),
            lang: b(b""),
        },
    ]
}

#[test]
fn strict_offer_keeps_packet_zero_for_kexinit() {
    let mut e = strict_server();
    let results = generic_packets().map(|m| e.take_above(e.now(), Command::SendGeneric(m)));
    accepted(&mut e, Command::Rekey);
    assert_eq!(sequences(&flush(&mut e)), [(number::KEXINIT, 0)]);
    for result in results {
        assert!(matches!(result, Err(TakeError::Refused)));
    }
}

#[test]
fn strict_exchange_keeps_generic_packets_out_until_our_newkeys() {
    for (server, client) in [(STRICT_S, STRICT_C), (b"kex-strict-s", b"kex-strict-c")] {
        let mut own = offer();
        own.kex.push(b(server));
        let mut peer = offer();
        peer.kex.push(b(client));
        let mut e = identified_offering(own);
        accepted(&mut e, Command::Rekey);
        assert_eq!(sequences(&flush(&mut e)), [(number::KEXINIT, 0)]);
        let pending = generic_packets().map(|m| e.take_above(e.now(), Command::SendGeneric(m)));
        receive(&mut e, Msg::Kexinit(Box::new(peer)));
        assert!(matches!(e.strict(), fictionet_engine_ssh::Strict::On));
        let agreed = generic_packets().map(|m| e.take_above(e.now(), Command::SendGeneric(m)));
        receive(&mut e, Msg::KexdhInit { e: power(2, 12345) });
        assert_eq!(
            sequences(&flush(&mut e)),
            [(number::KEXDH_REPLY, 1), (number::NEWKEYS, 2)]
        );
        for result in pending.into_iter().chain(agreed) {
            assert!(matches!(result, Err(TakeError::Refused)));
        }
        // The peer has not sent its NEWKEYS yet.
        assert_eq!(next_send_sequence(&mut e), 0);
        receive(&mut e, Msg::Newkeys);
        accepted(&mut e, Command::Rekey);
        assert_eq!(sequences(&flush(&mut e)), [(number::KEXINIT, 1)]);
        assert_eq!(next_send_sequence(&mut e), 2);
    }
}

#[test]
fn strict_offer_keeps_automatic_replies_behind_kexinit() {
    let mut e = strict_server();
    receive(&mut e, unknown());
    accepted(&mut e, Command::Rekey);
    assert_eq!(sequences(&flush(&mut e)), [(number::KEXINIT, 0)]);
    let out = exchange(&mut e, offer());
    assert!(out.iter().any(|o| matches!(o, TransportOutput::Packet(p)
        if matches!(p.message, Msg::Unimplemented { sequence: 0 }))));
}

/// A transport message whose number no RFC assigns.
fn unknown() -> Msg<Buf, u64> {
    Msg::Unrecognized {
        number: 15,
        body: b(b""),
    }
}

/// RFC 4253 section 11.4: unknown messages MUST be answered, in the order
/// they came. Without the client's strict marker nothing keeps the answers
/// back any longer, and a client may never finish the exchange.
#[test]
fn early_unknown_messages_are_answered_when_strict_exchange_is_ruled_out() {
    let mut e = strict_server();
    receive(&mut e, unknown());
    assert!(flush(&mut e).is_empty());
    receive(&mut e, Msg::Kexinit(Box::new(offer())));
    receive(&mut e, unknown());
    let out = flush(&mut e);
    let answered: Vec<u32> = out
        .iter()
        .filter_map(|o| match o {
            TransportOutput::Packet(p) => match p.message {
                Msg::Unimplemented { sequence } => Some(sequence),
                _ => None,
            },
            _ => None,
        })
        .collect();
    assert_eq!(sequences(&out)[0], (number::KEXINIT, 0));
    assert_eq!(answered, [0, 2]);
}

/// RFC 4253 section 10: a message of a service that is not active yet ends
/// the connection without waiting for the client's KEXINIT.
#[test]
fn an_early_service_message_ends_the_connection_at_once() {
    let mut e = strict_server();
    receive(
        &mut e,
        Msg::Unrecognized {
            number: 192,
            body: b(b""),
        },
    );
    assert_eq!(sequences(&flush(&mut e)), [(number::DISCONNECT, 0)]);
}

/// Strict KEX section 3.2: with strict KEX on, an unknown message before the
/// client's KEXINIT ends the connection at that KEXINIT and gets no answer.
#[test]
fn an_early_unknown_message_gets_no_answer_under_strict_exchange() {
    let mut e = strict_server();
    receive(&mut e, unknown());
    assert!(flush(&mut e).is_empty());
    receive(&mut e, Msg::Kexinit(Box::new(strict_client_offer())));
    assert_eq!(sequences(&flush(&mut e)), [(number::DISCONNECT, 0)]);
    assert!(e.is_closed());
}

#[test]
fn generic_packets_are_allowed_when_strict_exchange_is_ruled_out() {
    let mut e = identified();
    assert_eq!(next_send_sequence(&mut e), 0);
    let mut e = strict_server();
    receive(&mut e, Msg::Kexinit(Box::new(offer())));
    assert_eq!(sequences(&flush(&mut e)), [(number::KEXINIT, 0)]);
    for m in generic_packets() {
        accepted(&mut e, Command::SendGeneric(m));
    }
    assert_eq!(
        sequences(&flush(&mut e)),
        [(number::IGNORE, 1), (number::DEBUG, 2)]
    );
}

/// Strict KEX section 3.2: with strict KEX on, the KEXINIT must be the first
/// packet received, so an IGNORE injected before it (the Terrapin attack's
/// first step, section 2.2) ends the connection once the KEXINIT shows both
/// sides offer strict KEX.
#[test]
fn strict_kex_refuses_a_packet_before_the_first_kexinit() {
    let mut e = strict_server();
    receive(&mut e, Msg::Ignore { data: b(b"") });
    receive(&mut e, Msg::Kexinit(Box::new(strict_client_offer())));
    flush(&mut e);
    assert!(e.is_closed(), "the connection ends at the client's KEXINIT");
}

/// Strict KEX section 3.2; russh `ignore_during_initial_strict_kex_is_rejected`:
/// during the initial exchange only key exchange messages are allowed.
#[test]
fn strict_kex_refuses_other_messages_during_the_initial_exchange() {
    let others: [fn() -> Msg<Buf, u64>; 4] = [
        || Msg::Ignore { data: b(b"") },
        || Msg::Debug {
            always: false,
            text: b(b"hello"),
            lang: b(b""),
        },
        || Msg::Unimplemented { sequence: 0 },
        || Msg::Unrecognized {
            number: 7,
            body: b(b""),
        },
    ];
    for other in others {
        let mut e = strict_server();
        receive(&mut e, Msg::Kexinit(Box::new(strict_client_offer())));
        flush(&mut e);
        assert!(!e.is_closed());
        receive(&mut e, other());
        e.process_all();
        flush(&mut e);
        assert!(
            e.is_closed(),
            "message {} ends the connection",
            other().number()
        );
    }
}

/// Strict KEX section 3.3: the send sequence is zero right after each NEWKEYS
/// sent.
#[test]
fn strict_kex_resets_the_send_sequence_after_newkeys() {
    let mut e = strict_server();
    let out = exchange(&mut e, strict_client_offer());
    assert_eq!(
        sequences(&out).last().map(|s| s.0),
        Some(number::NEWKEYS),
        "NEWKEYS is the exchange's last packet"
    );
    assert_eq!(next_send_sequence(&mut e), 0);
}

/// Strict KEX section 3.3: the receive sequence is zero right after each
/// NEWKEYS received.
#[test]
fn strict_kex_resets_the_receive_sequence_after_newkeys() {
    let mut e = strict_server();
    exchange(&mut e, strict_client_offer());
    assert_eq!(next_receive_sequence(&mut e), 0);
}

/// Strict KEX section 3.3; russh tests/test_rekey_strict_kex.rs: the reset
/// happens after every later exchange too, whichever side starts it, and the
/// markers need not be repeated (section 3.1).
#[test]
fn strict_kex_resets_sequences_after_every_rekey() {
    let mut e = strict_server();
    exchange(&mut e, strict_client_offer());
    for _ in 0..3 {
        next_send_sequence(&mut e);
        next_receive_sequence(&mut e);
    }
    peer_rekey(&mut e, offer());
    assert_eq!(next_send_sequence(&mut e), 0);
    assert_eq!(next_receive_sequence(&mut e), 0);
    next_send_sequence(&mut e);
    local_rekey(&mut e, offer());
    assert_eq!(next_send_sequence(&mut e), 0);
    assert_eq!(next_receive_sequence(&mut e), 0);
}

/// Strict KEX section 3.2 covers only the initial exchange; russh
/// `ignore_after_peer_kexinit_during_rekey_is_allowed`: transport generic
/// messages stay allowed during a later exchange (RFC 4253 section 7.1).
#[test]
fn strict_kex_allows_generic_messages_during_a_rekey() {
    let mut e = strict_server();
    exchange(&mut e, strict_client_offer());
    receive(&mut e, Msg::Kexinit(Box::new(offer())));
    messages(&mut e);
    receive(&mut e, Msg::Ignore { data: b(b"") });
    receive(
        &mut e,
        Msg::Debug {
            always: false,
            text: b(b"x"),
            lang: b(b""),
        },
    );
    flush(&mut e);
    assert!(!e.is_closed());
    receive(&mut e, Msg::KexdhInit { e: power(2, 777) });
    flush(&mut e);
    receive(&mut e, Msg::Newkeys);
    flush(&mut e);
    assert!(!e.is_closed());
    assert!(e.exchange().is_none(), "the rekey completes");
}

/// Strict KEX section 3.1: strict KEX is on only when both sides offer the
/// same form of the marker. With one side's marker missing, or the standard
/// name against the pre-standard one, RFC 4253 rules stay: an IGNORE during
/// the initial exchange is allowed (section 11.2) and sequence numbers
/// continue across NEWKEYS (section 6.4).
#[test]
fn strict_kex_needs_matching_markers_from_both_sides() {
    let plain = offer;
    let cases: [(fn() -> KexInit<Buf>, fn() -> KexInit<Buf>); 3] = [
        (plain, strict_client_offer),
        (strict_server_offer, plain),
        (
            || {
                let mut k = offer();
                k.kex = with(k.kex, &[b"kex-strict-s"]);
                k
            },
            strict_client_offer,
        ),
    ];
    for (server, client) in cases {
        let mut e = identified_offering(server());
        receive(&mut e, Msg::Kexinit(Box::new(client())));
        flush(&mut e);
        receive(&mut e, Msg::Ignore { data: b(b"") });
        receive(&mut e, Msg::KexdhInit { e: power(2, 12345) });
        let out = flush(&mut e);
        receive(&mut e, Msg::Newkeys);
        flush(&mut e);
        assert!(!e.is_closed());
        let sent = sequences(&out);
        let newkeys = sent
            .iter()
            .find(|s| s.0 == number::NEWKEYS)
            .expect("NEWKEYS sent")
            .1;
        assert_eq!(next_send_sequence(&mut e), newkeys + 1);
        // KEXINIT, IGNORE, KEXDH_INIT and NEWKEYS took sequences 0 to 3.
        assert_eq!(next_receive_sequence(&mut e), 4);
    }
}

/// Strict KEX section 3.1: markers in a later KEXINIT are ignored, so a rekey
/// cannot turn strict KEX on.
#[test]
fn strict_kex_markers_in_a_rekey_are_ignored() {
    let mut s = server();
    s.world.rekey = Some(strict_server_offer());
    let mut e = s.identified();
    exchange(&mut e, offer());
    let before = next_send_sequence(&mut e.clone());
    peer_rekey(&mut e, strict_client_offer());
    assert!(matches!(e.strict(), fictionet_engine_ssh::Strict::Off));
    assert!(next_send_sequence(&mut e) > before);
    assert!(next_receive_sequence(&mut e) > 0);
}

/// Strict KEX section 3.2: a message allowed during the exchange is accepted
/// only as often as the method sends it. RFC 4253 section 8 has one
/// KEXDH_INIT per exchange; the engine refuses a second one with or without
/// strict KEX.
#[test]
fn second_dh_init_in_one_exchange_ends_the_connection() {
    for server in [offer, strict_server_offer] {
        let mut e = identified_offering(server());
        receive(&mut e, Msg::Kexinit(Box::new(strict_client_offer())));
        flush(&mut e);
        receive(&mut e, Msg::KexdhInit { e: power(2, 12345) });
        flush(&mut e);
        assert!(!e.is_closed());
        receive(&mut e, Msg::KexdhInit { e: power(2, 54321) });
        flush(&mut e);
        assert!(e.is_closed());
    }
}

/// Strict KEX section 3.2: "Permitted messages include only SSH_MSG_KEXINIT,
/// SSH_MSG_NEWKEYS and the messages specific to each KEX algorithm", for DH
/// "SSH_MSG_KEXDH_INIT and SSH_MSG_KEXDH_REPLY". A client sends no
/// KEXDH_REPLY (31), and no DH method uses 32 to 49: each ends the
/// connection during the initial exchange.
#[test]
fn strict_kex_refuses_numbers_outside_the_dh_exchange() {
    for stray in [31u8, 32, 40, 49] {
        let mut e = strict_server();
        receive(&mut e, Msg::Kexinit(Box::new(strict_client_offer())));
        flush(&mut e);
        assert!(!e.is_closed());
        receive(
            &mut e,
            Msg::Unrecognized {
                number: stray,
                body: b(b""),
            },
        );
        flush(&mut e);
        assert!(
            e.is_closed(),
            "number {stray} ends the strict initial exchange"
        );
    }
}

/// Without strict KEX the same numbers are unrecognized messages, answered
/// with UNIMPLEMENTED (RFC 4253 section 11.4); the connection stays open.
#[test]
fn numbers_outside_the_dh_exchange_stay_open_without_strict_kex() {
    for stray in [32u8, 40, 49] {
        let mut e = identified();
        receive(&mut e, Msg::Kexinit(Box::new(offer())));
        flush(&mut e);
        receive(
            &mut e,
            Msg::Unrecognized {
                number: stray,
                body: b(b""),
            },
        );
        flush(&mut e);
        assert!(!e.is_closed());
    }
}

/// RFC 4253 section 7.1 with strict KEX section 3.2: the packet after a
/// wrong guess is a message of the guessed method (30 to 49) and is
/// "silently ignored"; under strict KEX a packet there with any other number
/// is not a KEX message and ends the connection.
#[test]
fn strict_kex_takes_only_a_method_message_as_the_wrong_guess() {
    let guessing = || {
        let mut k = strict_client_offer();
        // A first choice the server does not share: the guess is wrong.
        let mut kex = bs(&[b"guessed-method@example.com"]);
        kex.extend(k.kex);
        k.kex = kex;
        k.first_kex_follows = true;
        k
    };
    let mut e = strict_server();
    receive(&mut e, Msg::Kexinit(Box::new(guessing())));
    flush(&mut e);
    receive(
        &mut e,
        Msg::Unrecognized {
            number: 34,
            body: b(b""),
        },
    );
    flush(&mut e);
    assert!(!e.is_closed(), "the guessed method's packet is skipped");
    receive(&mut e, Msg::KexdhInit { e: power(2, 12345) });
    flush(&mut e);
    receive(&mut e, Msg::Newkeys);
    flush(&mut e);
    assert!(!e.is_closed());

    let mut e = strict_server();
    receive(&mut e, Msg::Kexinit(Box::new(guessing())));
    flush(&mut e);
    receive(&mut e, Msg::Ignore { data: b(b"") });
    flush(&mut e);
    assert!(
        e.is_closed(),
        "an IGNORE in the guess's place is not a KEX message"
    );
}

/// RFC 8308 section 2.2: "If "ext-info-c" or "ext-info-s" ends up being
/// negotiated as a key exchange method, the parties MUST disconnect." A
/// client that lists the server's own indicator before any shared method
/// makes it the first common name (RFC 4253 section 7.1); the server does
/// not fall through to a DH method behind it. The strict KEX markers are no
/// methods either.
#[test]
fn a_marker_chosen_as_the_method_ends_the_connection() {
    for marker in [&b"ext-info-s"[..], b"kex-strict-s", STRICT_S] {
        let mut server = offer();
        server.kex = with(server.kex, &[marker]);
        let mut client = offer();
        let mut kex = bs(&[marker]);
        kex.extend(client.kex);
        client.kex = kex;
        let mut e = identified_offering(server);
        receive(&mut e, Msg::Kexinit(Box::new(client)));
        flush(&mut e);
        assert!(e.is_closed());
    }
}

/// RFC 4253 section 11.2; russh
/// `ignore_during_initial_kex_is_allowed_without_strict_kex`: without strict
/// KEX an IGNORE is legal anywhere, before the KEXINIT too, and counts in the
/// receive sequence (section 6.4). This is the precondition of the Terrapin
/// attack (strict KEX section 2.2).
#[test]
fn ignore_around_the_first_kexinit_is_accepted_without_strict_kex() {
    let mut e = identified();
    receive(&mut e, Msg::Ignore { data: b(b"") });
    receive(&mut e, Msg::Kexinit(Box::new(offer())));
    flush(&mut e);
    receive(&mut e, Msg::Ignore { data: b(b"") });
    receive(&mut e, Msg::KexdhInit { e: power(2, 12345) });
    flush(&mut e);
    receive(&mut e, Msg::Newkeys);
    flush(&mut e);
    assert!(!e.is_closed());
    assert_eq!(next_receive_sequence(&mut e), 5);
}

/// russh src/tests.rs `server_kex_junk_test`: a connection message before any
/// key exchange is not taken as channel traffic. RFC 4253 sections 7.1 and 10:
/// services start only after keys are in use. The engine may disconnect or
/// answer UNIMPLEMENTED; it must not act on the message.
#[test]
fn connection_message_before_key_exchange_is_not_processed() {
    let mut e = identified();
    receive(&mut e, Msg::ChannelSuccess { recipient: 0 });
    e.process_all();
    let out = messages(&mut e);
    let answered = out
        .iter()
        .any(|m| matches!(m, Msg::Unimplemented { sequence: 0 }));
    assert!(e.is_closed() || answered);
    assert!(!notices(&mut e).iter().any(|n| matches!(
        n,
        Notice::RequestResult { .. } | Notice::GlobalResult { .. }
    )));
}

// RFC 8308: extension negotiation.

/// RFC 8308 section 2.1: "ext-info-c" is a marker, never a key exchange
/// method; a server that does not implement extensions negotiates as usual.
/// The strict KEX marker likewise (draft section 3.1).
#[test]
fn extension_markers_never_become_the_method() {
    let s = server();
    let group = s.world.group.clone();
    let mut e = s.identified();
    let mut client = offer();
    let mut kex = bs(&[b"ext-info-c", STRICT_C]);
    kex.extend(client.kex);
    client.kex = kex;
    exchange(&mut e, client);
    assert_eq!(group.get(), Some(Group::Fourteen));
    assert!(e.exchange().is_none());
}

/// RFC 8308 section 2.2 with RFC 4253 section 11.4: a client sends
/// SSH_MSG_EXT_INFO only to a server that offered "ext-info-s". A server that
/// did not, and does not know message 7, answers UNIMPLEMENTED.
#[test]
fn ext_info_without_the_server_marker_is_unimplemented() {
    let mut e = identified();
    exchange(&mut e, strict_client_offer());
    let sequence = e.receive_sequence();
    process(
        &mut e,
        Msg::Unrecognized {
            number: 7,
            body: b(b"\0\0\0\x01\0\0\0\x0fserver-sig-algs\0\0\0\x07ssh-rsa"),
        },
    );
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::Unimplemented { sequence: s } if *s == sequence))
    );
    assert!(!e.is_closed());
}

/// RFC 8308 section 2.2: a server that offers "ext-info-s" MUST be prepared to
/// accept SSH_MSG_EXT_INFO from the client, which comes right after the
/// client's NEWKEYS (section 2.4). RFC 9142 section 3.5: ext-info-c and
/// ext-info-s SHOULD be implemented. Accepting it means taking it without
/// UNIMPLEMENTED or a disconnect, and ignoring the unknown extensions in it
/// (section 2.5).
#[test]
fn ext_info_is_accepted_after_the_server_offers_its_marker() {
    let mut server = offer();
    server.kex = with(server.kex, &[b"ext-info-s"]);
    let mut e = identified_offering(server);
    exchange(&mut e, strict_client_offer());
    process(
        &mut e,
        Msg::Unrecognized {
            number: 7,
            body: b(b"\0\0\0\x01\0\0\0\x0bunknown@x.y\0\0\0\x03\0\x01\0"),
        },
    );
    assert!(
        !messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::Unimplemented { .. }))
    );
    assert!(!e.is_closed());
}

// RFC 9142: key exchange methods.

fn group14_sha256_offer() -> KexInit<Buf> {
    let mut k = offer();
    k.kex = bs(&[
        b"diffie-hellman-group14-sha256",
        b"diffie-hellman-group14-sha1",
    ]);
    k
}

/// RFC 9142 section 4 (and section 3.2.2): diffie-hellman-group14-sha256 MUST
/// be implemented. A client that offers only it, as `ssh -o
/// KexAlgorithms=diffie-hellman-group14-sha256` does, completes the exchange
/// with a server that offers it.
#[test]
fn group14_sha256_exchange_completes() {
    let mut e = identified_offering(group14_sha256_offer());
    let mut client = offer();
    client.kex = bs(&[b"diffie-hellman-group14-sha256"]);
    receive(&mut e, Msg::Kexinit(Box::new(client)));
    flush(&mut e);
    assert!(!e.is_closed(), "the method both sides offer is negotiated");
    receive(&mut e, Msg::KexdhInit { e: power(2, 12345) });
    let out = messages(&mut e);
    assert!(out.iter().any(|m| matches!(m, Msg::KexdhReply { .. })));
    receive(&mut e, Msg::Newkeys);
    flush(&mut e);
    assert!(!e.is_closed());
}

/// RFC 4253 section 7.1: "If both sides make the same guess, that algorithm
/// MUST be used", and otherwise the client's first method the server also
/// supports. When both prefer diffie-hellman-group14-sha256, it is the method,
/// not the group14-sha1 both also list.
#[test]
fn the_method_both_sides_prefer_is_used() {
    let mut e = identified_offering(group14_sha256_offer());
    receive(&mut e, Msg::Kexinit(Box::new(group14_sha256_offer())));
    flush(&mut e);
    let chosen = e
        .exchange()
        .and_then(|x| x.negotiated.as_ref())
        .map(|n| n.kex.as_ref().to_vec());
    assert_eq!(
        chosen.as_deref(),
        Some(&b"diffie-hellman-group14-sha256"[..])
    );
}

/// RFC 4253 section 7.1: a right guess means "key exchange MUST continue
/// using the guessed packet", under the guessed method. When the client
/// guesses diffie-hellman-group14-sha256 and the server prefers it too, the
/// guessed KEXDH_INIT belongs to that method; the exchange may not run it as
/// group14-sha1, whose exchange hash differs.
#[test]
fn a_right_guess_runs_under_the_guessed_method() {
    let mut e = identified_offering(group14_sha256_offer());
    let mut client = group14_sha256_offer();
    client.first_kex_follows = true;
    receive(&mut e, Msg::Kexinit(Box::new(client)));
    flush(&mut e);
    receive(&mut e, Msg::KexdhInit { e: power(2, 12345) });
    let replied = messages(&mut e)
        .iter()
        .any(|m| matches!(m, Msg::KexdhReply { .. }));
    let method = e
        .exchange()
        .and_then(|x| x.negotiated.as_ref())
        .map(|n| n.kex.as_ref().to_vec());
    assert!(replied);
    assert_eq!(
        method.as_deref(),
        Some(&b"diffie-hellman-group14-sha256"[..])
    );
}

/// RFC 4253 section 7.1: a client that lists many methods the server does
/// not run, in front of group14-sha1 and ssh-rsa, still negotiates the first
/// one both support. OpenSSH clients up to 8.7 send lists of this shape.
#[test]
fn modern_client_lists_reach_a_common_method() {
    let s = server();
    let group = s.world.group.clone();
    let mut e = s.identified();
    let mut client = offer();
    client.kex = bs(&[
        b"mlkem768x25519-sha256",
        b"sntrup761x25519-sha512",
        b"sntrup761x25519-sha512@openssh.com",
        b"curve25519-sha256",
        b"curve25519-sha256@libssh.org",
        b"ecdh-sha2-nistp256",
        b"diffie-hellman-group-exchange-sha256",
        b"diffie-hellman-group16-sha512",
        b"diffie-hellman-group14-sha256",
        b"diffie-hellman-group14-sha1",
        b"ext-info-c",
        STRICT_C,
    ]);
    client.host_key = bs(&[b"ssh-ed25519", b"rsa-sha2-512", b"rsa-sha2-256", b"ssh-rsa"]);
    exchange(&mut e, client);
    assert_eq!(group.get(), Some(Group::Fourteen));
}

// Modern clients: OpenSSH 10.6 myproposal.h (KEX_CLIENT_KEX,
// KEX_DEFAULT_PK_ALG, KEX_CLIENT_ENCRYPT, KEX_CLIENT_MAC), as `ssh` sends them
// with no options, and regress/kextype.sh, which connects once per method.

/// OpenSSH 10.6's default client lists, with the markers `ssh` adds to its
/// first KEXINIT.
fn openssh_client_offer() -> KexInit<Buf> {
    let mut k = offer();
    k.kex = bs(&[
        b"mlkem768x25519-sha256",
        b"sntrup761x25519-sha512",
        b"sntrup761x25519-sha512@openssh.com",
        b"curve25519-sha256",
        b"curve25519-sha256@libssh.org",
        b"ecdh-sha2-nistp256",
        b"ecdh-sha2-nistp384",
        b"ecdh-sha2-nistp521",
        b"diffie-hellman-group-exchange-sha256",
        b"diffie-hellman-group16-sha512",
        b"diffie-hellman-group18-sha512",
        b"diffie-hellman-group14-sha256",
        b"ext-info-c",
        STRICT_C,
    ]);
    k.host_key = bs(&[
        b"ssh-ed25519-cert-v01@openssh.com",
        b"rsa-sha2-512-cert-v01@openssh.com",
        b"ssh-ed25519",
        b"ecdsa-sha2-nistp256",
        b"rsa-sha2-512",
        b"rsa-sha2-256",
    ]);
    let ciphers = bs(&[
        b"chacha20-poly1305@openssh.com",
        b"aes128-gcm@openssh.com",
        b"aes256-gcm@openssh.com",
        b"aes128-ctr",
        b"aes192-ctr",
        b"aes256-ctr",
    ]);
    k.enc_c2s = ciphers.clone();
    k.enc_s2c = ciphers;
    let macs = bs(&[
        b"umac-64-etm@openssh.com",
        b"hmac-sha2-256-etm@openssh.com",
        b"hmac-sha2-256",
        b"hmac-sha1",
    ]);
    k.mac_c2s = macs.clone();
    k.mac_s2c = macs;
    k.comp_c2s = bs(&[b"none", b"zlib@openssh.com"]);
    k.comp_s2c = bs(&[b"none", b"zlib@openssh.com"]);
    k
}

/// A server whose world offers every method this engine names, the modern
/// ones from RFC 9142 and RFC 8332 among them, and the ciphers and MACs an
/// OpenSSH client asks for.
fn modern_server_offer() -> KexInit<Buf> {
    let mut k = offer();
    k.kex = bs(&[
        b"diffie-hellman-group14-sha256",
        b"diffie-hellman-group14-sha1",
    ]);
    k.host_key = bs(&[b"rsa-sha2-512", b"rsa-sha2-256", b"ssh-rsa"]);
    k.enc_c2s = bs(&[b"aes128-ctr"]);
    k.enc_s2c = bs(&[b"aes128-ctr"]);
    k.mac_c2s = bs(&[b"hmac-sha2-256"]);
    k.mac_s2c = bs(&[b"hmac-sha2-256"]);
    k
}

/// RFC 9142 section 4 (group14-sha256 MUST be implemented) and RFC 8332
/// section 3 (rsa-sha2-256 RECOMMENDED, the RSA host key algorithm OpenSSH
/// 8.8 and later offer in place of ssh-rsa): an OpenSSH 10.6 client with no
/// options completes the key exchange with a server that offers these.
/// OpenSSH's own sshd and russh both negotiate here.
#[test]
fn openssh_default_client_completes_the_exchange() {
    let mut e = identified_offering(modern_server_offer());
    receive(&mut e, Msg::Kexinit(Box::new(openssh_client_offer())));
    flush(&mut e);
    assert!(
        !e.is_closed(),
        "a method and a host key algorithm are common"
    );
    receive(&mut e, Msg::KexdhInit { e: power(2, 12345) });
    let out = messages(&mut e);
    assert!(out.iter().any(|m| matches!(m, Msg::KexdhReply { .. })));
    receive(&mut e, Msg::Newkeys);
    flush(&mut e);
    assert!(!e.is_closed());
    assert!(e.exchange().is_none(), "the exchange completes");
}

/// RFC 8332 section 3: a client that names only "rsa-sha2-512" and
/// "rsa-sha2-256" for an RSA host key, as OpenSSH 8.8 to 10.6 do, negotiates
/// the first of them with a server that offers both. The key exchange
/// method here is one the engine runs, so only the host key algorithm can
/// fail.
#[test]
fn rsa_sha2_host_key_algorithm_is_negotiated() {
    let mut server = offer();
    server.host_key = bs(&[b"rsa-sha2-512", b"rsa-sha2-256", b"ssh-rsa"]);
    let mut e = identified_offering(server);
    let mut client = offer();
    client.host_key = bs(&[b"rsa-sha2-512", b"rsa-sha2-256"]);
    receive(&mut e, Msg::Kexinit(Box::new(client)));
    flush(&mut e);
    assert!(!e.is_closed(), "rsa-sha2-512 is common to both lists");
    let chosen = e
        .exchange()
        .and_then(|x| x.negotiated.as_ref())
        .map(|n| n.host_key.as_ref().to_vec());
    assert_eq!(chosen.as_deref(), Some(&b"rsa-sha2-512"[..]));
}

/// RFC 8308 section 2.2: "Implementations MUST NOT send an incorrect
/// indicator name for their role ... If 'ext-info-c' or 'ext-info-s' ends up
/// being negotiated as a key exchange method, the parties MUST disconnect."
/// A client that sends the server's marker as its only method, to a server
/// that lists that marker, gets no exchange.
#[test]
fn an_indicator_negotiated_as_the_method_disconnects() {
    let mut server = offer();
    server.kex = bs(&[b"ext-info-s", b"diffie-hellman-group14-sha1"]);
    let mut e = identified_offering(server);
    let mut client = offer();
    client.kex = bs(&[b"ext-info-s"]);
    receive(&mut e, Msg::Kexinit(Box::new(client)));
    flush(&mut e);
    assert!(e.is_closed());
    assert!(!e.exchange().is_some_and(|x| x.negotiated.is_some()));
}

/// RFC 4253 section 7.3: keys are taken into use at NEWKEYS, after the key
/// exchange. A NEWKEYS that arrives before the client's KEXDH_INIT has no
/// keys to switch to: the receive keys stay as they are, or the connection
/// ends.
#[test]
fn newkeys_before_the_dh_exchange_switches_no_keys() {
    let mut e = identified();
    receive(&mut e, Msg::Kexinit(Box::new(offer())));
    flush(&mut e);
    let epoch = e.receive_epoch();
    receive(&mut e, Msg::Newkeys);
    flush(&mut e);
    assert!(e.is_closed() || e.receive_epoch() == epoch);
    assert!(e.is_closed() || e.receive_material().is_none());
}

/// RFC 4253 sections 7.1 and 8: the DH reply needs the negotiated method. A
/// KEXDH_INIT before any KEXINIT from the client gets no KEXDH_REPLY.
#[test]
fn dh_init_before_the_client_kexinit_gets_no_reply() {
    let mut e = identified();
    receive(&mut e, Msg::KexdhInit { e: power(2, 12345) });
    let out = messages(&mut e);
    assert!(!out.iter().any(|m| matches!(m, Msg::KexdhReply { .. })));
}

// Rekeying: OpenSSH regress/unittests/kex/test_kex.c and regress/rekey.sh.

/// RFC 4253 section 9: "It is RECOMMENDED that the keys be changed after each
/// gigabyte of transmitted data or after each hour of connection time". An
/// hour on the same keys starts an exchange from the server; just under an
/// hour does not.
#[test]
fn an_hour_on_one_set_of_keys_starts_a_rekey() {
    let mut e = connected();
    e.step(Time(e.now().0 + (3_600_000 - 1) * 1000));
    assert!(
        !messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::Kexinit(_)))
    );
    e.step(Time(e.now().0 + 1000));
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::Kexinit(_)))
    );
}

/// test_kex.c "rekeying client", "rekeying server", "rekeying server2"; RFC
/// 4253 sections 7.2 and 9: exchanges started by either side, one after
/// another, each complete; the session identifier stays the first exchange
/// hash; sequence numbers keep counting (section 6.4).
#[test]
fn rekeys_from_either_side_keep_the_session_identifier() {
    let mut e = identified();
    exchange(&mut e, offer());
    let session = e.session_id().cloned().expect("a session identifier");
    let mut last_send = next_send_sequence(&mut e.clone());
    let mut last_receive = e.receive_sequence();
    for client_starts in [true, false, false, true, false] {
        if client_starts {
            peer_rekey(&mut e, offer());
        } else {
            local_rekey(&mut e, offer());
        }
        assert_eq!(
            e.session_id().map(|s| s.as_ref().to_vec()),
            Some(session.as_ref().to_vec())
        );
        let send = next_send_sequence(&mut e.clone());
        assert!(send > last_send);
        assert!(e.receive_sequence() > last_receive);
        last_send = send;
        last_receive = e.receive_sequence();
    }
}

/// regress/rekey.sh: data crossing several rekeys arrives whole and in order,
/// in both directions (RFC 4253 sections 7.1 and 9).
#[test]
fn data_survives_repeated_rekeys_in_order() {
    let mut e = connected();
    let id = channel(&mut e, 17, 4096, 32);
    let mut sent = Vec::new();
    let mut got = Vec::new();
    for round in 0u8..6 {
        let chunk = [round; 8];
        accepted(
            &mut e,
            Command::SendData {
                id,
                code: None,
                bytes: b(&chunk),
            },
        );
        sent.extend_from_slice(&chunk);
        if round % 2 == 0 {
            accepted(&mut e, Command::Rekey);
        }
        for m in messages(&mut e) {
            if let Msg::ChannelData {
                recipient: 17,
                data,
            } = m
            {
                got.extend_from_slice(data.as_ref());
            }
        }
        if round % 2 == 0 {
            got.extend(
                exchange(&mut e, offer())
                    .into_iter()
                    .filter_map(|o| match o {
                        TransportOutput::Packet(p) => match p.message {
                            Msg::ChannelData {
                                recipient: 17,
                                data,
                            } => Some(data.as_ref().to_vec()),
                            _ => None,
                        },
                        _ => None,
                    })
                    .flatten(),
            );
        } else {
            peer_rekey(&mut e, offer());
        }
        process(
            &mut e,
            Msg::ChannelData {
                recipient: id,
                data: b(&[round + 100; 4]),
            },
        );
        accepted(&mut e, Command::Read { id, bytes: 4 });
        let received: Vec<u8> = notices(&mut e)
            .into_iter()
            .filter_map(|n| match n {
                Notice::Data { id: c, bytes, .. } if c == id => Some(bytes.as_ref().to_vec()),
                _ => None,
            })
            .flatten()
            .collect();
        assert_eq!(received, [round + 100; 4]);
    }
    for m in messages(&mut e) {
        if let Msg::ChannelData {
            recipient: 17,
            data,
        } = m
        {
            got.extend_from_slice(data.as_ref());
        }
    }
    assert_eq!(got, sent);
    assert!(!e.is_closed());
}

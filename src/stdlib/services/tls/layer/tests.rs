//! The layer on rustls's unbuffered API: records decrypted where they
//! arrive and handed up as slices of the chunk they came in, records that
//! arrive in pieces joined first, writes sealed into one buffer each, and
//! the final alert sent with the budget full.

use std::io::{Read, Write};
use std::time::{Duration, UNIX_EPOCH};

use super::*;
use fictionet::stdlib::layer::{Budget, Harness};
use fictionet::stdlib::protocols::x509;
use fictionet::stdlib::services::ca::Ca;
use fictionet::{Cx, Seed};

/// What the client sends, written out.
fn from_client(client: &mut rustls::ClientConnection) -> Vec<u8> {
    let mut bytes = Vec::new();
    while client.wants_write() {
        client.write_tls(&mut bytes).unwrap();
    }
    bytes
}

/// Gives the client `bytes` and returns the plaintext it read.
fn to_client(
    client: &mut rustls::ClientConnection,
    shared: &mut rustls::RunState,
    bytes: &[u8],
) -> Vec<u8> {
    let mut plain = Vec::new();
    let mut rest = bytes;
    while !rest.is_empty() {
        client.read_tls(&mut rest).unwrap();
        client.process_new_packets(shared).unwrap();
        if let Err(error) = client.reader().read_to_end(&mut plain) {
            assert_eq!(error.kind(), io::ErrorKind::WouldBlock);
        }
    }
    plain
}

/// The plaintext the layer handed up, chunk by chunk.
fn taken_up(h: &mut Harness<TlsLayer>) -> Vec<Chunk> {
    let mut up = Vec::new();
    h.driver(|driver, room| driver.send_above(room, |event| {
        if let StreamEvent::Data(chunk) = event {
            up.push(chunk);
        }
        Admit::Taken
    })).unwrap();
    up
}

/// Takes the plaintext the layer hands up into `got`, letting the bytes
/// that wait for it in, until it hands up no more.
fn drain(h: &mut Harness<TlsLayer>, got: &mut Vec<u8>) {
    loop {
        let up = taken_up(h);
        if up.is_empty() {
            return;
        }
        for chunk in up {
            got.extend_from_slice(&chunk);
        }
        h.settle().unwrap();
    }
}

/// A layer that took a client's hello in `version`, on `budget`, and was
/// given its config: the server's first flight is in its output.
fn answered(
    cx: &Cx,
    version: &'static rustls::SupportedProtocolVersion,
    budget: &Budget,
) -> (
    rustls::ClientConnection,
    rustls::RunState,
    Harness<TlsLayer>,
) {
    answered_by(cx, version, budget, TlsLayer::new)
}

/// [`answered`], with the layer `layer` makes for the server's config and
/// its run state.
fn answered_by(
    cx: &Cx,
    version: &'static rustls::SupportedProtocolVersion,
    budget: &Budget,
    layer: impl FnOnce(Arc<ServerConfig>, rustls::RunState) -> TlsLayer,
) -> (
    rustls::ClientConnection,
    rustls::RunState,
    Harness<TlsLayer>,
) {
    let (client, shared, mut h, config) = picking(cx, version, budget, layer);
    h.complete(Some(config)).unwrap();
    (client, shared, h)
}

/// A layer that took a client's hello in `version`, on `budget`, and waits
/// for its pick, with the config and session store the pick is to give it.
fn picking(
    cx: &Cx,
    version: &'static rustls::SupportedProtocolVersion,
    budget: &Budget,
    layer: impl FnOnce(Arc<ServerConfig>, rustls::RunState) -> TlsLayer,
) -> (
    rustls::ClientConnection,
    rustls::RunState,
    Harness<TlsLayer>,
    SelectedConfig,
) {
    let start = UNIX_EPOCH + Duration::from_secs(1_800_000_000);
    let ca = Ca::new(cx, "Layer CA").unwrap();
    let validity = x509::Validity {
        not_before: x509::Time::from_unix(1_700_000_000).unwrap(),
        not_after: x509::Time::from_unix(2_000_000_000).unwrap(),
    };
    let mut roots = rustls::RootCertStore::empty();
    roots.add(ca.cert_der()).unwrap();
    let config = ca
        .issue(cx, &["layer.example"], validity)
        .unwrap()
        .server_config(&Budget::unlimited())
        .unwrap();
    let mut client_config = super::super::client_config_builder()
        .with_protocol_versions(&[version])
        .unwrap()
        .with_root_certificates(roots)
        .with_no_client_auth();
    // Tests seal records rustls itself would not send with its keys.
    client_config.enable_secret_extraction = true;
    let mut shared = fictionet::run::tls_state(cx, start);
    let mut client = rustls::ClientConnection::new(
        Arc::new(client_config),
        "layer.example".try_into().unwrap(),
        &mut shared,
    )
    .unwrap();
    let mut h = Harness::with_budget(
        Seed::from_u64(7),
        layer(config.config.clone(), fictionet::run::tls_state(cx, start)),
        budget.clone(),
    );
    h.push(&from_client(&mut client)).unwrap();
    drop(h.work().unwrap());
    (client, shared, h, config)
}

/// A layer and a client that finished their handshake, in `version`, on
/// `budget`.
fn connected(
    cx: &Cx,
    version: &'static rustls::SupportedProtocolVersion,
    budget: &Budget,
) -> (
    rustls::ClientConnection,
    rustls::RunState,
    Harness<TlsLayer>,
) {
    finished(answered(cx, version, budget), version)
}

/// Runs the handshake of a layer and a client that `answered` it, in
/// `version`, to its end.
fn finished(
    (mut client, mut shared, mut h): (
        rustls::ClientConnection,
        rustls::RunState,
        Harness<TlsLayer>,
    ),
    version: &'static rustls::SupportedProtocolVersion,
) -> (
    rustls::ClientConnection,
    rustls::RunState,
    Harness<TlsLayer>,
) {
    for _ in 0..8 {
        let out = h.take_output();
        assert!(to_client(&mut client, &mut shared, &out).is_empty());
        h.push(&from_client(&mut client)).unwrap();
        if !client.is_handshaking() && !h.layer().is_handshaking() && !h.layer().output_pending() {
            assert!(taken_up(&mut h).is_empty());
            // What the server sent last, such as TLS 1.3's tickets.
            let out = h.take_output();
            assert!(to_client(&mut client, &mut shared, &out).is_empty());
            let layer = h.layer();
            assert!(
                layer.input.is_none() && !layer.pending,
                "{version:?}: {:?} bytes held after the handshake, {:?} of them joined",
                layer.input.as_ref().map(|input| input.len()),
                layer.tls.as_ref().map(|tls| tls.joined()),
            );
            return (client, shared, h);
        }
    }
    panic!("the handshake did not finish");
}

/// A TLS 1.3 record of `kind` carrying `plaintext`, sealed under the
/// client's traffic secrets at sequence number `seq`: what a client may
/// send that rustls's own writer never does.
fn sealed(
    secrets: &rustls::ConnectionTrafficSecrets,
    seq: u64,
    kind: u8,
    plaintext: &[u8],
) -> Vec<u8> {
    use ring::aead;
    use rustls::ConnectionTrafficSecrets::{Aes128Gcm, Aes256Gcm, Chacha20Poly1305};
    let (algorithm, key, iv) = match secrets {
        Aes128Gcm { key, iv } => (&aead::AES_128_GCM, key, iv),
        Aes256Gcm { key, iv } => (&aead::AES_256_GCM, key, iv),
        Chacha20Poly1305 { key, iv } => (&aead::CHACHA20_POLY1305, key, iv),
        _ => panic!("an unknown cipher"),
    };
    let mut nonce = [0u8; aead::NONCE_LEN];
    nonce.copy_from_slice(iv.as_ref());
    for (byte, seq) in nonce[4..].iter_mut().zip(seq.to_be_bytes()) {
        *byte ^= seq;
    }
    // TLSInnerPlaintext: the content, then its real type.
    let mut body = [plaintext, &[kind]].concat();
    let len = u16::try_from(body.len() + algorithm.tag_len()).unwrap();
    let mut record = vec![23, 3, 3];
    record.extend_from_slice(&len.to_be_bytes());
    let key = aead::LessSafeKey::new(aead::UnboundKey::new(algorithm, key.as_ref()).unwrap());
    key.seal_in_place_append_tag(
        aead::Nonce::assume_unique_for_key(nonce),
        aead::Aad::from(&record[..]),
        &mut body,
    )
    .unwrap();
    record.extend_from_slice(&body);
    record
}

fn lab_test(seed: u64, test: impl FnOnce(Cx) + Send + 'static) {
    fictionet::block_on(fictionet::lab(Seed::from_u64(seed), |cx| async move {
        test(cx);
        Ok(())
    }))
    .unwrap();
}

/// Records whole in one chunk are decrypted where they lie and go up as
/// one chunk whose bytes lie within the chunk that brought them: nothing
/// is copied out, and nothing is held once they have gone up.
#[test]
fn records_in_one_chunk_go_up_as_one_slice_of_it() {
    lab_test(1, |cx| {
        for version in [&rustls::version::TLS12, &rustls::version::TLS13] {
            let budget = Budget::new(1 << 20);
            let (mut client, _shared, mut h) = connected(&cx, version, &budget);
            let idle = budget.used();
            let messages: [&[u8]; 3] = [b"one", &[5; 4000], b"three"];
            for message in messages {
                client.writer().write_all(message).unwrap();
            }
            let wire = from_client(&mut client);
            let chunk = Chunk::copy_of(&budget, &wire).unwrap();
            let arrived = chunk.as_ptr_range();
            assert!(matches!(
                h.driver(|driver, room| driver.deliver(room, StreamEvent::Data(chunk))).unwrap(),
                Ok(Admit::Taken)
            ));
            h.driver(|driver, room| driver.run(room)).unwrap().unwrap();
            let up = taken_up(&mut h);
            assert_eq!(up.len(), 1, "{version:?}: one chunk for the records of one");
            assert!(up[0][..] == messages.concat(), "{version:?}");
            let at = up[0].as_ptr_range();
            assert!(
                arrived.start <= at.start && at.end <= arrived.end,
                "{version:?}: the plaintext was copied out of the chunk it came in"
            );
            drop(up);
            assert_eq!(
                budget.used(),
                idle,
                "{version:?}: input held after it went up"
            );
        }
    });
}

/// However the wire is cut into chunks, inside headers, inside records or
/// between them, the plaintext that goes up is what the client wrote, in
/// order, and once it has gone up the layer holds nothing more than it
/// did idle.
#[test]
fn records_cut_anywhere_are_joined_and_go_up_in_order() {
    lab_test(2, |cx| {
        let mut entropy = fictionet::Stream::new(Seed::from_u64(3));
        for version in [&rustls::version::TLS12, &rustls::version::TLS13] {
            let budget = Budget::new(1 << 20);
            let (mut client, _shared, mut h) = connected(&cx, version, &budget);
            // The rounds write more than the client buffers by default.
            client.set_buffer_limit(None);
            let idle = budget.used();
            for round in 0..24u8 {
                let mut sent = Vec::new();
                for record in 0..=round % 4 {
                    let len = 1 + (usize::from(round) * 997 + usize::from(record) * 131) % 20_000;
                    let message = vec![round ^ record; len];
                    client.writer().write_all(&message).unwrap();
                    sent.extend_from_slice(&message);
                }
                let wire = from_client(&mut client);
                let mut got = Vec::new();
                let mut rest = &wire[..];
                while !rest.is_empty() {
                    let mut cut = [0u8; 2];
                    entropy.fill(&mut cut);
                    let most = [1, 3, 5, 6, 64, 1500, 20_000][usize::from(cut[0]) % 7];
                    let take = (1 + usize::from(u16::from_le_bytes(cut)) % most).min(rest.len());
                    h.push(&rest[..take]).unwrap();
                    rest = &rest[take..];
                    drain(&mut h, &mut got);
                }
                let differ = got.iter().zip(&sent).position(|(a, b)| a != b);
                assert!(
                    got == sent,
                    "{version:?}: round {round}: got {} of {} bytes, first difference at {differ:?}",
                    got.len(),
                    sent.len()
                );
                assert_eq!(h.unread(), 0);
                assert_eq!(
                    budget.used(),
                    idle,
                    "{version:?}: round {round} left input held"
                );
            }
        }
    });
}

/// A write goes down sealed in one buffer of exactly its record, which
/// carries its charge, and the client reads back what was written; one
/// larger than a record is taken a record at a time.
#[test]
fn a_write_is_sealed_into_one_buffer_of_its_record() {
    lab_test(3, |cx| {
        for version in [&rustls::version::TLS12, &rustls::version::TLS13] {
            let budget = Budget::new(1 << 20);
            let (mut client, mut shared, mut h) = connected(&cx, version, &budget);
            let idle = budget.used();
            let message: Vec<u8> = (0..40_000u32).map(|i| i as u8).collect();
            let mut write = Some(StreamCommand::Write(
                Chunk::copy_of(&budget, &message).unwrap(),
            ));
            let mut read = Vec::new();
            let mut records = 0;
            while let Some(command) = write.take() {
                match h.driver(|driver, room| driver.command(room, command)).unwrap().unwrap() {
                    Admit::Taken => {}
                    Admit::Partial(rest) | Admit::Blocked(rest) => write = Some(rest),
                    Admit::Closed(_) => panic!("{version:?}: the write was refused"),
                }
                h.driver(|driver, room| driver.run(room)).unwrap().unwrap();
                let mut sent = 0;
                h.driver(|driver, room| driver.send_below(room, |command| {
                    let StreamCommand::Write(bytes) = command else {
                        panic!("{version:?}: expected ciphertext")
                    };
                    assert_eq!(bytes.len(), bytes.capacity(), "{version:?}: spare room");
                    assert!(bytes.charged() >= bytes.capacity(), "{version:?}");
                    records += 1;
                    sent += bytes.len() as u64;
                    read.extend(to_client(&mut client, &mut shared, &bytes));
                    Admit::Taken
                })).unwrap();
                // The carrier below completes what it took.
                if sent != 0 {
                    assert!(matches!(
                        h.driver(|driver, room| driver.deliver(room, StreamEvent::Written(sent))).unwrap(),
                        Ok(Admit::Taken)
                    ));
                }
                let waiting = h.hold(write.take());
                h.settle().unwrap();
                write = Arc::into_inner(waiting).expect("only the test holds it");
                taken_up(&mut h);
            }
            assert!(
                read == message,
                "{version:?}: the client read back otherwise"
            );
            assert!(records >= message.len() / PLAINTEXT, "{version:?}");
            assert_eq!(
                budget.used(),
                idle,
                "{version:?}: a write left a buffer held"
            );
        }
    });
}

/// A `close_notify` goes out with the budget full: the room kept since the
/// first byte pays for its buffer, and the client reads the end.
#[test]
fn a_close_notify_goes_out_with_the_budget_full() {
    lab_test(4, |cx| {
        for version in [&rustls::version::TLS12, &rustls::version::TLS13] {
            let budget = Budget::new(1 << 20);
            let (mut client, mut shared, mut h) = connected(&cx, version, &budget);
            let _full = h.hold(budget.charge(budget.limit() - budget.used()).unwrap());
            assert!(matches!(
                h.driver(|driver, room| driver.command(room, StreamCommand::End)).unwrap(),
                Ok(Admit::Taken)
            ));
            h.settle().unwrap();
            let out = h.take_output();
            assert!(!out.is_empty(), "{version:?}: no close_notify went out");
            assert!(to_client(&mut client, &mut shared, &out).is_empty());
            let mut rest = Vec::new();
            assert_eq!(
                client.reader().read_to_end(&mut rest).unwrap(),
                0,
                "{version:?}"
            );
            assert!(h.ended(), "{version:?}: the stream did not end");
        }
    });
}

/// The session store a pick carries takes a place in the layer's run state,
/// which the budget pays for before the store goes in. With the budget full
/// the answer waits, holding nothing, and goes out once room frees; the
/// place stays paid for as long as the store is there.
#[test]
fn a_picked_session_store_is_paid_for_before_it_goes_in() {
    lab_test(6, |cx| {
        for version in [&rustls::version::TLS12, &rustls::version::TLS13] {
            let budget = Budget::new(1 << 20);
            let (client, shared, mut h, config) = picking(&cx, version, &budget, TlsLayer::new);
            assert!(config.sessions.is_some());
            let full = h.hold(budget.charge(budget.limit() - budget.used()).unwrap());
            h.complete(Some(config)).unwrap();
            h.settle().unwrap();
            assert!(
                h.take_output().is_empty(),
                "{version:?}: answered without room"
            );
            assert!(h.layer().sessions_paid.is_none(), "{version:?}");
            drop(full);
            h.settle().unwrap();
            let (_client, _shared, h) = finished((client, shared, h), version);
            let paid = h.layer().sessions_paid.as_ref().map(Charge::bytes);
            assert_eq!(paid, Some(size_of::<SessionStore>()), "{version:?}");
        }
    });
}

/// A name the world refuses is answered with unrecognized_name with the
/// budget full: the room kept since the first byte pays for the alert's
/// buffer, and the layer reports the refusal once the alert is out.
#[test]
fn a_refusal_goes_out_with_the_budget_full() {
    lab_test(5, |cx| {
        let start = UNIX_EPOCH + Duration::from_secs(1_800_000_000);
        let ca = Ca::new(&cx, "Refusal CA").unwrap();
        let mut roots = rustls::RootCertStore::empty();
        roots.add(ca.cert_der()).unwrap();
        let client_config = Arc::new(
            super::super::client_config_builder()
                .with_safe_default_protocol_versions()
                .unwrap()
                .with_root_certificates(roots)
                .with_no_client_auth(),
        );
        let mut shared = fictionet::run::tls_state(&cx, start);
        let mut client = rustls::ClientConnection::new(
            client_config,
            "nobody.example".try_into().unwrap(),
            &mut shared,
        )
        .unwrap();
        let budget = Budget::new(1 << 20);
        let layer = TlsLayer::selecting(
            |_| Pick::<_, AtOnce<Option<SelectedConfig>>>::Now(None),
            fictionet::run::tls_state(&cx, start),
        );
        let mut h = Harness::with_budget(Seed::from_u64(8), layer, budget.clone());
        h.push(&from_client(&mut client)).unwrap();
        assert!(h.work().unwrap().is_some());
        let _full = h.hold(budget.charge(budget.limit() - budget.used()).unwrap());
        let failure = h.complete(None).unwrap_err();
        assert!(matches!(failure, HandshakeError::Rejected), "{failure:?}");
        let out = h.take_output();
        assert!(!out.is_empty(), "no alert went out");
        let mut rest = &out[..];
        client.read_tls(&mut rest).unwrap();
        assert_eq!(
            client.process_new_packets(&mut shared).unwrap_err(),
            rustls::Error::AlertReceived(rustls::AlertDescription::UnrecognisedName)
        );
    });
}

/// An application data record with no plaintext hands nothing up, so it
/// cannot read as the end of the stream above; the records after it go
/// up as before.
#[test]
fn an_empty_record_hands_nothing_up() {
    lab_test(6, |cx| {
        let budget = Budget::new(1 << 20);
        let (client, _shared, mut h) = connected(&cx, &rustls::version::TLS13, &budget);
        let (seq, secrets) = client.dangerous_extract_secrets().unwrap().tx;
        h.push(&sealed(&secrets, seq, 23, b"")).unwrap();
        let up = taken_up(&mut h);
        assert!(
            up.iter().all(|chunk| !chunk.is_empty()),
            "an empty chunk went up for an empty record"
        );
        let wire = [
            sealed(&secrets, seq + 1, 23, b"before"),
            sealed(&secrets, seq + 2, 23, b""),
            sealed(&secrets, seq + 3, 23, b"after"),
        ]
        .concat();
        h.push(&wire).unwrap();
        let mut got = Vec::new();
        drain(&mut h, &mut got);
        assert_eq!(got, b"beforeafter");
        assert!(h.layer().failure().is_none());
    });
}

/// A handshake message sent a byte a record, each record in a chunk of
/// its own, holds no more than the most a message may be joined in: the
/// connection fails once its parts would need more, before the message is
/// whole.
#[test]
fn a_message_joined_from_many_records_is_held_to_the_limit() {
    lab_test(7, |cx| {
        let budget = Budget::new(1 << 22);
        let (_client, _shared, mut h) = answered(&cx, &rustls::version::TLS12, &budget);
        let idle = budget.used();
        // A client_key_exchange that says it is 60,000 bytes long, in
        // plaintext records as the client's flight is in TLS 1.2.
        let size: u32 = 60_000;
        let message: Vec<u8> = [16]
            .into_iter()
            .chain(size.to_be_bytes()[1..].iter().copied())
            .chain(std::iter::repeat_n(7, size as usize))
            .collect();
        // rustls's buffered reader joins a message in at most 64 KiB; a
        // buffer that doubles toward it may be paid for twice that.
        let most = 2 * 0xffff;
        let mut failure = None;
        let mut sent = 0;
        for byte in &message {
            sent += 1;
            if let Err(error) = h.push(&[22, 3, 3, 0, 1, *byte]) {
                failure = Some(error);
                break;
            }
            let held = budget.used() - idle;
            assert!(
                held <= most,
                "{held} bytes held after {sent} records of a message being joined"
            );
        }
        assert!(
            sent < message.len(),
            "the connection took the whole message"
        );
        assert!(
            matches!(failure, Some(HandshakeError::Failed(_))),
            "{failure:?}"
        );
    });
}

/// A handshake given a deadline has a timer until it finishes. One that
/// has not finished when the timer goes off fails with
/// [`HandshakeError::TimedOut`]; one that has finished keeps no timer and
/// goes on past the deadline. A deadline already passed when the layer is
/// first called fails the handshake at once.
#[test]
fn the_handshake_deadline_fails_only_an_unfinished_handshake() {
    lab_test(9, |cx| {
        // Each connection has a budget of its own.
        let version = &rustls::version::TLS13;
        let grace = Duration::from_secs(5);
        let by = Instant::ZERO + grace;
        let timed = |config, shared| TlsLayer::new(config, shared).handshake_by(by);

        let (_client, _, mut h) = answered_by(&cx, version, &Budget::unlimited(), timed);
        assert_eq!(h.view().deadline(), Some(by));
        let late = h.advance(grace);
        assert!(matches!(late, Err(HandshakeError::TimedOut)), "{late:?}");

        let (_client, _, mut h) = finished(
            answered_by(&cx, version, &Budget::unlimited(), timed),
            version,
        );
        assert_eq!(h.view().deadline(), None);
        h.advance(grace).unwrap();
        assert!(h.layer().failure().is_none());

        let passed = TlsLayer::selecting(
            |_| Pick::<_, AtOnce<Option<SelectedConfig>>>::Now(None),
            fictionet::run::tls_state(&cx, UNIX_EPOCH),
        )
        .handshake_by(Instant::ZERO);
        let mut h = Harness::new(Seed::from_u64(7), passed);
        let late = h.settle();
        assert!(matches!(late, Err(HandshakeError::TimedOut)), "{late:?}");
        assert_eq!(h.view().deadline(), None);
    });
}

use super::front::emit;
use super::*;
use alloc::vec::Vec;
use fictionet_codec::Parse;
use fictionet_core::{FromIter, Stream};
use fictionet_crypto::{Aes128Gcm, Ed25519, Sha256, Signature, X25519};

type TestServer<R, const N: usize> = Server<X25519, Ed25519, Sha256, Aes128Gcm, R, N>;

// An Ed25519 key pair from RFC 8032 section 7.1.
const SEED: [u8; 32] = [
    0x9d, 0x61, 0xb1, 0x9d, 0xef, 0xfd, 0x5a, 0x60, 0xba, 0x84, 0x4a, 0xf4, 0x92, 0xec, 0x2c, 0xc4,
    0x44, 0x49, 0xc5, 0x69, 0x7b, 0x32, 0x69, 0x19, 0x70, 0x3b, 0xac, 0x03, 0x1c, 0xae, 0x7f, 0x60,
];
const PUBLIC: [u8; 32] = [
    0xd7, 0x5a, 0x98, 0x01, 0x82, 0xb1, 0x0a, 0xb7, 0xd5, 0x4b, 0xfe, 0xd3, 0xc9, 0x64, 0x07, 0x3a,
    0x0e, 0xe1, 0x72, 0xf3, 0xda, 0xa6, 0x23, 0x25, 0xaf, 0x02, 0x1a, 0x68, 0xf7, 0x07, 0x51, 0x1a,
];

struct Rng(Stream);
impl Random for Rng {
    fn fill(&mut self, out: &mut [u8]) {
        self.0.fill(out);
    }
}
fn random(seed: u8) -> impl Random {
    Rng(Stream::new([seed; 32]))
}

fn server<const N: usize>() -> Result<TestServer<impl Random, N>, Error> {
    TestServer::new(
        random(7),
        Ed25519::private(&SEED)?,
        PUBLIC,
        65536,
        32755,
        100,
    )
}

fn drain<S: Source<u8>>(source: &mut S) -> Result<([u8; WIRE], usize), Error> {
    let mut out = [0; WIRE];
    let mut used = 0usize;
    let mut running = true;
    let mut result = Ok(());
    while running {
        match source.next() {
            Some(byte) => match out.get_mut(used) {
                Some(slot) => {
                    *slot = byte;
                    used = used.saturating_add(1);
                }
                None => {
                    result = Err(Error::Limit);
                    running = false;
                }
            },
            None => running = false,
        }
    }
    result?;
    Ok((out, used))
}

fn feed<R: Random, const N: usize>(
    server: &mut TestServer<R, N>,
    bytes: &[u8],
) -> Result<(), Error> {
    let mut buffer = [0; WIRE];
    let end = put(&mut buffer, 0, bytes)?;
    let mut piece = Piece::new(buffer);
    piece.truncate(end);
    server.step(Time(0), &mut piece);
    if !piece.is_empty() && server.state() != State::Closed {
        Err(Error::State)
    } else {
        Ok(())
    }
}

fn command<R: Random, const N: usize>(
    server: &mut TestServer<R, N>,
    command: Command<Vec<u8>>,
) -> Result<(), Error> {
    let mut source = FromIter(core::iter::once(command));
    server.step(Time(0), &mut source);
    if source.0.next().is_some() {
        Err(Error::State)
    } else {
        Ok(())
    }
}

fn event<R: Random, const N: usize>(server: &mut TestServer<R, N>) -> Result<Event, Error> {
    Source::<Result<Event, Error>>::next(server).ok_or(Error::State)?
}

/// Reads one message at the time every test feeds its bytes.
fn read<L: Layout<'static, Error = wire::Error>>(bytes: &[u8]) -> Result<L::Value, Error>
where
    L::Parser: Parse<Error = wire::Error>,
{
    front::read::<L>(Time(0), bytes)
}

fn clear_payload(bytes: &[u8]) -> Result<(Span, usize), Error> {
    let mut parser = wire::Packet::parser();
    let mut source = Piece::new(bytes);
    parser.step(Time(0), &mut source);
    parser.end()?;
    let value = parser.next().ok_or(Error::Limit)??.found();
    Ok((value.payload, source.start()))
}

fn frame<'a, L: Layout<'a, Error = wire::Error>>(
    value: &L::Value,
    bytes: &'a [u8],
    protection: Option<(&Aes128Gcm, [u8; 12])>,
) -> Result<([u8; WIRE], usize), Error> {
    let mut out = [0; WIRE];
    let payload = emit::<L>(out.get_mut(5..).ok_or(Error::Limit)?, value, bytes)?;
    let (block, overhead) = if protection.is_some() {
        (16usize, 1usize)
    } else {
        (8usize, 5usize)
    };
    let unpadded = payload.checked_add(overhead).ok_or(Error::Limit)?;
    let mut padding = 4usize;
    while !unpadded.saturating_add(padding).is_multiple_of(block) {
        padding = padding.checked_add(1).ok_or(Error::Limit)?;
    }
    let length = payload.saturating_add(padding).saturating_add(1);
    let end = length.saturating_add(4);
    put(
        &mut out,
        0,
        &u32::try_from(length)
            .map_err(|_| Error::Limit)?
            .to_be_bytes(),
    )?;
    *out.get_mut(4).ok_or(Error::Limit)? = u8::try_from(padding).map_err(|_| Error::Limit)?;
    if let Some((cipher, iv)) = protection {
        let aad: [u8; 4] = out
            .get(..4)
            .ok_or(Error::Limit)?
            .try_into()
            .map_err(|_| Error::Limit)?;
        let mut tag = [0; 16];
        cipher.seal(
            &iv,
            &aad,
            out.get_mut(4..end).ok_or(Error::Limit)?,
            &mut tag,
        )?;
        let end = put(&mut out, end, &tag)?;
        Ok((out, end))
    } else {
        Ok((out, end))
    }
}

struct Peer {
    send: Aes128Gcm,
    send_iv: [u8; 12],
    receive: Aes128Gcm,
    receive_iv: [u8; 12],
}

impl Peer {
    fn send<'a, L: Layout<'a, Error = wire::Error>, R: Random, const N: usize>(
        &mut self,
        server: &mut TestServer<R, N>,
        message: &L::Value,
        bytes: &'a [u8],
    ) -> Result<(), Error> {
        let (out, end) = frame::<L>(message, bytes, Some((&self.send, self.send_iv)))?;
        next_iv(&mut self.send_iv)?;
        feed(server, out.get(..end).ok_or(Error::Limit)?)
    }

    fn receive<R: Random, const N: usize>(
        &mut self,
        server: &mut TestServer<R, N>,
    ) -> Result<([u8; WIRE], Span), Error> {
        let mut bytes = [0; WIRE];
        for at in 0..4 {
            *bytes.get_mut(at).ok_or(Error::Limit)? =
                Source::<u8>::next(server).ok_or(Error::State)?;
        }
        let length = u32::from_be_bytes(
            bytes
                .get(..4)
                .ok_or(Error::Limit)?
                .try_into()
                .map_err(|_| Error::Limit)?,
        );
        let end = usize::try_from(length)
            .map_err(|_| Error::Limit)?
            .checked_add(20)
            .ok_or(Error::Limit)?;
        for at in 4..end {
            *bytes.get_mut(at).ok_or(Error::Limit)? =
                Source::<u8>::next(server).ok_or(Error::State)?;
        }
        let body_end = end.checked_sub(16).ok_or(Error::Limit)?;
        let tag: [u8; 16] = bytes
            .get(body_end..end)
            .ok_or(Error::Limit)?
            .try_into()
            .map_err(|_| Error::Limit)?;
        let aad: [u8; 4] = bytes
            .get(..4)
            .ok_or(Error::Limit)?
            .try_into()
            .map_err(|_| Error::Limit)?;
        self.receive.open(
            &self.receive_iv,
            &aad,
            bytes.get_mut(4..body_end).ok_or(Error::Limit)?,
            &tag,
        )?;
        next_iv(&mut self.receive_iv)?;
        let padding = usize::from(*bytes.get(4).ok_or(Error::Limit)?);
        let payload = Span {
            start: 5,
            end: body_end.checked_sub(padding).ok_or(Error::Limit)?,
        };
        Ok((bytes, payload))
    }
}

fn awaiting_password() -> Result<(TestServer<impl Random, 2>, Peer, u64), Error> {
    let mut server = server()?;
    let (server_version, version_len) = drain(&mut server)?;
    let client_version = b"SSH-2.0-independent_client";
    let mut version = [0; 128];
    let end = put(&mut version, 0, client_version)?;
    let end = put(&mut version, end, b"\r\n")?;
    feed(&mut server, version.get(..end).ok_or(Error::Limit)?)?;
    let (server_offer, server_offer_len) = drain(&mut server)?;
    let (server_kex, _) = clear_payload(server_offer.get(..server_offer_len).ok_or(Error::Limit)?)?;
    let server_payload = server_kex.of(&server_offer).ok_or(Error::Limit)?;
    let wire::Message::KexInit(mut offer) = read::<wire::Message>(server_payload)? else {
        return Err(Error::State);
    };
    offer.cookie = [31; 16];
    let (client_offer, client_offer_len) =
        frame::<wire::Message>(&wire::Message::KexInit(offer), server_payload, None)?;
    feed(
        &mut server,
        client_offer.get(..client_offer_len).ok_or(Error::Limit)?,
    )?;
    assert!(matches!(server.state(), State::Exchange));
    let mut rng = random(19);
    let (private, public) = X25519::offer(&mut rng);
    let (init, init_len) = frame::<exchange::Message>(
        &exchange::Message::Init(exchange::Init {
            public: Span {
                start: 0,
                end: public.len(),
            },
        }),
        &public,
        None,
    )?;
    feed(&mut server, init.get(..init_len).ok_or(Error::Limit)?)?;
    let (reply, reply_len) = drain(&mut server)?;
    let (reply_payload, consumed) = clear_payload(reply.get(..reply_len).ok_or(Error::Limit)?)?;
    let reply_payload = reply_payload.of(&reply).ok_or(Error::Limit)?;
    let exchange::Message::Reply(response) = read::<exchange::Message>(reply_payload)? else {
        return Err(Error::State);
    };
    let (newkeys, _) = clear_payload(reply.get(consumed..reply_len).ok_or(Error::Limit)?)?;
    assert!(matches!(
        read::<wire::Message>(
            newkeys
                .of(reply.get(consumed..reply_len).ok_or(Error::Limit)?)
                .ok_or(Error::Limit)?
        )?,
        wire::Message::NewKeys(_)
    ));
    let shared = X25519::finish(
        &private,
        response.public.of(reply_payload).ok_or(Error::Limit)?,
    )?;
    let (client_payload, _) =
        clear_payload(client_offer.get(..client_offer_len).ok_or(Error::Limit)?)?;
    let mut hash = Sha256::new();
    hash_string(&mut hash, client_version)?;
    hash_string(
        &mut hash,
        server_version
            .get(..version_len.saturating_sub(2))
            .ok_or(Error::Limit)?,
    )?;
    hash_string(
        &mut hash,
        client_payload.of(&client_offer).ok_or(Error::Limit)?,
    )?;
    hash_string(&mut hash, server_payload)?;
    hash_string(
        &mut hash,
        response.host_key.of(reply_payload).ok_or(Error::Limit)?,
    )?;
    hash_string(&mut hash, &public)?;
    hash_string(
        &mut hash,
        response.public.of(reply_payload).ok_or(Error::Limit)?,
    )?;
    hash_secret(&mut hash, &shared)?;
    let hash = hash.finish();
    let signature = response.signature.of(reply_payload).ok_or(Error::Limit)?;
    let signature = signature
        .get(signature.len().checked_sub(64).ok_or(Error::Limit)?..)
        .ok_or(Error::Limit)?;
    Ed25519::verify(&PUBLIC, &hash, signature)?;
    let receive_iv = derive::<Sha256>(&shared, &hash, b'B', &hash)?;
    let send_iv = derive::<Sha256>(&shared, &hash, b'A', &hash)?;
    let send_key = derive::<Sha256>(&shared, &hash, b'C', &hash)?;
    let receive_key = derive::<Sha256>(&shared, &hash, b'D', &hash)?;
    let mut peer = Peer {
        send: Aes128Gcm::new(send_key.get(..16).ok_or(Error::Limit)?)?,
        receive: Aes128Gcm::new(receive_key.get(..16).ok_or(Error::Limit)?)?,
        send_iv: send_iv
            .get(..12)
            .ok_or(Error::Limit)?
            .try_into()
            .map_err(|_| Error::Limit)?,
        receive_iv: receive_iv
            .get(..12)
            .ok_or(Error::Limit)?
            .try_into()
            .map_err(|_| Error::Limit)?,
    };
    let (newkeys, end) = frame::<wire::Message>(&wire::Message::NewKeys([]), &[], None)?;
    feed(&mut server, newkeys.get(..end).ok_or(Error::Limit)?)?;
    peer.send::<wire::Message, _, 2>(
        &mut server,
        &wire::Message::ServiceRequest(wire::ServiceRequest {
            name: Span { start: 0, end: 12 },
        }),
        b"ssh-userauth",
    )?;
    let (reply, payload) = peer.receive(&mut server)?;
    assert!(matches!(
        read::<wire::Message>(payload.of(&reply).ok_or(Error::Limit)?)?,
        wire::Message::ServiceAccept(_)
    ));
    let mut credentials = [0; 128];
    let user_end = put(&mut credentials, 0, b"visitor")?;
    let service_end = put(&mut credentials, user_end, b"ssh-connection")?;
    let method_end = put(&mut credentials, service_end, b"password")?;
    let body_at = method_end;
    let body_end = put(&mut credentials, body_at, &[0])?;
    let body_end = string(&mut credentials, body_end, b"credential")?;
    peer.send::<auth::Message, _, 2>(
        &mut server,
        &auth::Message::Request(auth::Request {
            user: Span {
                start: 0,
                end: user_end,
            },
            service: Span {
                start: user_end,
                end: service_end,
            },
            method: Span {
                start: service_end,
                end: method_end,
            },
            data: Span {
                start: body_at,
                end: body_end,
            },
        }),
        &credentials,
    )?;
    let Event::Password {
        pending,
        user,
        password,
    } = event(&mut server)?
    else {
        return Err(Error::State);
    };
    assert!(core::str::from_utf8(server.bytes(user)?).is_ok());
    assert!(!server.bytes(password)?.is_empty());
    assert!(matches!(server.state(), State::Authentication));
    Ok((server, peer, pending))
}

fn connected() -> Result<(TestServer<impl Random, 2>, Peer), Error> {
    let (mut server, mut peer, pending) = awaiting_password()?;
    command(
        &mut server,
        Command::Authenticate {
            pending,
            accepted: true,
        },
    )?;
    let (reply, payload) = peer.receive(&mut server)?;
    assert!(matches!(
        read::<auth::Message>(payload.of(&reply).ok_or(Error::Limit)?)?,
        auth::Message::Success(_)
    ));
    assert!(matches!(server.state(), State::Connection));
    Ok((server, peer))
}

#[test]
fn window_credit_is_exact_and_wrapping_is_detected() {
    let values = [0, 1, 31, u32::MAX / 2, u32::MAX.saturating_sub(1), u32::MAX];
    for window in values {
        for bytes in values {
            let sum = u64::from(window).saturating_add(u64::from(bytes));
            match increase(window, bytes) {
                Some(credit) => assert!(u64::from(credit) == sum && sum <= u64::from(u32::MAX)),
                None => {
                    assert!(sum > u64::from(u32::MAX));
                    assert!(u64::from(window.wrapping_add(bytes)) != sum);
                }
            }
            for packet in values {
                match decrease(window, bytes, packet) {
                    Some(credit) => assert!(
                        bytes <= packet
                            && u64::from(credit).saturating_add(u64::from(bytes))
                                == u64::from(window)
                    ),
                    None => assert!(bytes > packet || bytes > window),
                }
            }
        }
    }
}

fn version_cut(bytes: &[u8], cut: usize) -> Result<(), Error> {
    let mut server = server::<0>()?;
    drain(&mut server)?;
    let (first, second) = bytes.split_at_checked(cut).ok_or(Error::Limit)?;
    if !first.is_empty() {
        feed(&mut server, first)?;
    }
    if !second.is_empty() {
        feed(&mut server, second)?;
    }
    assert!(matches!(server.state(), State::Algorithms));
    let (out, end) = drain(&mut server)?;
    let (payload, _) = clear_payload(out.get(..end).ok_or(Error::Limit)?)?;
    assert!(matches!(
        read::<wire::Message>(payload.of(&out).ok_or(Error::Limit)?)?,
        wire::Message::KexInit(_)
    ));
    Ok(())
}

#[test]
fn version_exchange_does_not_depend_on_input_cuts() {
    for bytes in [&b"SSH-2.0-client\r\n"[..], &b"SSH-2.0-client comment\n"[..]] {
        for cut in 0..=bytes.len() {
            assert!(version_cut(bytes, cut).is_ok());
        }
    }
}

#[test]
fn unsupported_versions_never_reach_key_exchange() -> Result<(), Error> {
    let mut server = server::<0>()?;
    drain(&mut server)?;
    feed(&mut server, b"SSH-3.0-client\r\n")?;
    assert!(matches!(server.state(), State::Closed));
    assert!(Source::<Result<Event, Error>>::next(&mut server).is_some_and(|event| event.is_err()));
    Ok(())
}

#[test]
fn key_exchange_authentication_and_channels_preserve_credit() -> Result<(), Error> {
    let (mut server, mut peer) = connected()?;
    peer.send::<channel::Message, _, 2>(
        &mut server,
        &channel::Message::ChannelOpen(channel::ChannelOpen {
            head: channel::OpenHead {
                sender: 17,
                window: 1024,
                max_packet: 512,
            },
            request: channel::OpenKind::Session([]),
        }),
        &[],
    )?;
    let (reply, payload) = peer.receive(&mut server)?;
    let channel::Message::ChannelOpenConfirmation(open) =
        read::<channel::Message>(payload.of(&reply).ok_or(Error::Limit)?)?
    else {
        return Err(Error::State);
    };
    let Event::Opened { channel: id } = event(&mut server)? else {
        return Err(Error::State);
    };
    assert!(open.sender == id && open.max_packet > 0);
    let Event::Writable { channel, more } = event(&mut server)? else {
        return Err(Error::State);
    };
    assert!(channel == id && more > 0);
    command(
        &mut server,
        Command::Read {
            channel: id,
            more: usize::MAX,
        },
    )?;
    let original = *server
        .channels
        .get(server.channel(id).ok_or(Error::Channel)?)
        .ok_or(Error::Channel)?;
    let data = b"input split across the channel";
    peer.send::<channel::Message, _, 2>(
        &mut server,
        &channel::Message::Data(channel::Data {
            recipient: id,
            data: Span {
                start: 0,
                end: data.len(),
            },
        }),
        data,
    )?;
    let Event::Data {
        channel,
        data: received,
        ..
    } = event(&mut server)?
    else {
        return Err(Error::State);
    };
    assert!(channel == id && server.bytes(received)? == data);
    let remaining = server
        .channels
        .get(server.channel(id).ok_or(Error::Channel)?)
        .ok_or(Error::Channel)?
        .receive;
    assert!(u64::from(remaining).saturating_add(data.len() as u64) == u64::from(original.receive));
    let (reply, payload) = peer.receive(&mut server)?;
    let channel::Message::WindowAdjust(adjust) =
        read::<channel::Message>(payload.of(&reply).ok_or(Error::Limit)?)?
    else {
        return Err(Error::State);
    };
    assert!(u64::from(adjust.bytes) == data.len() as u64);
    let replenished = server
        .channels
        .get(server.channel(id).ok_or(Error::Channel)?)
        .ok_or(Error::Channel)?
        .receive;
    assert!(u64::from(replenished) == u64::from(remaining).saturating_add(u64::from(adjust.bytes)));
    assert!(more >= data.len());
    command(&mut server, data_command(id, data)?)?;
    let (reply, payload) = peer.receive(&mut server)?;
    let payload = payload.of(&reply).ok_or(Error::Limit)?;
    let channel::Message::Data(sent) = read::<channel::Message>(payload)? else {
        return Err(Error::State);
    };
    assert!(sent.recipient == original.peer && sent.data.of(payload) == Some(&data[..]));
    let credit = server
        .channels
        .get(server.channel(id).ok_or(Error::Channel)?)
        .ok_or(Error::Channel)?
        .send;
    assert!(u64::from(credit).saturating_add(data.len() as u64) == u64::from(original.send));
    peer.send::<channel::Message, _, 2>(
        &mut server,
        &channel::Message::WindowAdjust(channel::WindowAdjust {
            recipient: id,
            bytes: u32::MAX,
        }),
        &[],
    )?;
    assert!(matches!(event(&mut server), Err(Error::Window)));
    assert!(matches!(server.state(), State::Closed));
    Ok(())
}

#[test]
fn authentication_tags_are_checked_before_service_transitions() -> Result<(), Error> {
    let (mut server, peer) = connected()?;
    let (mut bytes, end) = frame::<channel::Message>(
        &channel::Message::RequestFailure([]),
        &[],
        Some((&peer.send, peer.send_iv)),
    )?;
    let last = bytes
        .get_mut(end.checked_sub(1).ok_or(Error::Limit)?)
        .ok_or(Error::Limit)?;
    *last ^= 0x80;
    feed(&mut server, bytes.get(..end).ok_or(Error::Limit)?)?;
    assert!(matches!(
        event(&mut server),
        Err(Error::Crypto(fictionet_crypto::Error::Tag))
    ));
    assert!(matches!(server.state(), State::Closed));
    Ok(())
}

#[test]
fn connection_messages_are_unavailable_before_authentication() {
    for state in [
        State::Version,
        State::Algorithms,
        State::Exchange,
        State::NewKeys,
        State::Service,
        State::Authentication,
        State::Closed,
    ] {
        for resume in [State::Service, State::Authentication, State::Connection] {
            assert!(transition(state, Message::Connection, resume).is_none());
        }
    }
}

fn negotiate(names: &[u8], guess: bool) -> Result<TestServer<impl Random, 0>, Error> {
    let mut server = server::<0>()?;
    drain(&mut server)?;
    feed(&mut server, b"SSH-2.0-client\r\n")?;
    let (out, end) = drain(&mut server)?;
    let (payload, _) = clear_payload(out.get(..end).ok_or(Error::Limit)?)?;
    let payload = payload.of(&out).ok_or(Error::Limit)?;
    let wire::Message::KexInit(mut offer) = read::<wire::Message>(payload)? else {
        return Err(Error::State);
    };
    let mut source = [0; WIRE];
    let start = put(&mut source, 0, payload)?;
    let end = put(&mut source, start, names)?;
    offer.kex_algorithms = Span { start, end };
    offer.first_kex_packet_follows.value = u8::from(guess);
    let (out, end) = frame::<wire::Message>(&wire::Message::KexInit(offer), &source, None)?;
    feed(&mut server, out.get(..end).ok_or(Error::Limit)?)?;
    Ok(server)
}

#[test]
fn algorithm_lists_require_a_common_method() -> Result<(), Error> {
    let mut server = negotiate(b"unavailable", false)?;
    assert!(matches!(event(&mut server), Err(Error::Algorithm)));
    assert!(matches!(server.state(), State::Closed));
    Ok(())
}

#[test]
fn an_incorrect_algorithm_guess_discards_only_the_guessed_packet() -> Result<(), Error> {
    let mut server = negotiate(b"unavailable,curve25519-sha256", true)?;
    assert!(matches!(server.state(), State::Exchange));
    let (out, end) = frame::<exchange::Message>(
        &exchange::Message::Init(exchange::Init {
            public: Span { start: 0, end: 32 },
        }),
        &[0; 32],
        None,
    )?;
    feed(&mut server, out.get(..end).ok_or(Error::Limit)?)?;
    assert!(matches!(server.state(), State::Exchange));
    assert!(Source::<Result<Event, Error>>::next(&mut server).is_none());
    feed(&mut server, out.get(..end).ok_or(Error::Limit)?)?;
    assert!(matches!(
        event(&mut server),
        Err(Error::Crypto(fictionet_crypto::Error::Share))
    ));
    Ok(())
}

#[test]
fn unknown_messages_receive_unimplemented_without_changing_phase() -> Result<(), Error> {
    let (mut server, mut peer) = connected()?;
    let sequence = server.sequence;
    peer.send::<wire::Message, _, 2>(
        &mut server,
        &wire::Message::Other(200, wire::Unknown { data: Span::EMPTY }),
        &[],
    )?;
    let (out, payload) = peer.receive(&mut server)?;
    let wire::Message::Unimplemented(reply) =
        read::<wire::Message>(payload.of(&out).ok_or(Error::Limit)?)?
    else {
        return Err(Error::State);
    };
    assert!(reply.sequence == sequence);
    assert!(matches!(server.state(), State::Connection));
    Ok(())
}

#[test]
fn passwords_have_the_utf8_encoding_required_by_the_authentication_protocol() {
    for password in [
        &b""[..],
        b"ascii",
        "λ".as_bytes(),
        b"\xff",
        b"\xc0\x80",
        b"\xe2\x82",
    ] {
        let mut bytes = [0; 32];
        let encoded = string(&mut bytes, 1, password);
        assert!(encoded.is_ok_and(|end| {
            let parsed = bytes
                .get(..end)
                .is_some_and(|bytes| read::<auth::Password>(bytes).is_ok());
            parsed == core::str::from_utf8(password).is_ok()
        }));
    }
}

fn open<R: Random>(
    server: &mut TestServer<R, 2>,
    peer: &mut Peer,
    sender: u32,
    window: u32,
) -> Result<(u32, usize), Error> {
    peer.send::<channel::Message, _, 2>(
        server,
        &channel::Message::ChannelOpen(channel::ChannelOpen {
            head: channel::OpenHead {
                sender,
                window,
                max_packet: 512,
            },
            request: channel::OpenKind::Session([]),
        }),
        &[],
    )?;
    let (bytes, payload) = peer.receive(server)?;
    let channel::Message::ChannelOpenConfirmation(open) =
        read::<channel::Message>(payload.of(&bytes).ok_or(Error::Limit)?)?
    else {
        return Err(Error::State);
    };
    let Event::Opened { channel } = event(server)? else {
        return Err(Error::State);
    };
    assert!(channel == open.sender && open.recipient == sender);
    let more = if window == 0 {
        0
    } else {
        let Event::Writable { channel: id, more } = event(server)? else {
            return Err(Error::State);
        };
        assert!(id == channel && more <= usize::try_from(window).map_err(|_| Error::Limit)?);
        more
    };
    Ok((channel, more))
}

fn request<R: Random>(
    server: &mut TestServer<R, 2>,
    peer: &mut Peer,
    id: u32,
) -> Result<u64, Error> {
    peer.send::<channel::Message, _, 2>(
        server,
        &channel::Message::ChannelRequest(channel::ChannelRequest {
            recipient: id,
            request: channel::Request {
                head: channel::RequestHead {
                    want_reply: wire::Boolean { value: 1 },
                },
                request: channel::SessionRequest::Shell([]),
            },
        }),
        &[],
    )?;
    let Event::Request {
        pending, channel, ..
    } = event(server)?
    else {
        return Err(Error::State);
    };
    assert!(channel == id);
    Ok(pending)
}

fn data_command(id: u32, bytes: &[u8]) -> Result<Command<Vec<u8>>, Error> {
    Ok(Command::Data {
        channel: id,
        data: piece(bytes)?,
    })
}

#[test]
fn decisions_are_named_answered_once_and_replied_in_channel_order() -> Result<(), Error> {
    let (mut server, mut peer) = connected()?;
    let (id, _) = open(&mut server, &mut peer, 71, 64)?;
    let first = request(&mut server, &mut peer, id)?;
    let second = request(&mut server, &mut peer, id)?;
    assert!(second > first);
    command(
        &mut server,
        Command::Authenticate {
            pending: first,
            accepted: true,
        },
    )?;
    command(
        &mut server,
        Command::RequestResult {
            pending: second,
            accepted: false,
        },
    )?;
    assert!(Source::<u8>::next(&mut server).is_none());
    command(
        &mut server,
        Command::RequestResult {
            pending: first,
            accepted: true,
        },
    )?;
    command(
        &mut server,
        Command::RequestResult {
            pending: first,
            accepted: false,
        },
    )?;
    let (bytes, payload) = peer.receive(&mut server)?;
    assert!(matches!(
        read::<channel::Message>(payload.of(&bytes).ok_or(Error::Limit)?)?,
        channel::Message::ChannelSuccess(_)
    ));
    let (bytes, payload) = peer.receive(&mut server)?;
    assert!(matches!(
        read::<channel::Message>(payload.of(&bytes).ok_or(Error::Limit)?)?,
        channel::Message::ChannelFailure(_)
    ));
    assert!(Source::<u8>::next(&mut server).is_none());
    assert!(
        server
            .channels
            .get(server.channel(id).ok_or(Error::Channel)?)
            .ok_or(Error::Channel)?
            .started
    );
    Ok(())
}

#[test]
fn authentication_requires_the_pending_name_and_timeout_defeats_late_answers() -> Result<(), Error>
{
    let (mut server, mut peer, pending) = awaiting_password()?;
    command(
        &mut server,
        Command::Authenticate {
            pending: pending.checked_add(1).ok_or(Error::Limit)?,
            accepted: true,
        },
    )?;
    assert!(matches!(server.state(), State::Authentication));
    assert!(Source::<u8>::next(&mut server).is_none());
    let mut empty = FromIter(core::iter::empty::<Command<Vec<u8>>>());
    let deadline = server.step(Time(1), &mut empty).ok_or(Error::State)?;
    assert!(deadline > Time(1));
    server.step(deadline, &mut empty);
    command(
        &mut server,
        Command::Authenticate {
            pending,
            accepted: true,
        },
    )?;
    assert!(matches!(event(&mut server), Err(Error::Timeout)));
    assert!(matches!(server.state(), State::Closed));
    assert!(Source::<u8>::next(&mut server).is_none());
    // The peer's cipher has no success packet to accept.
    assert!(peer.receive(&mut server).is_err());
    Ok(())
}

#[test]
fn expired_requests_free_their_table_and_channel_names_never_return() -> Result<(), Error> {
    let (mut server, mut peer) = connected()?;
    let (old, _) = open(&mut server, &mut peer, 17, 64)?;
    let pending = request(&mut server, &mut peer, old)?;
    let mut empty = FromIter(core::iter::empty::<Command<Vec<u8>>>());
    let deadline = server.step(Time(1), &mut empty).ok_or(Error::State)?;
    server.step(deadline, &mut empty);
    let (bytes, payload) = peer.receive(&mut server)?;
    assert!(matches!(
        read::<channel::Message>(payload.of(&bytes).ok_or(Error::Limit)?)?,
        channel::Message::Close(_)
    ));
    assert!(matches!(event(&mut server)?, Event::Closed { channel } if channel == old));
    let (fresh, more) = open(&mut server, &mut peer, 17, 64)?;
    assert!(fresh > old && more > 0);
    command(
        &mut server,
        Command::RequestResult {
            pending,
            accepted: true,
        },
    )?;
    command(&mut server, data_command(old, b"stale")?)?;
    command(&mut server, Command::Close { channel: old })?;
    assert!(Source::<u8>::next(&mut server).is_none());
    assert!(server.channel(old).is_none() && server.channel(fresh).is_some());
    assert!(matches!(server.state(), State::Connection));
    Ok(())
}

#[test]
fn a_full_decision_table_closes_only_the_requesting_channel() -> Result<(), Error> {
    let (mut server, mut peer) = connected()?;
    let (held, _) = open(&mut server, &mut peer, 1, 64)?;
    let (other, _) = open(&mut server, &mut peer, 2, 64)?;
    let first = request(&mut server, &mut peer, held)?;
    let second = request(&mut server, &mut peer, held)?;
    peer.send::<channel::Message, _, 2>(
        &mut server,
        &channel::Message::ChannelRequest(channel::ChannelRequest {
            recipient: other,
            request: channel::Request {
                head: channel::RequestHead {
                    want_reply: wire::Boolean { value: 1 },
                },
                request: channel::SessionRequest::Shell([]),
            },
        }),
        &[],
    )?;
    let (bytes, payload) = peer.receive(&mut server)?;
    assert!(matches!(
        read::<channel::Message>(payload.of(&bytes).ok_or(Error::Limit)?)?,
        channel::Message::Close(_)
    ));
    assert!(matches!(event(&mut server)?, Event::Closed { channel } if channel == other));
    assert!(server.channel(held).is_some());
    for pending in [first, second] {
        command(
            &mut server,
            Command::RequestResult {
                pending,
                accepted: false,
            },
        )?;
        peer.receive(&mut server)?;
    }
    assert!(matches!(server.state(), State::Connection));
    Ok(())
}

#[test]
fn stalled_writes_and_unread_data_do_not_block_other_channels_or_commands() -> Result<(), Error> {
    let (mut server, mut peer) = connected()?;
    let (stalled, _) = open(&mut server, &mut peer, 1, 0)?;
    let (live, credit) = open(&mut server, &mut peer, 2, 64)?;
    let input = b"channel bytes";
    for id in [stalled, live] {
        peer.send::<channel::Message, _, 2>(
            &mut server,
            &channel::Message::Data(channel::Data {
                recipient: id,
                data: Span {
                    start: 0,
                    end: input.len(),
                },
            }),
            input,
        )?;
    }
    assert!(Source::<Result<Event, Error>>::next(&mut server).is_none());
    assert!(credit >= input.len());
    let commands = [
        Command::Read {
            channel: live,
            more: input.len(),
        },
        data_command(stalled, b"over credit")?,
        data_command(live, input)?,
        Command::Eof { channel: live },
    ];
    let mut commands = FromIter(commands.into_iter());
    server.step(Time(0), &mut commands);
    assert!(commands.0.next().is_none());
    let mut delivered = 0usize;
    let mut closed = false;
    for _ in 0..4 {
        match Source::<Result<Event, Error>>::next(&mut server) {
            Some(Ok(Event::Data { channel, data, .. })) => {
                assert!(channel == live && data.len() <= input.len());
                assert!(server.bytes(data)? == input);
                delivered = delivered.checked_add(data.len()).ok_or(Error::Limit)?;
            }
            Some(Ok(Event::Closed { channel })) => {
                assert!(channel == stalled);
                closed = true;
            }
            None => break,
            _ => return Err(Error::State),
        }
    }
    assert!(delivered == input.len());
    for _ in 0..4 {
        peer.receive(&mut server)?;
    }
    if !closed {
        assert!(matches!(event(&mut server)?, Event::Closed { channel } if channel == stalled));
    }
    assert!(matches!(server.state(), State::Connection));
    Ok(())
}

#[test]
fn read_credit_preserves_extended_kinds_and_partial_consumption() -> Result<(), Error> {
    let (mut server, mut peer) = connected()?;
    let (id, _) = open(&mut server, &mut peer, 1, 64)?;
    let input = b"ordinary";
    let extra = b"extended";
    peer.send::<channel::Message, _, 2>(
        &mut server,
        &channel::Message::Data(channel::Data {
            recipient: id,
            data: Span {
                start: 0,
                end: input.len(),
            },
        }),
        input,
    )?;
    peer.send::<channel::Message, _, 2>(
        &mut server,
        &channel::Message::ExtendedData(channel::ExtendedData {
            recipient: id,
            kind: u32::MAX,
            data: Span {
                start: 0,
                end: extra.len(),
            },
        }),
        extra,
    )?;
    assert!(Source::<Result<Event, Error>>::next(&mut server).is_none());
    command(
        &mut server,
        Command::Read {
            channel: id,
            more: 1,
        },
    )?;
    let Event::Data { data, extended, .. } = event(&mut server)? else {
        return Err(Error::State);
    };
    assert!(extended.is_none() && data.len() <= 1 && input.starts_with(server.bytes(data)?));
    let mut ordinary = data.len();
    assert!(Source::<Result<Event, Error>>::next(&mut server).is_none());
    command(
        &mut server,
        Command::Read {
            channel: id,
            more: usize::MAX,
        },
    )?;
    command(
        &mut server,
        Command::Read {
            channel: id,
            more: usize::MAX,
        },
    )?;
    let Event::Data { data, extended, .. } = event(&mut server)? else {
        return Err(Error::State);
    };
    assert!(extended.is_none() && input.ends_with(server.bytes(data)?));
    ordinary = ordinary.checked_add(data.len()).ok_or(Error::Limit)?;
    let Event::Data { data, extended, .. } = event(&mut server)? else {
        return Err(Error::State);
    };
    assert!(extended == Some(u32::MAX) && server.bytes(data)? == extra);
    assert!(ordinary == input.len());
    let (bytes, payload) = peer.receive(&mut server)?;
    let channel::Message::WindowAdjust(adjust) =
        read::<channel::Message>(payload.of(&bytes).ok_or(Error::Limit)?)?
    else {
        return Err(Error::State);
    };
    assert!(
        usize::try_from(adjust.bytes).map_err(|_| Error::Limit)?
            == input.len().checked_add(extra.len()).ok_or(Error::Limit)?
    );
    Ok(())
}

#[test]
fn exhausted_channel_names_fail_without_wrapping() -> Result<(), Error> {
    let (mut server, mut peer) = connected()?;
    server.next_channel = u64::from(u32::MAX);
    let (last, _) = open(&mut server, &mut peer, 1, 64)?;
    assert!(u64::from(last) < server.next_channel);
    peer.send::<channel::Message, _, 2>(
        &mut server,
        &channel::Message::ChannelOpen(channel::ChannelOpen {
            head: channel::OpenHead {
                sender: 2,
                window: 64,
                max_packet: 512,
            },
            request: channel::OpenKind::Session([]),
        }),
        &[],
    )?;
    let (bytes, payload) = peer.receive(&mut server)?;
    assert!(matches!(
        read::<channel::Message>(payload.of(&bytes).ok_or(Error::Limit)?)?,
        channel::Message::ChannelOpenFailure(_)
    ));
    assert!(server.channel(last).is_some());
    assert!(matches!(server.state(), State::Connection));
    Ok(())
}

fn message<R: Random>(
    server: &mut TestServer<R, 2>,
    peer: &mut Peer,
) -> Result<([u8; WIRE], Span, channel::Message), Error> {
    let (bytes, payload) = peer.receive(server)?;
    let message = read::<channel::Message>(payload.of(&bytes).ok_or(Error::Limit)?)?;
    Ok((bytes, payload, message))
}

fn field(bytes: &[u8; WIRE], payload: Span, span: Span) -> Result<&[u8], Error> {
    span.of(payload.of(bytes).ok_or(Error::Limit)?)
        .ok_or(Error::Limit)
}

fn piece(bytes: &[u8]) -> Result<Piece<Vec<u8>>, Error> {
    Ok(Piece::new(bytes.to_vec()))
}

fn global<R: Random>(
    server: &mut TestServer<R, 2>,
    peer: &mut Peer,
    cancel: bool,
    address: &[u8],
    port: u32,
) -> Result<(), Error> {
    global_reply(server, peer, cancel, address, port, true)
}

fn global_reply<R: Random>(
    server: &mut TestServer<R, 2>,
    peer: &mut Peer,
    cancel: bool,
    address: &[u8],
    port: u32,
    reply: bool,
) -> Result<(), Error> {
    let forward = channel::Forward {
        address: Span {
            start: 0,
            end: address.len(),
        },
        port,
    };
    let request = if cancel {
        channel::GlobalRequest::CancelTcpIpForward(forward)
    } else {
        channel::GlobalRequest::TcpIpForward(forward)
    };
    peer.send::<channel::Message, _, 2>(
        server,
        &channel::Message::GlobalRequest(channel::Global {
            head: channel::GlobalHead {
                want_reply: wire::Boolean {
                    value: u8::from(reply),
                },
            },
            request,
        }),
        address,
    )
}

/// A global request the engine does not know, such as a client keepalive.
fn unknown_global<R: Random>(server: &mut TestServer<R, 2>, peer: &mut Peer) -> Result<(), Error> {
    peer.send::<channel::Message, _, 2>(
        server,
        &channel::Message::GlobalRequest(channel::Global {
            head: channel::GlobalHead {
                want_reply: wire::Boolean { value: 1 },
            },
            request: channel::GlobalRequest::Other {
                name: Span { start: 0, end: 21 },
                data: Span { start: 21, end: 21 },
            },
        }),
        b"keepalive@openssh.com",
    )
}

fn forward(token: u64, port: u16) -> Result<Command<Vec<u8>>, Error> {
    Ok(Command::Forward {
        token,
        address: piece(b"localhost")?,
        port,
        originator: piece(b"192.0.2.7")?,
        originator_port: 5555,
    })
}

fn bind<R: Random>(
    server: &mut TestServer<R, 2>,
    peer: &mut Peer,
    cancel: bool,
    port: u32,
    bound: u16,
) -> Result<channel::Message, Error> {
    global(server, peer, cancel, b"localhost", port)?;
    let Event::Global { pending, request } = event(server)? else {
        return Err(Error::State);
    };
    let (channel::GlobalRequest::TcpIpForward(asked)
    | channel::GlobalRequest::CancelTcpIpForward(asked)) = request
    else {
        return Err(Error::State);
    };
    assert!(server.bytes(asked.address)? == b"localhost" && asked.port == port);
    command(
        server,
        Command::GlobalResult {
            pending,
            accepted: true,
            port: bound,
        },
    )?;
    Ok(message(server, peer)?.2)
}

#[test]
fn a_listener_bound_on_port_zero_replies_with_its_port_and_forwards_to_the_peer()
-> Result<(), Error> {
    let (mut server, mut peer) = connected()?;
    let channel::Message::RequestSuccess(success) = bind(&mut server, &mut peer, false, 0, 40000)?
    else {
        return Err(Error::State);
    };
    assert!(success.data.len() == 4);
    command(&mut server, forward(9, 40000)?)?;
    let (bytes, payload, opened) = message(&mut server, &mut peer)?;
    let channel::Message::ChannelOpen(open) = opened else {
        return Err(Error::State);
    };
    let channel::OpenKind::ForwardedTcpIp(tcp) = open.request else {
        return Err(Error::State);
    };
    assert!(field(&bytes, payload, tcp.host)? == b"localhost" && tcp.port == 40000);
    assert!(field(&bytes, payload, tcp.originator)? == b"192.0.2.7" && tcp.originator_port == 5555);
    // Nothing is usable before the peer confirms.
    command(&mut server, data_command(open.head.sender, b"early")?)?;
    assert!(Source::<u8>::next(&mut server).is_none());
    peer.send::<channel::Message, _, 2>(
        &mut server,
        &channel::Message::ChannelOpenConfirmation(channel::ChannelOpenConfirmation {
            recipient: open.head.sender,
            sender: 33,
            window: 64,
            max_packet: 512,
            data: Span::EMPTY,
        }),
        &[],
    )?;
    let Event::Confirmed { token, channel } = event(&mut server)? else {
        return Err(Error::State);
    };
    assert!(token == 9 && channel == open.head.sender);
    assert!(matches!(event(&mut server)?, Event::Writable { channel: id, .. } if id == channel));
    command(&mut server, data_command(channel, b"hi")?)?;
    let (bytes, payload, sent) = message(&mut server, &mut peer)?;
    let channel::Message::Data(data) = sent else {
        return Err(Error::State);
    };
    assert!(data.recipient == 33 && field(&bytes, payload, data.data)? == b"hi");
    Ok(())
}

#[test]
fn forwarding_needs_a_bound_listener_and_cancel_unbinds_it() -> Result<(), Error> {
    let (mut server, mut peer) = connected()?;
    command(&mut server, forward(1, 2222)?)?;
    assert!(matches!(
        event(&mut server)?,
        Event::Refused {
            token: 1,
            reason: PROHIBITED
        }
    ));
    assert!(Source::<u8>::next(&mut server).is_none());
    let channel::Message::RequestSuccess(success) = bind(&mut server, &mut peer, false, 2222, 0)?
    else {
        return Err(Error::State);
    };
    assert!(success.data.is_empty());
    overruled(&mut server, &mut peer, false, 2222, 0)?;
    assert!(matches!(
        bind(&mut server, &mut peer, true, 2222, 0)?,
        channel::Message::RequestSuccess(_)
    ));
    overruled(&mut server, &mut peer, true, 2222, 0)?;
    command(&mut server, forward(2, 2222)?)?;
    assert!(matches!(
        event(&mut server)?,
        Event::Refused { token: 2, .. }
    ));
    assert!(Source::<u8>::next(&mut server).is_none());
    Ok(())
}

#[test]
fn global_replies_keep_request_order_and_unanswered_requests_fail() -> Result<(), Error> {
    let (mut server, mut peer) = connected()?;
    global(&mut server, &mut peer, false, b"localhost", 2222)?;
    peer.send::<channel::Message, _, 2>(
        &mut server,
        &channel::Message::GlobalRequest(channel::Global {
            head: channel::GlobalHead {
                want_reply: wire::Boolean { value: 1 },
            },
            request: channel::GlobalRequest::Other {
                name: Span { start: 0, end: 7 },
                data: Span { start: 7, end: 7 },
            },
        }),
        b"unknown",
    )?;
    let Event::Global { pending, .. } = event(&mut server)? else {
        return Err(Error::State);
    };
    assert!(Source::<Result<Event, Error>>::next(&mut server).is_none());
    // The unknown request's failure waits for the older forward's answer.
    assert!(Source::<u8>::next(&mut server).is_none());
    command(
        &mut server,
        Command::GlobalResult {
            pending,
            accepted: true,
            port: 0,
        },
    )?;
    assert!(matches!(
        message(&mut server, &mut peer)?.2,
        channel::Message::RequestSuccess(_)
    ));
    assert!(matches!(
        message(&mut server, &mut peer)?.2,
        channel::Message::RequestFailure(_)
    ));
    global(&mut server, &mut peer, false, b"localhost", 3333)?;
    assert!(matches!(event(&mut server)?, Event::Global { .. }));
    let mut empty = FromIter(core::iter::empty::<Command<Vec<u8>>>());
    let deadline = server.step(Time(1), &mut empty).ok_or(Error::State)?;
    server.step(deadline, &mut empty);
    assert!(matches!(
        message(&mut server, &mut peer)?.2,
        channel::Message::RequestFailure(_)
    ));
    assert!(matches!(server.state(), State::Connection));
    Ok(())
}

/// A bind or cancel the application accepts but the engine cannot apply:
/// the peer is refused and the application is told which decision failed.
fn overruled<R: Random>(
    server: &mut TestServer<R, 2>,
    peer: &mut Peer,
    cancel: bool,
    port: u32,
    bound: u16,
) -> Result<(), Error> {
    global(server, peer, cancel, b"localhost", port)?;
    let Event::Global { pending, .. } = event(server)? else {
        return Err(Error::State);
    };
    answer_global(server, pending, bound)?;
    assert!(matches!(
        message(server, peer)?.2,
        channel::Message::RequestFailure(_)
    ));
    assert!(matches!(event(server)?, Event::GlobalRefused { pending: told } if told == pending));
    Ok(())
}

fn answer_global<R: Random>(
    server: &mut TestServer<R, 2>,
    pending: u64,
    port: u16,
) -> Result<(), Error> {
    command(
        server,
        Command::GlobalResult {
            pending,
            accepted: true,
            port,
        },
    )
}

#[test]
fn a_full_decision_table_refuses_global_requests_in_their_turn() -> Result<(), Error> {
    let (mut server, mut peer) = connected()?;
    global(&mut server, &mut peer, false, b"localhost", 2222)?;
    global(&mut server, &mut peer, false, b"localhost", 3333)?;
    let Event::Global { pending: first, .. } = event(&mut server)? else {
        return Err(Error::State);
    };
    let Event::Global {
        pending: second, ..
    } = event(&mut server)?
    else {
        return Err(Error::State);
    };
    // Both slots are taken: a keepalive and a third bind find no room.
    unknown_global(&mut server, &mut peer)?;
    global(&mut server, &mut peer, false, b"localhost", 4444)?;
    assert!(matches!(server.state(), State::Connection));
    assert!(Source::<Result<Event, Error>>::next(&mut server).is_none());
    assert!(Source::<u8>::next(&mut server).is_none());
    answer_global(&mut server, second, 0)?;
    assert!(Source::<u8>::next(&mut server).is_none());
    answer_global(&mut server, first, 0)?;
    for expected in [true, true, false, false] {
        let reply = message(&mut server, &mut peer)?.2;
        assert!(
            matches!(reply, channel::Message::RequestSuccess(_)) == expected
                && matches!(
                    reply,
                    channel::Message::RequestSuccess(_) | channel::Message::RequestFailure(_)
                )
        );
    }
    assert!(Source::<u8>::next(&mut server).is_none());
    assert!(matches!(server.state(), State::Connection));
    Ok(())
}

#[test]
fn a_global_request_without_a_reply_holds_back_no_refusal() -> Result<(), Error> {
    let (mut server, mut peer) = connected()?;
    global_reply(&mut server, &mut peer, false, b"localhost", 2222, false)?;
    assert!(matches!(event(&mut server)?, Event::Global { .. }));
    unknown_global(&mut server, &mut peer)?;
    assert!(matches!(
        message(&mut server, &mut peer)?.2,
        channel::Message::RequestFailure(_)
    ));
    Ok(())
}

#[test]
fn binds_use_16_bit_ports_and_port_zero_binds_an_unprivileged_one() -> Result<(), Error> {
    let (mut server, mut peer) = connected()?;
    // A port beyond 16 bits is refused without a decision.
    global(&mut server, &mut peer, false, b"localhost", 70000)?;
    assert!(matches!(
        message(&mut server, &mut peer)?.2,
        channel::Message::RequestFailure(_)
    ));
    assert!(Source::<Result<Event, Error>>::next(&mut server).is_none());
    // A port-0 bind reported on a privileged port binds nothing.
    overruled(&mut server, &mut peer, false, 0, 80)?;
    command(&mut server, forward(1, 80)?)?;
    assert!(matches!(
        event(&mut server)?,
        Event::Refused {
            token: 1,
            reason: PROHIBITED
        }
    ));
    let channel::Message::RequestSuccess(success) = bind(&mut server, &mut peer, false, 0, 1024)?
    else {
        return Err(Error::State);
    };
    assert!(success.data.len() == 4);
    Ok(())
}

fn direct<R: Random>(
    server: &mut TestServer<R, 2>,
    peer: &mut Peer,
    sender: u32,
) -> Result<(u64, u32), Error> {
    let mut source = [0; 32];
    let at = string(&mut source, 0, b"example.org")?;
    let originator = string(&mut source, at.saturating_add(4), b"192.0.2.1")?;
    peer.send::<channel::Message, _, 2>(
        server,
        &channel::Message::ChannelOpen(channel::ChannelOpen {
            head: channel::OpenHead {
                sender,
                window: 64,
                max_packet: 512,
            },
            request: channel::OpenKind::DirectTcpIp(channel::TcpIp {
                host: Span { start: 4, end: at },
                port: 80,
                originator: Span {
                    start: at.saturating_add(8),
                    end: originator,
                },
                originator_port: 4000,
            }),
        }),
        &source,
    )?;
    let Event::Open {
        pending,
        channel,
        request: channel::OpenKind::DirectTcpIp(tcp),
    } = event(server)?
    else {
        return Err(Error::State);
    };
    assert!(server.bytes(tcp.host)? == b"example.org" && tcp.port == 80);
    assert!(server.bytes(tcp.originator)? == b"192.0.2.1" && tcp.originator_port == 4000);
    // The peer learns nothing until the application decides.
    assert!(Source::<u8>::next(server).is_none());
    Ok((pending, channel))
}

#[test]
fn direct_tcpip_opens_wait_for_the_application_and_expire_as_refusals() -> Result<(), Error> {
    let (mut server, mut peer) = connected()?;
    let (pending, id) = direct(&mut server, &mut peer, 5)?;
    command(
        &mut server,
        Command::RequestResult {
            pending,
            accepted: true,
        },
    )?;
    let channel::Message::ChannelOpenConfirmation(confirmed) = message(&mut server, &mut peer)?.2
    else {
        return Err(Error::State);
    };
    assert!(confirmed.recipient == 5 && confirmed.sender == id);
    assert!(matches!(event(&mut server)?, Event::Opened { channel } if channel == id));
    let (pending, _) = direct(&mut server, &mut peer, 6)?;
    command(
        &mut server,
        Command::RequestResult {
            pending,
            accepted: false,
        },
    )?;
    let channel::Message::ChannelOpenFailure(refused) = message(&mut server, &mut peer)?.2 else {
        return Err(Error::State);
    };
    assert!(refused.recipient == 6 && refused.reason == PROHIBITED);
    direct(&mut server, &mut peer, 7)?;
    let mut empty = FromIter(core::iter::empty::<Command<Vec<u8>>>());
    let deadline = server.step(Time(1), &mut empty).ok_or(Error::State)?;
    server.step(deadline, &mut empty);
    let channel::Message::ChannelOpenFailure(expired) = message(&mut server, &mut peer)?.2 else {
        return Err(Error::State);
    };
    assert!(expired.recipient == 7);
    assert!(matches!(server.state(), State::Connection));
    Ok(())
}

#[test]
fn a_peer_refusal_names_the_token_and_frees_the_channel() -> Result<(), Error> {
    let (mut server, mut peer) = connected()?;
    bind(&mut server, &mut peer, false, 2222, 0)?;
    for token in 0..3u64 {
        command(&mut server, forward(token, 2222)?)?;
        let channel::Message::ChannelOpen(open) = message(&mut server, &mut peer)?.2 else {
            return Err(Error::State);
        };
        peer.send::<channel::Message, _, 2>(
            &mut server,
            &channel::Message::ChannelOpenFailure(channel::ChannelOpenFailure {
                recipient: open.head.sender,
                reason: 2,
                description: Span::EMPTY,
                language: Span::EMPTY,
            }),
            &[],
        )?;
        assert!(matches!(
            event(&mut server)?,
            Event::Refused { token: refused, reason: 2 } if refused == token
        ));
    }
    Ok(())
}

fn x11_request<R: Random>(
    server: &mut TestServer<R, 2>,
    peer: &mut Peer,
    id: u32,
    single: bool,
    accepted: bool,
) -> Result<channel::Message, Error> {
    send_x11_request(server, peer, id, single)?;
    let Event::Request {
        pending,
        channel,
        request: channel::SessionRequest::X11(x11),
    } = event(server)?
    else {
        return Err(Error::State);
    };
    assert!(channel == id && (x11.single.value != 0) == single && x11.screen == 3);
    assert!(server.bytes(x11.protocol)? == b"MIT-MAGIC-COOKIE-1");
    assert!(server.bytes(x11.cookie)? == b"0123456789abcdef");
    command(server, Command::RequestResult { pending, accepted })?;
    Ok(message(server, peer)?.2)
}

fn send_x11_request<R: Random>(
    server: &mut TestServer<R, 2>,
    peer: &mut Peer,
    id: u32,
    single: bool,
) -> Result<(), Error> {
    let mut source = [0; 64];
    let protocol = string(&mut source, 0, b"MIT-MAGIC-COOKIE-1")?;
    let cookie = string(&mut source, protocol, b"0123456789abcdef")?;
    peer.send::<channel::Message, _, 2>(
        server,
        &channel::Message::ChannelRequest(channel::ChannelRequest {
            recipient: id,
            request: channel::Request {
                head: channel::RequestHead {
                    want_reply: wire::Boolean { value: 1 },
                },
                request: channel::SessionRequest::X11(channel::X11Request {
                    single: wire::Boolean {
                        value: u8::from(single),
                    },
                    protocol: Span {
                        start: 4,
                        end: protocol,
                    },
                    cookie: Span {
                        start: protocol.saturating_add(4),
                        end: cookie,
                    },
                    screen: 3,
                }),
            },
        }),
        &source,
    )
}

#[test]
fn only_session_channels_take_requests_x11_grants_and_exits() -> Result<(), Error> {
    let (mut server, mut peer) = connected()?;
    let (pending, id) = direct(&mut server, &mut peer, 5)?;
    command(
        &mut server,
        Command::RequestResult {
            pending,
            accepted: true,
        },
    )?;
    assert!(matches!(
        message(&mut server, &mut peer)?.2,
        channel::Message::ChannelOpenConfirmation(_)
    ));
    assert!(matches!(event(&mut server)?, Event::Opened { channel } if channel == id));
    // An x11-req on a direct-tcpip channel is refused without a decision.
    send_x11_request(&mut server, &mut peer, id, false)?;
    let channel::Message::ChannelFailure(failure) = message(&mut server, &mut peer)?.2 else {
        return Err(Error::State);
    };
    assert!(failure.recipient == 5);
    assert!(!matches!(event(&mut server)?, Event::Request { .. }));
    command(&mut server, x11(4)?)?;
    assert!(matches!(
        event(&mut server)?,
        Event::Refused {
            token: 4,
            reason: PROHIBITED
        }
    ));
    // Exit notices belong to sessions; the channel stays open for data.
    command(
        &mut server,
        Command::ExitStatus {
            channel: id,
            status: 0,
        },
    )?;
    assert!(Source::<u8>::next(&mut server).is_none());
    command(&mut server, data_command(id, b"hi")?)?;
    assert!(matches!(
        message(&mut server, &mut peer)?.2,
        channel::Message::Data(_)
    ));
    Ok(())
}

fn x11(token: u64) -> Result<Command<Vec<u8>>, Error> {
    Ok(Command::X11 {
        token,
        originator: piece(b"192.0.2.9")?,
        originator_port: 6010,
    })
}

#[test]
fn x11_channels_need_an_accepted_request_and_a_single_grant_allows_one() -> Result<(), Error> {
    let (mut server, mut peer) = connected()?;
    let (id, _) = open(&mut server, &mut peer, 1, 64)?;
    command(&mut server, x11(1)?)?;
    assert!(matches!(
        event(&mut server)?,
        Event::Refused {
            token: 1,
            reason: PROHIBITED
        }
    ));
    assert!(Source::<u8>::next(&mut server).is_none());
    assert!(matches!(
        x11_request(&mut server, &mut peer, id, true, true)?,
        channel::Message::ChannelSuccess(_)
    ));
    command(&mut server, x11(2)?)?;
    let (bytes, payload, opened) = message(&mut server, &mut peer)?;
    let channel::Message::ChannelOpen(channel::ChannelOpen {
        request: channel::OpenKind::X11(open),
        ..
    }) = opened
    else {
        return Err(Error::State);
    };
    assert!(field(&bytes, payload, open.originator)? == b"192.0.2.9");
    assert!(open.originator_port == 6010);
    command(&mut server, x11(3)?)?;
    assert!(matches!(
        event(&mut server)?,
        Event::Refused {
            token: 3,
            reason: PROHIBITED
        }
    ));
    Ok(())
}

#[test]
fn a_many_connection_grant_stays_and_a_refused_request_grants_nothing() -> Result<(), Error> {
    let (mut server, mut peer) = connected()?;
    let (id, _) = open(&mut server, &mut peer, 1, 64)?;
    assert!(matches!(
        x11_request(&mut server, &mut peer, id, false, false)?,
        channel::Message::ChannelFailure(_)
    ));
    command(&mut server, x11(1)?)?;
    assert!(matches!(
        event(&mut server)?,
        Event::Refused { token: 1, .. }
    ));
    assert!(matches!(
        x11_request(&mut server, &mut peer, id, false, true)?,
        channel::Message::ChannelSuccess(_)
    ));
    for token in 2..4u64 {
        command(&mut server, x11(token)?)?;
        let channel::Message::ChannelOpen(open) = message(&mut server, &mut peer)?.2 else {
            return Err(Error::State);
        };
        peer.send::<channel::Message, _, 2>(
            &mut server,
            &channel::Message::ChannelOpenFailure(channel::ChannelOpenFailure {
                recipient: open.head.sender,
                reason: 2,
                description: Span::EMPTY,
                language: Span::EMPTY,
            }),
            &[],
        )?;
        assert!(matches!(event(&mut server)?, Event::Refused { token: t, .. } if t == token));
    }
    // X11 channels are opened by the side that asked for forwarding.
    let mut source = [0; 16];
    let end = string(&mut source, 0, b"192.0.2.9")?;
    peer.send::<channel::Message, _, 2>(
        &mut server,
        &channel::Message::ChannelOpen(channel::ChannelOpen {
            head: channel::OpenHead {
                sender: 9,
                window: 64,
                max_packet: 512,
            },
            request: channel::OpenKind::X11(channel::X11 {
                originator: Span { start: 4, end },
                originator_port: 6000,
            }),
        }),
        &source,
    )?;
    let channel::Message::ChannelOpenFailure(refused) = message(&mut server, &mut peer)?.2 else {
        return Err(Error::State);
    };
    assert!(refused.recipient == 9 && refused.reason == PROHIBITED);
    Ok(())
}

#[test]
fn an_exit_status_follows_queued_data_and_precedes_eof_and_close() -> Result<(), Error> {
    let (mut server, mut peer) = connected()?;
    let (id, _) = open(&mut server, &mut peer, 4, 64)?;
    command(&mut server, data_command(id, b"out")?)?;
    command(
        &mut server,
        Command::ExitStatus {
            channel: id,
            status: 3,
        },
    )?;
    command(&mut server, Command::Eof { channel: id })?;
    command(&mut server, Command::Close { channel: id })?;
    assert!(matches!(
        message(&mut server, &mut peer)?.2,
        channel::Message::Data(_)
    ));
    let channel::Message::ChannelRequest(exit) = message(&mut server, &mut peer)?.2 else {
        return Err(Error::State);
    };
    assert!(exit.recipient == 4 && exit.request.head.want_reply.value == 0);
    assert!(matches!(
        exit.request.request,
        channel::SessionRequest::ExitStatus(channel::ExitStatus { status: 3 })
    ));
    assert!(matches!(
        message(&mut server, &mut peer)?.2,
        channel::Message::Eof(_)
    ));
    assert!(matches!(
        message(&mut server, &mut peer)?.2,
        channel::Message::Close(_)
    ));
    Ok(())
}

fn exit_signal_command(id: u32, signal: &[u8]) -> Result<Command<Vec<u8>>, Error> {
    Ok(Command::ExitSignal {
        channel: id,
        signal: piece(signal)?,
        core_dumped: true,
        message: piece("terminated π".as_bytes())?,
        language: piece(b"en")?,
    })
}

#[test]
fn an_exit_signal_carries_its_fields_and_ends_the_channel_output() -> Result<(), Error> {
    let (mut server, mut peer) = connected()?;
    let (id, _) = open(&mut server, &mut peer, 4, 64)?;
    command(&mut server, exit_signal_command(id, b"TERM")?)?;
    let (bytes, payload, sent) = message(&mut server, &mut peer)?;
    let channel::Message::ChannelRequest(channel::ChannelRequest {
        request:
            channel::Request {
                request: channel::SessionRequest::ExitSignal(exit),
                ..
            },
        ..
    }) = sent
    else {
        return Err(Error::State);
    };
    assert!(field(&bytes, payload, exit.signal)? == b"TERM" && exit.core_dumped.value != 0);
    assert!(field(&bytes, payload, exit.message)? == "terminated π".as_bytes());
    assert!(field(&bytes, payload, exit.language)? == b"en");
    // One exit per channel.
    command(
        &mut server,
        Command::ExitStatus {
            channel: id,
            status: 0,
        },
    )?;
    assert!(Source::<u8>::next(&mut server).is_none());
    // The program has ended: a later write closes the channel.
    command(&mut server, data_command(id, b"late")?)?;
    assert!(matches!(
        message(&mut server, &mut peer)?.2,
        channel::Message::Close(_)
    ));
    assert!(matches!(server.state(), State::Connection));
    Ok(())
}

#[test]
fn an_exit_signal_name_outside_the_rfc_closes_only_its_channel() -> Result<(), Error> {
    let (mut server, mut peer) = connected()?;
    let (id, _) = open(&mut server, &mut peer, 4, 64)?;
    let (other, _) = open(&mut server, &mut peer, 5, 64)?;
    command(&mut server, exit_signal_command(id, b"SIGTERM")?)?;
    let channel::Message::Close(closed) = message(&mut server, &mut peer)?.2 else {
        return Err(Error::State);
    };
    assert!(closed.recipient == 4);
    assert!(server.channel(other).is_some());
    assert!(matches!(server.state(), State::Connection));
    // The message must be UTF-8.
    command(
        &mut server,
        Command::ExitSignal {
            channel: other,
            signal: piece(b"KILL")?,
            core_dumped: false,
            message: piece(&[0xff])?,
            language: piece(b"en")?,
        },
    )?;
    let channel::Message::Close(closed) = message(&mut server, &mut peer)?.2 else {
        return Err(Error::State);
    };
    assert!(closed.recipient == 5);
    assert!(matches!(server.state(), State::Connection));
    Ok(())
}

#[test]
fn exit_notices_from_the_peer_are_reported_without_a_decision() -> Result<(), Error> {
    let (mut server, mut peer) = connected()?;
    let (id, _) = open(&mut server, &mut peer, 4, 64)?;
    peer.send::<channel::Message, _, 2>(
        &mut server,
        &channel::Message::ChannelRequest(channel::ChannelRequest {
            recipient: id,
            request: channel::Request {
                head: channel::RequestHead {
                    want_reply: wire::Boolean { value: 0 },
                },
                request: channel::SessionRequest::ExitStatus(channel::ExitStatus { status: 7 }),
            },
        }),
        &[],
    )?;
    assert!(matches!(
        event(&mut server)?,
        Event::Notice {
            channel,
            request: channel::SessionRequest::ExitStatus(channel::ExitStatus { status: 7 })
        } if channel == id
    ));
    // No answer is owed: the deadline passes without closing the channel,
    // and nothing is sent.
    let mut empty = FromIter(core::iter::empty::<Command<Vec<u8>>>());
    server.step(Time(1_000), &mut empty);
    assert!(Source::<u8>::next(&mut server).is_none());
    assert!(server.channel(id).is_some());
    // The notice left the decision table.
    let first = request(&mut server, &mut peer, id)?;
    let second = request(&mut server, &mut peer, id)?;
    assert!(second > first);
    Ok(())
}

#[test]
fn xon_xoff_is_reported_to_the_application_as_a_notice() -> Result<(), Error> {
    let (mut server, mut peer) = connected()?;
    let (id, _) = open(&mut server, &mut peer, 4, 64)?;
    for client in [1u8, 0] {
        peer.send::<channel::Message, _, 2>(
            &mut server,
            &channel::Message::ChannelRequest(channel::ChannelRequest {
                recipient: id,
                request: channel::Request {
                    head: channel::RequestHead {
                        want_reply: wire::Boolean { value: 0 },
                    },
                    request: channel::SessionRequest::XonXoff(channel::XonXoff {
                        client: wire::Boolean { value: client },
                    }),
                },
            }),
            &[],
        )?;
        let Event::Notice {
            channel,
            request: channel::SessionRequest::XonXoff(flow),
        } = event(&mut server)?
        else {
            return Err(Error::State);
        };
        assert!(channel == id && (flow.client.value != 0) == (client != 0));
        // Section 6.8 wants no reply.
        assert!(Source::<u8>::next(&mut server).is_none());
    }
    let mut empty = FromIter(core::iter::empty::<Command<Vec<u8>>>());
    server.step(Time(1_000), &mut empty);
    assert!(Source::<u8>::next(&mut server).is_none());
    assert!(server.channel(id).is_some());
    Ok(())
}

#[test]
fn window_changes_and_signals_are_notices_that_never_close_the_channel() -> Result<(), Error> {
    let (mut server, mut peer) = connected()?;
    let (id, _) = open(&mut server, &mut peer, 4, 64)?;
    let mut source = [0; 8];
    let end = string(&mut source, 0, b"INT")?;
    let requests = [
        channel::SessionRequest::WindowChange(channel::Dimensions {
            columns: 132,
            rows: 43,
            pixel_width: 0,
            pixel_height: 0,
        }),
        channel::SessionRequest::Signal(channel::Signal {
            name: Span { start: 4, end },
        }),
    ];
    for sent in requests {
        peer.send::<channel::Message, _, 2>(
            &mut server,
            &channel::Message::ChannelRequest(channel::ChannelRequest {
                recipient: id,
                request: channel::Request {
                    head: channel::RequestHead {
                        want_reply: wire::Boolean { value: 0 },
                    },
                    request: sent,
                },
            }),
            &source,
        )?;
        let Event::Notice { channel, request } = event(&mut server)? else {
            return Err(Error::State);
        };
        assert!(channel == id);
        match request {
            channel::SessionRequest::WindowChange(size) => {
                assert!(size.columns == 132 && size.rows == 43);
            }
            channel::SessionRequest::Signal(signal) => {
                assert!(server.bytes(signal.name)? == b"INT");
            }
            _ => return Err(Error::State),
        }
        // Sections 6.7 and 6.9 want no reply.
        assert!(Source::<u8>::next(&mut server).is_none());
    }
    let mut empty = FromIter(core::iter::empty::<Command<Vec<u8>>>());
    server.step(Time(1_000), &mut empty);
    assert!(Source::<u8>::next(&mut server).is_none());
    assert!(server.channel(id).is_some());
    Ok(())
}

#[test]
fn a_refusal_made_here_holds_further_commands_until_it_is_taken() -> Result<(), Error> {
    let (mut server, _) = connected()?;
    let mut source = FromIter([forward(1, 22)?, forward(2, 22)?].into_iter());
    server.step(Time(0), &mut source);
    assert!(matches!(
        event(&mut server)?,
        Event::Refused { token: 1, .. }
    ));
    assert!(Source::<Result<Event, Error>>::next(&mut server).is_none());
    server.step(Time(0), &mut source);
    assert!(matches!(
        event(&mut server)?,
        Event::Refused { token: 2, .. }
    ));
    assert!(source.0.next().is_none());
    Ok(())
}

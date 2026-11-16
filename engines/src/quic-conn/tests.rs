use super::*;
use fictionet_core::FromIter;
use fictionet_crypto::{Aes128Gcm, Sha256};

type Conn = Connection<Vec<u8>, Aes128Gcm, Sha256>;

fn connection(role: Role) -> Result<Conn, Error> {
    let (local_id, peer_id) = match role {
        Role::Client => ([1; 8], [2; 8]),
        Role::Server => ([2; 8], [1; 8]),
    };
    Conn::new(
        Settings {
            role,
            version: wire::VERSION_1,
            local_id: Id::new(&local_id).or(Err(Error::Encoding))?,
            peer_id: Id::new(&peer_id).or(Err(Error::Encoding))?,
            initial_id: Id::new(&[9; 8]).or(Err(Error::Encoding))?,
            original_id: Id::new(&[9; 8]).or(Err(Error::Encoding))?,
            retry_id: None,
            send_capacity: 8192,
            sent_capacity: 64,
            closing_period: 100,
        },
        [
            alloc::vec![0; 8192],
            alloc::vec![0; 8192],
            alloc::vec![0; 8192],
        ],
    )
}

fn input<T>(conn: &mut Conn, value: T)
where
    Conn: SM<T>,
{
    conn.step(Time(0), &mut FromIter(core::iter::once(value)));
}

fn packet(conn: &mut Conn) -> Option<Datagram<Vec<u8>>> {
    input(conn, Network::Buffer(alloc::vec![0; 1200]));
    Source::<Datagram<Vec<u8>>>::next(conn)
}

fn writable(conn: &mut Conn) -> usize {
    let mut credit: usize = 0;
    let mut running = true;
    while running {
        match Source::<HandshakeEvent<Vec<u8>>>::next(conn) {
            Some(HandshakeEvent::Writable { more, .. }) => credit = credit.saturating_add(more),
            _ => running = false,
        }
    }
    credit
}

fn recover(
    conn: &mut Conn,
    recovery: &mut recovery::Recovery<recovery::NewReno>,
) -> Result<(), Error> {
    let mut running = true;
    while running {
        match Source::<recovery::Input>::next(conn) {
            Some(input) => {
                let mut output = recovery.step(Time(0), input).or(Err(Error::Protocol))?;
                conn.recovery(output)?;
                while output.ready {
                    output = recovery
                        .step(Time(0), recovery::Input::Pull)
                        .or(Err(Error::Protocol))?;
                    conn.recovery(output)?;
                }
            }
            None => running = false,
        }
    }
    Ok(())
}

#[test]
fn real_recovery_acknowledgments_restore_credit_and_keep_packet_numbers_increasing()
-> Result<(), Error> {
    let mut client = connection(Role::Client)?;
    let mut server = connection(Role::Server)?;
    let mut recovery = recovery::Recovery::new(64, Role::Client, recovery::NewReno::new(1200));
    let credit = writable(&mut client);
    let original = alloc::vec![23; credit.min(2500)];
    input(
        &mut client,
        Handshake::Write {
            space: Space::Initial,
            length: original.clone().len(),
            bytes: original.clone(),
        },
    );
    let mut sent = 0usize;
    let mut last_number = None;
    while let Some(datagram) = packet(&mut client) {
        let number = client.space_ref(Space::Initial)?.next;
        if let Some(last) = last_number {
            assert!(number > last);
        }
        last_number = Some(number);
        recover(&mut client, &mut recovery)?;
        input(&mut server, Network::Datagram(Piece::new(datagram.bytes)));
        sent = sent.saturating_add(1);
    }
    assert!(sent > 1);
    let ack = packet(&mut server).ok_or(Error::Protocol)?;
    input(&mut client, Network::Datagram(Piece::new(ack.bytes)));
    recover(&mut client, &mut recovery)?;
    assert!(writable(&mut client) >= original.len());
    assert!(client.space_ref(Space::Initial)?.transmit.is_empty());
    Ok(())
}

#[test]
fn reuse_control_is_detected_on_actual_packet_protection() -> Result<(), Error> {
    let mut client = connection(Role::Client)?;
    let _ = writable(&mut client);
    input(
        &mut client,
        Handshake::Write {
            space: Space::Initial,
            length: alloc::vec![5; 2000].len(),
            bytes: alloc::vec![5; 2000],
        },
    );
    let first = packet(&mut client).ok_or(Error::Protocol)?;
    let reserved = client.sent.first().ok_or(Error::Protocol)?.number;
    client.space_mut(Space::Initial)?.next = reserved;
    let second = packet(&mut client).ok_or(Error::Protocol)?;
    let repeated = client.sent.last().ok_or(Error::Protocol)?.number;
    assert!(!(repeated > reserved));
    assert!(first.length == second.length);
    Ok(())
}

#[test]
fn protected_crypto_is_delivered_in_order_once_despite_loss_reordering_and_duplicates()
-> Result<(), Error> {
    let mut client = connection(Role::Client)?;
    let mut server = connection(Role::Server)?;
    let original: Vec<u8> = (0..3000).map(|n| (n % 251) as u8).collect();
    assert!(writable(&mut client) >= original.len());
    input(
        &mut client,
        Handshake::Write {
            space: Space::Initial,
            length: original.clone().len(),
            bytes: original.clone(),
        },
    );
    let mut packets = Vec::new();
    while let Some(packet) = packet(&mut client) {
        packets.push(packet.bytes);
    }
    assert!(packets.len() > 1);
    let lost = packets.remove(0);
    input(
        &mut server,
        Handshake::Read {
            space: Space::Initial,
            more: original.len(),
            boundary: true,
        },
    );
    input(&mut server, Handshake::Buffer(alloc::vec![0; 127]));
    while let Some(bytes) = packets.pop() {
        input(&mut server, Network::Datagram(Piece::new(bytes.clone())));
        input(&mut server, Network::Datagram(Piece::new(bytes)));
    }
    let mut before_gap = false;
    while let Some(event) = Source::<HandshakeEvent<Vec<u8>>>::next(&mut server) {
        if matches!(event, HandshakeEvent::Crypto { .. }) {
            before_gap = true;
        }
    }
    assert!(!before_gap);
    let lost_number = client.sent.first().ok_or(Error::Protocol)?.number;
    client.recovery(recovery::Output {
        gave: recovery::Gave::Lost {
            space: Space::Initial,
            number: lost_number,
        },
        ready: false,
        deadline: None,
        window: 12000,
        in_flight: 0,
        pace: None,
    })?;
    let retransmission = packet(&mut client).ok_or(Error::Protocol)?;
    assert!(client.sent.last().ok_or(Error::Protocol)?.number > lost_number);
    input(
        &mut server,
        Network::Datagram(Piece::new(retransmission.bytes)),
    );
    input(&mut server, Network::Datagram(Piece::new(lost)));
    let mut delivered = Vec::new();
    let mut running = true;
    while running {
        match Source::<HandshakeEvent<Vec<u8>>>::next(&mut server) {
            Some(HandshakeEvent::Crypto {
                space,
                offset,
                bytes,
                length,
                start: _,
                boundary: _,
            }) => {
                assert!(space == Space::Initial);
                assert!(usize::try_from(offset).ok() == Some(delivered.len()));
                delivered.extend_from_slice(bytes.get(..length).ok_or(Error::Capacity)?);
                input(&mut server, Handshake::Buffer(bytes));
            }
            Some(_) => {}
            None => running = false,
        }
    }
    assert!(delivered == original);
    assert!(state::receiving(server.state()));
    Ok(())
}

#[test]
fn packet_reservation_is_strictly_increasing_and_exhaustion_cannot_wrap() {
    for start in [
        0,
        1,
        u32::MAX as u64,
        wire::MAX_VARINT.saturating_sub(1),
        wire::MAX_VARINT,
        u64::MAX,
    ] {
        if let Some((first, next)) = state::reserve(start) {
            assert!(next > first);
            if let Some((second, after)) = state::reserve(next) {
                assert!(second > first && after > second);
            }
        } else {
            assert!(start > wire::MAX_VARINT);
        }
    }
    let reused = 17u64;
    let control = [reused, reused];
    assert!(!control.windows(2).all(|pair| pair.first() < pair.last()));
}

#[test]
fn conflicting_overlap_preserves_first_bytes_and_read_credit_bounds_delivery() -> Result<(), Error>
{
    let mut server = connection(Role::Server)?;
    let original = [11, 12, 13, 14, 15];
    server.receive_crypto(Space::Initial, 0, &original)?;
    server.receive_crypto(Space::Initial, 1, &[99, 98, 97])?;
    input(&mut server, Handshake::Buffer(alloc::vec![0; 100]));
    let _ = writable(&mut server);
    assert!(Source::<HandshakeEvent<Vec<u8>>>::next(&mut server).is_none());
    input(
        &mut server,
        Handshake::Read {
            space: Space::Initial,
            more: original.len().saturating_sub(1),
            boundary: true,
        },
    );
    let event = Source::<HandshakeEvent<Vec<u8>>>::next(&mut server).ok_or(Error::Protocol)?;
    if let HandshakeEvent::Crypto { bytes, length, .. } = event {
        assert!(length < original.len());
        assert!(bytes.get(..length) == original.get(..length));
        input(&mut server, Handshake::Buffer(bytes));
    } else {
        return Err(Error::Protocol);
    }
    assert!(Source::<HandshakeEvent<Vec<u8>>>::next(&mut server).is_none());
    Ok(())
}

#[test]
fn rejected_credit_and_out_of_range_crypto_close_without_unbounded_storage() -> Result<(), Error> {
    let mut client = connection(Role::Client)?;
    let capacity = client.settings.send_capacity;
    input(
        &mut client,
        Handshake::Write {
            space: Space::Initial,
            length: alloc::vec![1; capacity].len(),
            bytes: alloc::vec![1; capacity],
        },
    );
    assert!(!state::receiving(client.state()));
    assert!(client.space_ref(Space::Initial)?.transmit.is_empty());
    let mut server = connection(Role::Server)?;
    let capacity = server.space_ref(Space::Initial)?.receive.present.len();
    assert!(
        server
            .receive_crypto(Space::Initial, u64::MAX, &[1])
            .is_err()
    );
    assert!(server.space_ref(Space::Initial)?.receive.present.len() <= capacity);
    Ok(())
}

#[test]
fn peer_close_suppresses_all_packets_and_ends_after_the_existing_deadline() -> Result<(), Error> {
    let mut client = connection(Role::Client)?;
    input(
        &mut client,
        Command::Close {
            application: false,
            error: 0,
        },
    );
    let deadline = client.deadline.ok_or(Error::Protocol)?;
    client.advance(Signal::PeerClose);
    assert!(!state::sending(client.state()));
    assert!(packet(&mut client).is_none());
    assert!(client.deadline == Some(deadline));
    client.clock(deadline);
    assert!(client.state() == State::Closed);
    assert!(Source::<Event>::next(&mut client).is_some());
    assert!(Source::<Event>::next(&mut client).is_none());
    Ok(())
}

#[test]
fn close_can_be_transmitted_when_congestion_and_sent_storage_are_full() -> Result<(), Error> {
    let mut client = connection(Role::Client)?;
    client.in_flight = client.window;
    client.settings.sent_capacity = 0;
    input(
        &mut client,
        Command::Close {
            application: false,
            error: 0,
        },
    );
    assert!(packet(&mut client).is_some());
    assert!(client.sent.is_empty());
    Ok(())
}

#[test]
fn a_probe_retransmits_unacknowledged_crypto_with_a_fresh_number() -> Result<(), Error> {
    let mut client = connection(Role::Client)?;
    let _ = writable(&mut client);
    input(
        &mut client,
        Handshake::Write {
            space: Space::Initial,
            length: alloc::vec![31; 100].len(),
            bytes: alloc::vec![31; 100],
        },
    );
    let _ = packet(&mut client).ok_or(Error::Protocol)?;
    let previous = client.sent.last().ok_or(Error::Protocol)?;
    let (number, offset, length) = (previous.number, previous.offset, previous.length);
    assert!(packet(&mut client).is_none());
    client.recovery(recovery::Output {
        gave: recovery::Gave::Probe(Space::Initial),
        ready: false,
        deadline: None,
        window: 0,
        in_flight: 1200,
        pace: None,
    })?;
    assert!(packet(&mut client).is_some());
    let probe = client.sent.last().ok_or(Error::Protocol)?;
    assert!(probe.number > number);
    assert!(probe.offset <= offset && probe.length >= length);
    Ok(())
}

#[test]
fn invalid_tags_never_release_crypto_or_validate_the_peer() -> Result<(), Error> {
    let mut client = connection(Role::Client)?;
    let mut server = connection(Role::Server)?;
    assert!(writable(&mut client) > 0);
    input(
        &mut client,
        Handshake::Write {
            space: Space::Initial,
            length: alloc::vec![7; 32].len(),
            bytes: alloc::vec![7; 32],
        },
    );
    let mut packet = packet(&mut client).ok_or(Error::Protocol)?;
    let last = packet.bytes.last_mut().ok_or(Error::Capacity)?;
    *last ^= 1;
    input(&mut server, Network::Datagram(Piece::new(packet.bytes)));
    assert!(server.dropped() > 0);
    assert!(!server.validated);
    assert!(
        server
            .space_ref(Space::Initial)?
            .receive
            .present
            .iter()
            .all(|present| !present)
    );
    Ok(())
}

#[test]
fn transport_parameters_authenticate_identity_and_reject_duplicates_and_wrong_roles()
-> Result<(), Error> {
    let server = connection(Role::Server)?;
    let client = connection(Role::Client)?;
    for (sender, receiver) in [(&client, &server), (&server, &client)] {
        let mut bytes = [0; 128];
        let used = sender.parameters(&mut bytes)?;
        let parameters = bytes.get(..used).ok_or(Error::Capacity)?;
        assert!(receiver.check_parameters(parameters).is_ok());
        for cut in 1..parameters.len() {
            let truncated = parameters.get(..cut).ok_or(Error::Capacity)?;
            let complete = receiver.check_parameters(truncated).is_ok();
            if complete {
                assert!(truncated.len() >= 10);
            }
        }
        let mut wrong = parameters.to_vec();
        let identity = wrong.get_mut(2).ok_or(Error::Capacity)?;
        *identity ^= 1;
        assert!(receiver.check_parameters(&wrong).is_err());
        let mut duplicate = parameters.to_vec();
        duplicate.extend_from_slice(parameters);
        assert!(receiver.check_parameters(&duplicate).is_err());
        let mut unknown = parameters.to_vec();
        unknown.extend_from_slice(&[63, 0]);
        assert!(receiver.check_parameters(&unknown).is_ok());
        unknown.extend_from_slice(&[63, 0]);
        assert!(receiver.check_parameters(&unknown).is_err());
    }
    let mut bytes = [0; 128];
    let used = server.parameters(&mut bytes)?;
    assert!(
        server
            .check_parameters(bytes.get(..used).ok_or(Error::Capacity)?)
            .is_err()
    );
    assert!(server.check_parameters(&[]).is_err());
    Ok(())
}

#[test]
fn connection_establishment_requires_parameters_and_withholds_them_until_finished()
-> Result<(), Error> {
    let mut server = connection(Role::Server)?;
    assert!(server.handshake(Handshake::Complete).is_err());
    let client = connection(Role::Client)?;
    let mut bytes = alloc::vec![0;128];
    let length = client.parameters(&mut bytes)?;
    for space in [Space::Handshake, Space::Application] {
        server.handshake(Handshake::Secrets {
            space,
            read: Some([1; 32]),
            write: Some([2; 32]),
        })?;
    }
    server.handshake(Handshake::Parameters { bytes, length })?;
    assert!(server.peer_parameters().is_none());
    server.handshake(Handshake::Complete)?;
    assert!(server.peer_parameters().is_some());
    assert!(matches!(
        Source::<Event>::next(&mut server),
        Some(Event::Established)
    ));
    Ok(())
}

fn pair(version: u32, length: usize) -> Result<(Conn, Conn), Error> {
    let mut client = connection(Role::Client)?;
    let mut server = connection(Role::Server)?;
    let local = [1; 20];
    let remote = [2; 20];
    let local = Id::new(local.get(..length).ok_or(Error::Encoding)?).or(Err(Error::Encoding))?;
    let remote = Id::new(
        remote
            .get(..20usize.saturating_sub(length))
            .ok_or(Error::Encoding)?,
    )
    .or(Err(Error::Encoding))?;
    let initial = [9; 20];
    let initial =
        Id::new(initial.get(..length).ok_or(Error::Encoding)?).or(Err(Error::Encoding))?;
    for (conn, local, peer) in [(&mut client, local, remote), (&mut server, remote, local)] {
        conn.settings.version = version;
        conn.settings.local_id = local;
        conn.settings.peer_id = peer;
        conn.settings.initial_id = initial;
        conn.settings.original_id = initial;
        let initial = conn.space_mut(Space::Initial)?;
        initial.read = None;
        initial.write = None;
        conn.initial_keys()?;
        conn.install(Space::Application, &[3; 32], &[3; 32])?;
        conn.validated = true;
        conn.state = State::Confirmed;
    }
    Ok((client, server))
}

#[test]
fn both_versions_and_every_identifier_length_authenticate_streams_and_crypto() -> Result<(), Error>
{
    for version in [wire::VERSION_1, wire::VERSION_2] {
        for length in 0..=20 {
            let (mut client, mut server) = pair(version, length)?;
            for space in [Space::Initial, Space::Handshake, Space::Application] {
                if space == Space::Handshake {
                    client.install(space, &[4; 32], &[4; 32])?;
                    server.install(space, &[4; 32], &[4; 32])?;
                }
                let data = alloc::vec![23; 61];
                if space == Space::Application {
                    input(
                        &mut client,
                        Frame::Stream {
                            stream: 0,
                            offset: 0,
                            bytes: Piece::new(data.clone()),
                            length: data.len(),
                            fin: true,
                        },
                    );
                } else {
                    let _ = writable(&mut client);
                    input(
                        &mut client,
                        Handshake::Write {
                            space,
                            bytes: data.clone(),
                            length: data.len(),
                        },
                    );
                }
                let datagram = packet(&mut client).ok_or(Error::Protocol)?;
                let mut storage = alloc::vec![0xa5; 11];
                storage.extend_from_slice(&datagram.bytes);
                storage.extend_from_slice(&[0x5a; 13]);
                let mut piece = Piece::new(storage);
                for _ in 0..11 {
                    let _ = piece.next();
                }
                piece.truncate(datagram.length);
                let pointer = piece.as_ref().as_ptr();
                server.receive_datagram(piece.as_mut())?;
                assert!(piece.as_ref().as_ptr() == pointer);
                assert!(
                    piece
                        .buffer()
                        .get(..11)
                        .is_some_and(|prefix| prefix.iter().all(|b| *b == 0xa5))
                );
                assert!(
                    piece
                        .buffer()
                        .get(1211..)
                        .is_some_and(|suffix| suffix.iter().all(|b| *b == 0x5a))
                );
                if space == Space::Application {
                    server.stream_receive = Some(piece);
                    server.stream_cursor = 0;
                    let Some(StreamInput::Frame(Frame::Stream {
                        bytes, length, fin, ..
                    })) = Source::<StreamInput<Vec<u8>>>::next(&mut server)
                    else {
                        return Err(Error::Protocol);
                    };
                    assert!(fin && length == data.len());
                    assert!(bytes.as_ref().iter().eq(data.iter()));
                } else {
                    let slot = server.space_ref(space)?;
                    assert!(slot.receive.bytes.get(..data.len()) == Some(data.as_slice()));
                }
            }
        }
    }
    Ok(())
}

#[test]
fn streams_and_connection_exchange_data_and_real_recovery_feedback_by_direct_calls()
-> Result<(), Error> {
    use crate::quic_streams::{Command as C, Event as E, Settings as Limits, Streams};
    for version in [wire::VERSION_1, wire::VERSION_2] {
        let (mut client, mut server) = pair(version, 8)?;
        let limits = |server| Limits {
            server,
            send_capacity: 16,
            receive_capacity: 16,
            peer_max_data: 64,
            peer_bidi_local: 64,
            peer_bidi_remote: 64,
            peer_uni: 64,
            peer_streams_bidi: 8,
            peer_streams_uni: 8,
            receive_max_data: 64,
            receive_streams_bidi: 8,
            receive_streams_uni: 8,
        };
        let mut sender = Streams::<Vec<u8>>::new(limits(false)).or(Err(Error::Protocol))?;
        let mut receiver = Streams::<Vec<u8>>::new(limits(true)).or(Err(Error::Protocol))?;
        sender.step(
            Time(0),
            &mut FromIter(core::iter::once(C::Open {
                unidirectional: false,
            })),
        );
        let mut granted = 0usize;
        while let Some(event) = Source::<E<Vec<u8>>>::next(&mut sender) {
            if let E::Writable { stream, more } = event {
                granted = more;
                sender.step(
                    Time(0),
                    &mut FromIter(core::iter::once(C::Write {
                        stream,
                        bytes: Piece::new(alloc::vec![31; more]),
                    })),
                );
            }
        }
        assert!(granted > 0);
        sender.step(
            Time(0),
            &mut FromIter(core::iter::once(StreamInput::Buffer(alloc::vec![0; 1200]))),
        );
        SM::<Frame<Vec<u8>>>::step(&mut client, Time(0), &mut sender);
        let datagram = packet(&mut client).ok_or(Error::Protocol)?;
        let mut recovery = recovery::Recovery::new(64, Role::Client, recovery::NewReno::new(1200));
        recover(&mut client, &mut recovery)?;
        input(&mut server, Network::Datagram(Piece::new(datagram.bytes)));
        let mut untouched = FromIter(core::iter::empty::<Network<Vec<u8>>>());
        server.step(Time(0), &mut untouched);
        SM::<StreamInput<Vec<u8>>>::step(&mut receiver, Time(0), &mut server);
        assert!(server.stream_receive.is_none());
        receiver.step(
            Time(0),
            &mut FromIter(core::iter::once(C::Read {
                stream: 0,
                more: granted,
            })),
        );
        receiver.step(
            Time(0),
            &mut FromIter(core::iter::once(C::Buffer(alloc::vec![0; 1200]))),
        );
        let mut delivered = 0usize;
        while let Some(event) = Source::<E<Vec<u8>>>::next(&mut receiver) {
            if let E::Data { length, bytes, .. } = event {
                assert!(
                    bytes
                        .get(..length)
                        .is_some_and(|data| data.iter().all(|byte| *byte == 31))
                );
                delivered = delivered.checked_add(length).ok_or(Error::Capacity)?;
            }
        }
        assert!(delivered == granted);
        let ack = packet(&mut server).ok_or(Error::Protocol)?;
        input(&mut client, Network::Datagram(Piece::new(ack.bytes)));
        recover(&mut client, &mut recovery)?;
        SM::<StreamInput<Vec<u8>>>::step(&mut sender, Time(0), &mut client);
        assert!(client.sent.is_empty());
        let mut renewed = false;
        while let Some(event) = Source::<E<Vec<u8>>>::next(&mut sender) {
            if let E::Writable { more, .. } = event {
                renewed |= more > 0;
            }
        }
        assert!(renewed);
    }
    Ok(())
}

#[test]
fn control_frames_and_their_losses_and_acknowledgements_cross_the_same_boundary()
-> Result<(), Error> {
    for version in [wire::VERSION_1, wire::VERSION_2] {
        let (mut client, mut server) = pair(version, 20)?;
        for frame in [
            Frame::ResetStream {
                stream: 0,
                error: 17,
                final_size: 11,
            },
            Frame::StopSending {
                stream: 0,
                error: 19,
            },
            Frame::MaxData { maximum: 127 },
            Frame::MaxStreamData {
                stream: 0,
                maximum: 61,
            },
        ] {
            let requested = frame.clone();
            input(&mut client, frame);
            let datagram = packet(&mut client).ok_or(Error::Protocol)?;
            let sent = client.sent.last().ok_or(Error::Protocol)?.number;
            while Source::<recovery::Input>::next(&mut client).is_some() {}
            input(&mut server, Network::Datagram(Piece::new(datagram.bytes)));
            let Some(StreamInput::Frame(received)) =
                Source::<StreamInput<Vec<u8>>>::next(&mut server)
            else {
                return Err(Error::Protocol);
            };
            assert!(match (&requested, &received) {
                (
                    Frame::ResetStream {
                        stream: a,
                        error: b,
                        final_size: c,
                    },
                    Frame::ResetStream {
                        stream: d,
                        error: e,
                        final_size: f,
                    },
                ) => a == d && b == e && c == f,
                (
                    Frame::StopSending {
                        stream: a,
                        error: b,
                    },
                    Frame::StopSending {
                        stream: c,
                        error: d,
                    },
                ) => a == c && b == d,
                (Frame::MaxData { maximum: a }, Frame::MaxData { maximum: b }) => a == b,
                (
                    Frame::MaxStreamData {
                        stream: a,
                        maximum: b,
                    },
                    Frame::MaxStreamData {
                        stream: c,
                        maximum: d,
                    },
                ) => a == c && b == d,
                _ => false,
            });
            while Source::<StreamInput<Vec<u8>>>::next(&mut server).is_some() {}
            for acknowledged in [false, true] {
                client.recovery(recovery::Output {
                    gave: if acknowledged {
                        recovery::Gave::Acked {
                            space: Space::Application,
                            number: sent,
                        }
                    } else {
                        recovery::Gave::Lost {
                            space: Space::Application,
                            number: sent,
                        }
                    },
                    ready: false,
                    deadline: None,
                    window: 12000,
                    in_flight: 0,
                    pace: None,
                })?;
                if !acknowledged {
                    assert!(matches!(
                        Source::<StreamInput<Vec<u8>>>::next(&mut client),
                        Some(StreamInput::Lost(_))
                    ));
                } else {
                    assert!(Source::<StreamInput<Vec<u8>>>::next(&mut client).is_none());
                }
            }
            input(&mut client, received);
            let _ = packet(&mut client).ok_or(Error::Protocol)?;
            let number = client.sent.last().ok_or(Error::Protocol)?.number;
            assert!(number > sent);
            while Source::<recovery::Input>::next(&mut client).is_some() {}
            client.recovery(recovery::Output {
                gave: recovery::Gave::Acked {
                    space: Space::Application,
                    number,
                },
                ready: false,
                deadline: None,
                window: 12000,
                in_flight: 0,
                pace: None,
            })?;
            assert!(matches!(
                Source::<StreamInput<Vec<u8>>>::next(&mut client),
                Some(StreamInput::Acknowledged(_))
            ));
        }
    }
    Ok(())
}

#[test]
fn application_and_transport_close_commands_reach_the_peer_in_both_versions() -> Result<(), Error> {
    use crate::quic_streams::{Command as C, Settings as Limits, Streams};
    for version in [wire::VERSION_1, wire::VERSION_2] {
        for application in [false, true] {
            let (mut client, mut server) = pair(version, 0)?;
            let mut streams = Streams::<Vec<u8>>::new(Limits {
                server: false,
                send_capacity: 1,
                receive_capacity: 1,
                peer_max_data: 0,
                peer_bidi_local: 0,
                peer_bidi_remote: 0,
                peer_uni: 0,
                peer_streams_bidi: 0,
                peer_streams_uni: 0,
                receive_max_data: 0,
                receive_streams_bidi: 0,
                receive_streams_uni: 0,
            })
            .or(Err(Error::Protocol))?;
            let error = 73;
            streams.step(
                Time(0),
                &mut FromIter(core::iter::once(C::Close { application, error })),
            );
            SM::<Frame<Vec<u8>>>::step(&mut client, Time(0), &mut streams);
            let mut datagram = packet(&mut client).ok_or(Error::Protocol)?;
            server.receive_datagram(&mut datagram.bytes)?;
            let (_, pn, end) = server.invariant(&datagram.bytes)?;
            let first = *datagram.bytes.first().ok_or(Error::Encoding)?;
            let start = pn
                .checked_add(usize::from(first & 3))
                .and_then(|n| n.checked_add(1))
                .ok_or(Error::Encoding)?;
            let tag = end.checked_sub(16).ok_or(Error::Encoding)?;
            let (frame, _) = parse(
                Time(0),
                wire::Frame::parser(),
                datagram.bytes.get(start..tag).ok_or(Error::Encoding)?,
            )?;
            assert!(matches!(frame, wire::Frame::ApplicationClose(_)) == application);
            assert!(matches!(frame, wire::Frame::ConnectionClose(_)) != application);
            assert!(server.state() == State::Draining && server.error == error);
            assert!(packet(&mut server).is_none());
        }
    }
    Ok(())
}

#[test]
fn the_stream_boundary_pulls_only_one_unconsumed_frame_and_retains_it_until_packet_output()
-> Result<(), Error> {
    let (mut client, mut server) = pair(wire::VERSION_2, 7)?;
    let mut commands = FromIter(
        [
            Frame::MaxData { maximum: 61 },
            Frame::MaxStreamData {
                stream: 0,
                maximum: 37,
            },
        ]
        .into_iter(),
    );
    client.step(Time(0), &mut commands);
    client.step(Time(0), &mut commands);
    assert!(commands.0.len() > 0);
    for _ in 0..2 {
        let packet = packet(&mut client).ok_or(Error::Protocol)?;
        input(&mut server, Network::Datagram(Piece::new(packet.bytes)));
        assert!(matches!(
            Source::<StreamInput<Vec<u8>>>::next(&mut server),
            Some(StreamInput::Frame(_))
        ));
        while Source::<StreamInput<Vec<u8>>>::next(&mut server).is_some() {}
        client.step(Time(0), &mut commands);
    }
    assert!(commands.0.len() == 0);
    assert!(client.stream_send.is_none());
    Ok(())
}

#[test]
fn restarts_preserve_outstanding_crypto_credit_and_reject_changes_after_authentication()
-> Result<(), Error> {
    for retry in [false, true] {
        let mut client = connection(Role::Client)?;
        let credit = writable(&mut client);
        let first = credit / 2;
        client.write_crypto(Space::Initial, alloc::vec![19; first], first)?;
        let peer_id = Id::new(&[5; 12]).or(Err(Error::Encoding))?;
        let token = if retry {
            alloc::vec![27; 32]
        } else {
            Vec::new()
        };
        let version = if retry {
            wire::VERSION_1
        } else {
            wire::VERSION_2
        };
        client.restart(version, peer_id, Piece::new(token.clone()))?;
        let remainder = credit.checked_sub(first).ok_or(Error::Capacity)?;
        client.write_crypto(Space::Initial, alloc::vec![29; remainder], remainder)?;
        let slot = client.space_ref(Space::Initial)?;
        let held = slot
            .transmit
            .iter()
            .try_fold(0usize, |sum, tx| sum.checked_add(tx.length))
            .ok_or(Error::Capacity)?;
        assert!(held.checked_add(slot.credit) == Some(credit));
        assert!(writable(&mut client) == 0);
        assert!(packet(&mut client).is_some());
        client.authenticated = true;
        assert!(client.restart(version, peer_id, Piece::new(token)).is_err());
    }
    Ok(())
}

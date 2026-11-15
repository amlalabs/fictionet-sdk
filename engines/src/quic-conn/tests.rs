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
            local_id,
            peer_id,
            initial_id: [9; 8],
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
        input(&mut server, Network::Datagram(datagram.bytes));
        sent = sent.saturating_add(1);
    }
    assert!(sent > 1);
    let ack = packet(&mut server).ok_or(Error::Protocol)?;
    input(&mut client, Network::Datagram(ack.bytes));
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
        input(&mut server, Network::Datagram(bytes.clone()));
        input(&mut server, Network::Datagram(bytes));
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
    input(&mut server, Network::Datagram(retransmission.bytes));
    input(&mut server, Network::Datagram(lost));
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
    input(&mut client, Command::Close { error: 0 });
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
    input(&mut client, Command::Close { error: 0 });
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
    let previous = *client.sent.last().ok_or(Error::Protocol)?;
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
    let probe = *client.sent.last().ok_or(Error::Protocol)?;
    assert!(probe.number > previous.number);
    assert!(probe.offset <= previous.offset && probe.length >= previous.length);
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
    input(&mut server, Network::Datagram(packet.bytes));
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

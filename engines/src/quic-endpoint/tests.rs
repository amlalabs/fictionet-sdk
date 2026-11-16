use super::*;
use fictionet_codec::Parse;
use fictionet_core::{FromIter, TimerList};
use fictionet_crypto::{Aes128Gcm, Sha256, quic};
use fictionet_protocols::quic::{Packet, ReadPacket};

struct RandomBytes(u64);

impl Random for RandomBytes {
    fn fill(&mut self, out: &mut [u8]) {
        for chunk in out.chunks_mut(32) {
            let digest = Sha256::hmac(b"endpoint test random", &[&self.0.to_be_bytes()]);
            for (to, from) in chunk.iter_mut().zip(digest) {
                *to = from;
            }
            self.0 = self.0.saturating_add(1);
        }
    }
}

type Machine = Endpoint<Vec<u8>, Aes128Gcm, Sha256, RandomBytes, TimerList<usize>>;

type Connection = crate::quic_conn::Connection<Vec<u8>, Aes128Gcm, Sha256>;

fn connection_input<T>(connection: &mut Connection, value: T)
where
    Connection: SM<T>,
{
    connection.step(Time(0), &mut FromIter(core::iter::once(value)));
}

fn connection_packet(
    connection: &mut Connection,
) -> Result<crate::quic_conn::Datagram<Vec<u8>>, Error> {
    connection_input(
        connection,
        crate::quic_conn::Network::Buffer(alloc::vec![0; 1200]),
    );
    Source::<crate::quic_conn::Datagram<Vec<u8>>>::next(connection).ok_or(Error::Encoding)
}

fn connection(
    role: crate::quic_conn::Role,
    version: u32,
    local_id: Id,
    peer_id: Id,
    initial_id: Id,
    original_id: Id,
    retry_id: Option<Id>,
) -> Result<Connection, Error> {
    Connection::new(
        crate::quic_conn::Settings {
            role,
            version,
            local_id,
            peer_id,
            initial_id,
            original_id,
            retry_id,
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
    .or(Err(Error::Crypto))
}

#[test]
fn client_retry_restarts_protected_crypto_and_server_routing_in_both_versions() -> Result<(), Error>
{
    use crate::quic_conn as q;
    for version in [VERSION_1, VERSION_2] {
        let mut clients = machine(false, 2)?;
        let mut servers = machine(true, 2)?;
        let original = Id::new(&[9; 12])?;
        command(
            &mut clients,
            0,
            Command::Open {
                peer: peer(443),
                version,
                initial_id: original,
            },
        );
        let Some(Event::Opened {
            conn,
            local_id,
            initial_id,
            ..
        }) = Source::<Event>::next(&mut clients)
        else {
            return Err(Error::Encoding);
        };
        let mut client = connection(
            q::Role::Client,
            version,
            Id::new(&local_id)?,
            initial_id,
            initial_id,
            original,
            None,
        )?;
        let data = alloc::vec![17; 93];
        let mut writable = false;
        while let Some(event) = Source::<q::HandshakeEvent<Vec<u8>>>::next(&mut client) {
            if let q::HandshakeEvent::Writable {
                space: q::Space::Initial,
                more,
            } = event
            {
                writable = data.len() <= more;
            }
        }
        assert!(writable);
        connection_input(
            &mut client,
            q::Handshake::Write {
                space: q::Space::Initial,
                bytes: data.clone(),
                length: data.len(),
            },
        );
        let first = connection_packet(&mut client)?;
        receive(&mut servers, 0, peer(777), first.bytes);
        let Some(NetworkOutput::Control { bytes, length, .. }) =
            Source::<NetworkOutput<_>>::next(&mut servers)
        else {
            return Err(Error::Encoding);
        };
        let retry = bytes.get(..length).ok_or(Error::Encoding)?.to_vec();
        let mut corrupt = retry.clone();
        *corrupt.last_mut().ok_or(Error::Encoding)? ^= 1;
        receive(&mut clients, 0, peer(443), corrupt);
        assert!(Source::<ConnectionOutput<_>>::next(&mut clients).is_none());
        receive(&mut clients, 0, peer(443), retry.clone());
        let Some(ConnectionOutput::Restart {
            conn: restarted,
            version: selected,
            peer_id,
            token,
        }) = Source::<ConnectionOutput<_>>::next(&mut clients)
        else {
            return Err(Error::Encoding);
        };
        assert!(restarted == conn && selected == version && peer_id != original);
        assert!(!token.is_empty());
        connection_input(
            &mut client,
            q::Network::Restart {
                version: selected,
                peer_id,
                token,
            },
        );
        let second = connection_packet(&mut client)?;
        assert!(second.length >= 1200);
        receive(&mut servers, 0, peer(777), second.bytes);
        let Some(Event::Request {
            conn: accepted,
            local_id: server_id,
            peer_id: client_id,
            initial_id,
            original_id,
            retried,
            ..
        }) = Source::<Event>::next(&mut servers)
        else {
            return Err(Error::Encoding);
        };
        assert!(retried && original_id == original && initial_id == peer_id);
        command(&mut servers, 0, Command::Accept { conn: accepted });
        let Some(ConnectionOutput::Datagram { datagram, .. }) =
            Source::<ConnectionOutput<_>>::next(&mut servers)
        else {
            return Err(Error::Encoding);
        };
        let mut server = connection(
            q::Role::Server,
            version,
            Id::new(&server_id)?,
            client_id,
            initial_id,
            original_id,
            Some(initial_id),
        )?;
        connection_input(&mut server, q::Network::Datagram(datagram.bytes));
        connection_input(
            &mut server,
            q::Handshake::Read {
                space: q::Space::Initial,
                more: data.len(),
                boundary: true,
            },
        );
        connection_input(&mut server, q::Handshake::Buffer(alloc::vec![0; 8192]));
        let mut delivered = false;
        while let Some(event) = Source::<q::HandshakeEvent<Vec<u8>>>::next(&mut server) {
            if let q::HandshakeEvent::Crypto { bytes, length, .. } = event {
                assert!(bytes.get(..length) == Some(data.as_slice()));
                delivered = true;
            }
        }
        assert!(delivered && client.state() == q::State::Handshaking);
        let mut parameters = alloc::vec![0; 128];
        let length = server
            .parameters(&mut parameters)
            .or(Err(Error::Encoding))?;
        connection_input(
            &mut client,
            q::Handshake::Parameters {
                bytes: parameters,
                length,
            },
        );
        assert!(client.state() == q::State::Handshaking);
        receive(&mut clients, 0, peer(443), retry);
        assert!(Source::<ConnectionOutput<_>>::next(&mut clients).is_none());
    }
    Ok(())
}

fn negotiation(local: &[u8], original: Id, versions: &[u32]) -> Result<Vec<u8>, Error> {
    let mut packet = alloc::vec![0; 128];
    let mut at = 0;
    put(&mut packet, &mut at, &[0x80])?;
    put(&mut packet, &mut at, &0u32.to_be_bytes())?;
    put(
        &mut packet,
        &mut at,
        &[u8::try_from(local.len()).or(Err(Error::Encoding))?],
    )?;
    put(&mut packet, &mut at, local)?;
    put(&mut packet, &mut at, &[original.length])?;
    put(&mut packet, &mut at, original.bytes())?;
    for version in versions {
        put(&mut packet, &mut at, &version.to_be_bytes())?;
    }
    packet.truncate(at);
    Ok(packet)
}

#[test]
fn negotiation_checks_both_identifiers_versions_and_authentication_before_restarting()
-> Result<(), Error> {
    for authenticated in [false, true] {
        for current_included in [false, true] {
            let mut endpoint = machine(false, 1)?;
            let original = Id::new(&[9; 8])?;
            command(
                &mut endpoint,
                0,
                Command::Open {
                    peer: peer(443),
                    version: VERSION_1,
                    initial_id: original,
                },
            );
            let Some(Event::Opened { conn, local_id, .. }) = Source::<Event>::next(&mut endpoint)
            else {
                return Err(Error::Encoding);
            };
            if authenticated {
                endpoint.step(
                    Time(0),
                    &mut FromIter(core::iter::once(
                        ConnectionInput::<Vec<u8>>::Authenticated { conn },
                    )),
                );
            }
            let wrong = negotiation(&[37; 8], original, &[VERSION_2])?;
            receive(&mut endpoint, 0, peer(443), wrong);
            assert!(Source::<ConnectionOutput<_>>::next(&mut endpoint).is_none());
            let versions = if current_included {
                &[VERSION_2, VERSION_1][..]
            } else {
                &[VERSION_2][..]
            };
            receive(
                &mut endpoint,
                0,
                peer(443),
                negotiation(&local_id, original, versions)?,
            );
            let restart = Source::<ConnectionOutput<_>>::next(&mut endpoint);
            if !authenticated && !current_included {
                let Some(ConnectionOutput::Restart {
                    conn: restarted,
                    version,
                    peer_id,
                    token,
                }) = restart
                else {
                    return Err(Error::Encoding);
                };
                assert!(
                    restarted == conn
                        && version != VERSION_1
                        && peer_id != original
                        && token.is_empty()
                );
                let fresh = endpoint.slots.first().ok_or(Error::Capacity)?.identity;
                assert!(fresh.original_id == peer_id);
            } else {
                assert!(restart.is_none());
            }
            endpoint.step(
                Time(0),
                &mut FromIter(core::iter::once(ConnectionInput::<Vec<u8>>::Closed {
                    conn,
                })),
            );
            command(
                &mut endpoint,
                0,
                Command::Open {
                    peer: peer(443),
                    version: VERSION_1,
                    initial_id: original,
                },
            );
            let Some(Event::Opened { conn: later, .. }) = Source::<Event>::next(&mut endpoint)
            else {
                return Err(Error::Encoding);
            };
            assert!(later.0 > conn.0);
        }
    }
    Ok(())
}

#[test]
fn client_open_without_retry_learns_the_authenticated_server_identifier() -> Result<(), Error> {
    use crate::quic_conn as q;
    for version in [VERSION_1, VERSION_2] {
        let mut clients = machine(false, 1)?;
        let mut servers = machine(false, 1)?;
        let original = Id::new(&[9; 20])?;
        command(
            &mut clients,
            0,
            Command::Open {
                peer: peer(443),
                version,
                initial_id: original,
            },
        );
        let Some(Event::Opened { conn, local_id, .. }) = Source::<Event>::next(&mut clients) else {
            return Err(Error::Encoding);
        };
        let mut client = connection(
            q::Role::Client,
            version,
            Id::new(&local_id)?,
            original,
            original,
            original,
            None,
        )?;
        while Source::<q::HandshakeEvent<Vec<u8>>>::next(&mut client).is_some() {}
        let request = alloc::vec![23; 61];
        connection_input(
            &mut client,
            q::Handshake::Write {
                space: q::Space::Initial,
                bytes: request.clone(),
                length: request.len(),
            },
        );
        let initial = connection_packet(&mut client)?;
        receive(&mut servers, 0, peer(777), initial.bytes);
        let Some(Event::Request {
            conn: accepted,
            local_id: server_id,
            peer_id,
            initial_id,
            original_id,
            retried,
            ..
        }) = Source::<Event>::next(&mut servers)
        else {
            return Err(Error::Encoding);
        };
        assert!(!retried);
        command(&mut servers, 0, Command::Accept { conn: accepted });
        let Some(ConnectionOutput::Datagram { datagram, .. }) =
            Source::<ConnectionOutput<_>>::next(&mut servers)
        else {
            return Err(Error::Encoding);
        };
        let mut server = connection(
            q::Role::Server,
            version,
            Id::new(&server_id)?,
            peer_id,
            initial_id,
            original_id,
            None,
        )?;
        connection_input(&mut server, q::Network::Datagram(datagram.bytes));
        while Source::<q::HandshakeEvent<Vec<u8>>>::next(&mut server).is_some() {}
        let response = alloc::vec![31; 71];
        connection_input(
            &mut server,
            q::Handshake::Write {
                space: q::Space::Initial,
                bytes: response.clone(),
                length: response.len(),
            },
        );
        let packet = connection_packet(&mut server)?;
        receive(&mut clients, 0, peer(443), packet.bytes);
        let Some(ConnectionOutput::Datagram { datagram, .. }) =
            Source::<ConnectionOutput<_>>::next(&mut clients)
        else {
            return Err(Error::Encoding);
        };
        connection_input(&mut client, q::Network::Datagram(datagram.bytes));
        assert!(matches!(
            Source::<q::Event>::next(&mut client),
            Some(q::Event::Authenticated)
        ));
        clients.step(
            Time(0),
            &mut FromIter(core::iter::once(
                ConnectionInput::<Vec<u8>>::Authenticated { conn },
            )),
        );
        connection_input(
            &mut client,
            q::Handshake::Read {
                space: q::Space::Initial,
                more: response.len(),
                boundary: true,
            },
        );
        connection_input(&mut client, q::Handshake::Buffer(alloc::vec![0; 8192]));
        let Some(q::HandshakeEvent::Crypto { bytes, length, .. }) =
            Source::<q::HandshakeEvent<Vec<u8>>>::next(&mut client)
        else {
            return Err(Error::Encoding);
        };
        assert!(bytes.get(..length) == Some(response.as_slice()));
        let mut parameters = alloc::vec![0; 128];
        let length = server
            .parameters(&mut parameters)
            .or(Err(Error::Encoding))?;
        connection_input(
            &mut client,
            q::Handshake::Parameters {
                bytes: parameters,
                length,
            },
        );
        assert!(client.state() == q::State::Handshaking);
        let selected = if version == VERSION_1 {
            VERSION_2
        } else {
            VERSION_1
        };
        receive(
            &mut clients,
            0,
            peer(443),
            negotiation(&local_id, original, &[selected])?,
        );
        assert!(Source::<ConnectionOutput<_>>::next(&mut clients).is_none());
    }
    Ok(())
}

fn machine(retry: bool, capacity: usize) -> Result<Machine, Error> {
    Machine::new(
        Settings {
            capacity,
            request_timeout: 50,
            draining_period: 30,
            retry,
        },
        RandomBytes(0),
        TimerList::default(),
    )
}

fn peer(port: u16) -> Peer {
    Peer {
        address: [3; 16],
        port,
    }
}

fn packet(version: u32, dcid: &[u8], scid: &[u8], token: &[u8]) -> Result<Vec<u8>, Error> {
    let first = if version == VERSION_2 { 0xd0 } else { 0xc0 };
    let mut bytes = alloc::vec![0; 1200];
    let mut at = 0;
    put(&mut bytes, &mut at, &[first])?;
    put(&mut bytes, &mut at, &version.to_be_bytes())?;
    put(
        &mut bytes,
        &mut at,
        &[u8::try_from(dcid.len()).or(Err(Error::Encoding))?],
    )?;
    put(&mut bytes, &mut at, dcid)?;
    put(
        &mut bytes,
        &mut at,
        &[u8::try_from(scid.len()).or(Err(Error::Encoding))?],
    )?;
    put(&mut bytes, &mut at, scid)?;
    if token.len() >= 64 {
        return Err(Error::Encoding);
    }
    put(
        &mut bytes,
        &mut at,
        &[u8::try_from(token.len()).or(Err(Error::Encoding))?],
    )?;
    put(&mut bytes, &mut at, token)?;
    Ok(bytes)
}

fn short(id: &[u8; 8], length: usize) -> Result<Vec<u8>, Error> {
    let mut bytes = alloc::vec![0; length];
    let mut at = 0;
    put(&mut bytes, &mut at, &[0x5f])?;
    put(&mut bytes, &mut at, id)?;
    Ok(bytes)
}

fn receive(machine: &mut Machine, now: u64, peer: Peer, bytes: Vec<u8>) {
    machine.step(
        Time(now),
        &mut FromIter(
            [Network::Datagram(Datagram {
                peer,
                bytes: Piece::new(bytes),
            })]
            .into_iter(),
        ),
    );
}

fn command(machine: &mut Machine, now: u64, command: Command) {
    machine.step(Time(now), &mut FromIter([command].into_iter()));
}

fn accept(
    machine: &mut Machine,
    port: u16,
    version: u32,
) -> Result<(Conn, [u8; 8], [u8; 16]), Error> {
    let dcid = [port as u8; 12];
    receive(
        machine,
        0,
        peer(port),
        packet(version, &dcid, &[7; 8], &[])?,
    );
    let Some(Event::Request {
        conn,
        local_id,
        reset_token,
        ..
    }) = Source::<Event>::next(machine)
    else {
        return Err(Error::Encoding);
    };
    command(machine, 0, Command::Accept { conn });
    assert!(matches!(
        Source::<ConnectionOutput<_>>::next(machine),
        Some(ConnectionOutput::Datagram { .. })
    ));
    Ok((conn, local_id, reset_token))
}

#[test]
fn issued_identifiers_route_only_their_connection_across_slot_reuse() -> Result<(), Error> {
    let mut machine = machine(false, 4)?;
    let mut retired = Vec::new();
    for round in 0u16..64 {
        let mut active = Vec::new();
        for port in 1..=4 {
            active.push(accept(
                &mut machine,
                port,
                if round % 2 == 0 { VERSION_1 } else { VERSION_2 },
            )?);
        }
        for (conn, id, _) in &active {
            for old in &retired {
                assert!(id != old);
            }
            receive(&mut machine, 0, peer(99), short(id, 64)?);
            let Some(ConnectionOutput::Datagram {
                conn: routed,
                datagram,
            }) = Source::<ConnectionOutput<_>>::next(&mut machine)
            else {
                return Err(Error::Encoding);
            };
            assert!(routed == *conn);
            assert!(datagram.peer == peer(99));
            assert!(Source::<ConnectionOutput<_>>::next(&mut machine).is_none());
        }
        for (conn, id, _) in active {
            machine.step(
                Time(0),
                &mut FromIter([ConnectionInput::Closed { conn }].into_iter()),
            );
            retired.push(id);
            command(&mut machine, 0, Command::Accept { conn });
            assert!(Source::<Event>::next(&mut machine).is_none());
        }
    }
    Ok(())
}

#[test]
fn identifier_reuse_control_routes_a_late_packet_to_the_wrong_lifetime() -> Result<(), Error> {
    let mut machine = machine(false, 1)?;
    let (old, id, _) = accept(&mut machine, 1, VERSION_1)?;
    machine.step(
        Time(0),
        &mut FromIter([ConnectionInput::Closed { conn: old }].into_iter()),
    );
    // The control deliberately rewinds the actual allocator, then sends an old packet.
    machine.next = old.0;
    let (new, _, _) = accept(&mut machine, 2, VERSION_1)?;
    receive(&mut machine, 0, peer(1), short(&id, 64)?);
    assert!(matches!(Source::<ConnectionOutput<_>>::next(&mut machine),
        Some(ConnectionOutput::Datagram { conn, .. }) if conn == new));
    assert!(old == new);
    Ok(())
}

#[test]
fn a_retired_local_identifier_cannot_become_a_new_initial_alias() -> Result<(), Error> {
    let mut machine = machine(false, 1)?;
    let (old, id, _) = accept(&mut machine, 1, VERSION_1)?;
    machine.step(
        Time(0),
        &mut FromIter([ConnectionInput::Closed { conn: old }].into_iter()),
    );
    for version in [VERSION_1, VERSION_2] {
        receive(
            &mut machine,
            0,
            peer(2),
            packet(version, &id, &[81; 8], &[])?,
        );
        assert!(Source::<Event>::next(&mut machine).is_none());
        assert!(Source::<ConnectionOutput<_>>::next(&mut machine).is_none());
    }
    let (new, _, _) = accept(&mut machine, 2, VERSION_2)?;
    assert!(new != old);
    Ok(())
}

#[test]
fn an_initial_alias_cannot_steal_an_issued_identifier() -> Result<(), Error> {
    let mut machine = machine(false, 2)?;
    let future = 2u64.to_be_bytes();
    receive(
        &mut machine,
        0,
        peer(1),
        packet(VERSION_1, &future, &[7; 8], &[])?,
    );
    let Some(Event::Request { conn: first, .. }) = Source::<Event>::next(&mut machine) else {
        return Err(Error::Encoding);
    };
    command(&mut machine, 0, Command::Accept { conn: first });
    Source::<ConnectionOutput<_>>::next(&mut machine);
    let (second, id, _) = accept(&mut machine, 2, VERSION_1)?;
    assert!(id == future);
    receive(
        &mut machine,
        0,
        peer(1),
        packet(VERSION_1, &id, &[7; 8], &[])?,
    );
    assert!(matches!(Source::<ConnectionOutput<_>>::next(&mut machine),
        Some(ConnectionOutput::Datagram { conn, .. }) if conn == second));
    Ok(())
}

#[test]
fn changing_the_initial_source_identifier_cannot_create_another_association() -> Result<(), Error> {
    let mut machine = machine(false, 2)?;
    let original = [41; 12];
    receive(
        &mut machine,
        0,
        peer(1),
        packet(VERSION_1, &original, &[71; 8], &[])?,
    );
    let Some(Event::Request { conn, .. }) = Source::<Event>::next(&mut machine) else {
        return Err(Error::Encoding);
    };
    command(&mut machine, 0, Command::Accept { conn });
    Source::<ConnectionOutput<_>>::next(&mut machine);
    receive(
        &mut machine,
        0,
        peer(1),
        packet(VERSION_1, &original, &[72; 8], &[])?,
    );
    assert!(Source::<Event>::next(&mut machine).is_none());
    assert!(Source::<ConnectionOutput<_>>::next(&mut machine).is_none());
    receive(
        &mut machine,
        0,
        peer(1),
        packet(VERSION_1, &original, &[71; 8], &[])?,
    );
    assert!(matches!(Source::<ConnectionOutput<_>>::next(&mut machine),
        Some(ConnectionOutput::Datagram { conn: routed, .. }) if routed == conn));
    Ok(())
}

#[test]
fn retry_validates_the_path_once_and_its_integrity_in_both_versions() -> Result<(), Error> {
    for version in [VERSION_1, VERSION_2] {
        let mut machine = machine(true, 2)?;
        let original = [91; 12];
        let source = [73; 8];
        receive(
            &mut machine,
            0,
            peer(1),
            packet(version, &original, &source, &[])?,
        );
        assert!(Source::<Event>::next(&mut machine).is_none());
        let Some(NetworkOutput::Control { bytes, length, .. }) =
            Source::<NetworkOutput<_>>::next(&mut machine)
        else {
            return Err(Error::Encoding);
        };
        let wire = bytes.get(..length).ok_or(Error::Encoding)?;
        let mut parser = ReadPacket::new(8).or(Err(Error::Encoding))?;
        parser.step(Time(0), &mut Piece::new(wire));
        parser.end().or(Err(Error::Encoding))?;
        let Some(Ok(Fed::Last(Packet::Retry {
            header, token, tag, ..
        }))) = parser.next()
        else {
            return Err(Error::Encoding);
        };
        let retry_id = header.scid.of(wire).ok_or(Error::Encoding)?;
        assert!(retry_id != original);
        let token = token.of(wire).ok_or(Error::Encoding)?;
        let tag: [u8; 16] = tag
            .of(wire)
            .ok_or(Error::Encoding)?
            .try_into()
            .or(Err(Error::Encoding))?;
        let mut pseudo = Vec::new();
        pseudo.push(u8::try_from(original.len()).or(Err(Error::Encoding))?);
        pseudo.extend_from_slice(&original);
        pseudo.extend_from_slice(
            wire.get(..length.checked_sub(16).ok_or(Error::Encoding)?)
                .ok_or(Error::Encoding)?,
        );
        let crypto_version = if version == VERSION_1 {
            quic::Version::V1
        } else {
            quic::Version::V2
        };
        assert!(quic::verify_retry_tag(crypto_version, &pseudo, &tag).is_ok());
        for port in [2, 3] {
            receive(
                &mut machine,
                1,
                peer(port),
                packet(version, retry_id, &source, token)?,
            );
            assert!(Source::<Event>::next(&mut machine).is_none());
        }
        let mut corrupt = token.to_vec();
        *corrupt.first_mut().ok_or(Error::Encoding)? ^= 1;
        receive(
            &mut machine,
            1,
            peer(1),
            packet(version, retry_id, &source, &corrupt)?,
        );
        assert!(Source::<Event>::next(&mut machine).is_none());
        receive(
            &mut machine,
            1,
            peer(1),
            packet(version, retry_id, &source, token)?,
        );
        let Some(Event::Request {
            conn,
            retried,
            original_id,
            initial_id,
            ..
        }) = Source::<Event>::next(&mut machine)
        else {
            return Err(Error::Encoding);
        };
        assert!(retried && original_id.bytes() == original && initial_id.bytes() == retry_id);
        command(&mut machine, 1, Command::Accept { conn });
        assert!(Source::<Event>::next(&mut machine).is_none());
        assert!(Source::<NetworkOutput<_>>::next(&mut machine).is_none());
        machine.step(
            Time(1),
            &mut FromIter([ConnectionInput::Closed { conn }].into_iter()),
        );
        receive(
            &mut machine,
            1,
            peer(1),
            packet(version, retry_id, &source, token)?,
        );
        assert!(Source::<Event>::next(&mut machine).is_none());
        assert!(Source::<NetworkOutput<_>>::next(&mut machine).is_none());
    }
    Ok(())
}

#[test]
fn version_negotiation_echoes_invariants_and_never_answers_itself() -> Result<(), Error> {
    let mut machine = machine(false, 2)?;
    for length in [0, 8, 20, 255] {
        let destination = alloc::vec![19; length];
        let source = alloc::vec![29; length];
        receive(
            &mut machine,
            0,
            peer(1),
            packet(0xface_b00c, &destination, &source, &[])?,
        );
        let Some(NetworkOutput::Control { bytes, length, .. }) =
            Source::<NetworkOutput<_>>::next(&mut machine)
        else {
            return Err(Error::Encoding);
        };
        let wire = bytes.get(..length).ok_or(Error::Encoding)?;
        let mut parser = ReadPacket::new(8).or(Err(Error::Encoding))?;
        parser.step(Time(0), &mut Piece::new(wire));
        parser.end().or(Err(Error::Encoding))?;
        let Some(Ok(Fed::Last(Packet::VersionNegotiation {
            header, versions, ..
        }))) = parser.next()
        else {
            return Err(Error::Encoding);
        };
        assert!(header.dcid.of(wire) == Some(source.as_slice()));
        assert!(header.scid.of(wire) == Some(destination.as_slice()));
        for item in versions.items(wire) {
            assert!(matches!(item.value, VERSION_1 | VERSION_2));
        }
        let route = decode(Time(0), wire)?;
        assert!(route.version == 0);
        receive(&mut machine, 0, peer(1), wire.to_vec());
        assert!(Source::<NetworkOutput<_>>::next(&mut machine).is_none());
    }
    Ok(())
}

#[test]
fn reset_is_smaller_than_its_trigger_and_uses_the_advertised_token() -> Result<(), Error> {
    let mut machine = machine(false, 2)?;
    let (conn, id, token) = accept(&mut machine, 1, VERSION_1)?;
    machine.step(
        Time(0),
        &mut FromIter([ConnectionInput::Closed { conn }].into_iter()),
    );
    for length in 21..128 {
        receive(&mut machine, 0, peer(1), short(&id, length)?);
        let output = Source::<NetworkOutput<_>>::next(&mut machine);
        if length == 21 {
            assert!(output.is_none());
        } else {
            let Some(NetworkOutput::Control {
                bytes,
                length: sent,
                ..
            }) = output
            else {
                return Err(Error::Encoding);
            };
            assert!(sent >= 21 && sent < length);
            assert!(bytes.first().ok_or(Error::Encoding)? & 0xc0 == 0x40);
            let start = sent.checked_sub(16).ok_or(Error::Encoding)?;
            assert!(bytes.get(start..sent) == Some(token.as_slice()));
        }
    }
    Ok(())
}

#[test]
fn peer_reset_drains_only_its_connection_and_suppresses_queued_sends() -> Result<(), Error> {
    let mut machine = machine(false, 2)?;
    let (first, id, _) = accept(&mut machine, 1, VERSION_1)?;
    let (second, other_id, _) = accept(&mut machine, 2, VERSION_2)?;
    let token = [203; 16];
    machine.step(
        Time(0),
        &mut FromIter(
            [
                ConnectionInput::ResetToken {
                    conn: first,
                    peer: peer(1),
                    token: Some(token),
                },
                ConnectionInput::Send {
                    conn: first,
                    datagram: Datagram {
                        peer: peer(1),
                        bytes: Piece::new(short(&id, 64)?),
                    },
                },
            ]
            .into_iter(),
        ),
    );
    let mut reset = alloc::vec![0; 31];
    reset
        .get_mut(15..)
        .ok_or(Error::Encoding)?
        .copy_from_slice(&token);
    receive(&mut machine, 0, peer(2), reset.clone());
    assert!(Source::<ConnectionOutput<_>>::next(&mut machine).is_none());
    receive(&mut machine, 0, peer(1), reset);
    assert!(
        matches!(Source::<ConnectionOutput<_>>::next(&mut machine), Some(ConnectionOutput::Reset { conn }) if conn == first)
    );
    assert!(Source::<NetworkOutput<_>>::next(&mut machine).is_none());
    receive(&mut machine, 0, peer(2), short(&other_id, 64)?);
    assert!(
        matches!(Source::<ConnectionOutput<_>>::next(&mut machine), Some(ConnectionOutput::Datagram { conn, .. }) if conn == second)
    );
    assert!(Source::<ConnectionOutput<_>>::next(&mut machine).is_none());
    Ok(())
}

#[test]
fn each_neighbor_makes_progress_when_both_connections_stay_ready() -> Result<(), Error> {
    let mut machine = machine(false, 2)?;
    let (first, first_id, _) = accept(&mut machine, 1, VERSION_1)?;
    let (second, second_id, _) = accept(&mut machine, 2, VERSION_1)?;
    for (conn, id, port) in [(first, first_id, 1), (second, second_id, 2)] {
        receive(&mut machine, 0, peer(port), short(&id, 64)?);
        machine.step(
            Time(0),
            &mut FromIter(
                [ConnectionInput::Send {
                    conn,
                    datagram: Datagram {
                        peer: peer(port),
                        bytes: Piece::new(short(&id, 64)?),
                    },
                }]
                .into_iter(),
            ),
        );
    }
    let mut receive_first = false;
    let mut receive_second = false;
    let mut send_first = false;
    let mut send_second = false;
    for _ in 0..4 {
        let Some(ConnectionOutput::Datagram { conn, .. }) =
            Source::<ConnectionOutput<_>>::next(&mut machine)
        else {
            return Err(Error::Encoding);
        };
        receive_first |= conn == first;
        receive_second |= conn == second;
        let (port, id) = if conn == first {
            (1, first_id)
        } else {
            (2, second_id)
        };
        receive(&mut machine, 0, peer(port), short(&id, 64)?);
        let Some(NetworkOutput::Datagram(datagram)) =
            Source::<NetworkOutput<_>>::next(&mut machine)
        else {
            return Err(Error::Encoding);
        };
        send_first |= datagram.peer == peer(1);
        send_second |= datagram.peer == peer(2);
        let (conn, id) = if datagram.peer == peer(1) {
            (first, first_id)
        } else {
            (second, second_id)
        };
        machine.step(
            Time(0),
            &mut FromIter(
                [ConnectionInput::Send {
                    conn,
                    datagram: Datagram {
                        peer: datagram.peer,
                        bytes: Piece::new(short(&id, 64)?),
                    },
                }]
                .into_iter(),
            ),
        );
    }
    assert!(receive_first && receive_second && send_first && send_second);
    Ok(())
}

#[test]
fn timeout_and_capacity_do_not_block_commands_or_reuse_a_name() -> Result<(), Error> {
    let mut machine = machine(false, 1)?;
    receive(
        &mut machine,
        0,
        peer(1),
        packet(VERSION_1, &[3; 12], &[7; 8], &[])?,
    );
    let Some(Event::Request { conn: expired, .. }) = Source::<Event>::next(&mut machine) else {
        return Err(Error::Encoding);
    };
    let before = machine.dropped();
    receive(
        &mut machine,
        0,
        peer(2),
        packet(VERSION_2, &[4; 12], &[7; 8], &[])?,
    );
    assert!(machine.dropped() > before);
    command(&mut machine, 50, Command::Accept { conn: expired });
    let (conn, id, _) = accept(&mut machine, 2, VERSION_2)?;
    assert!(conn != expired);
    command(&mut machine, 50, Command::Reject { conn: expired });
    receive(&mut machine, 50, peer(2), short(&id, 64)?);
    assert!(
        matches!(Source::<ConnectionOutput<_>>::next(&mut machine), Some(ConnectionOutput::Datagram { conn: routed, .. }) if routed == conn)
    );
    machine.next = u64::MAX;
    machine.step(
        Time(50),
        &mut FromIter([ConnectionInput::Closed { conn }].into_iter()),
    );
    receive(
        &mut machine,
        50,
        peer(3),
        packet(VERSION_1, &[9; 12], &[7; 8], &[])?,
    );
    assert!(Source::<Event>::next(&mut machine).is_none());
    Ok(())
}

#[test]
fn routing_parser_ignores_protected_bits_and_preserves_spans_at_every_cut() -> Result<(), Error> {
    for version in [VERSION_1, VERSION_2] {
        let mut wire = packet(version, &[31; 12], &[17; 8], &[13; 32])?;
        *wire.first_mut().ok_or(Error::Encoding)? |= 15;
        let expected = decode(Time(0), &wire)?;
        for cut in 0..=expected.end {
            let mut parser = ReadRoute::new(8).or(Err(Error::Encoding))?;
            parser.step(
                Time(0),
                &mut Piece::new(wire.get(..cut).ok_or(Error::Encoding)?),
            );
            parser.step(
                Time(0),
                &mut Piece::new(wire.get(cut..).ok_or(Error::Encoding)?),
            );
            let Some(Ok(Fed::Last(route))) = parser.next() else {
                return Err(Error::Encoding);
            };
            assert!(route == expected);
            assert!(route.destination.of(&wire) == Some([31; 12].as_slice()));
            assert!(route.source.of(&wire) == Some([17; 8].as_slice()));
            assert!(route.token.of(&wire) == Some([13; 32].as_slice()));
        }
    }
    Ok(())
}

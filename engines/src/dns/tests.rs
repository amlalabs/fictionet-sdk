use super::*;
use fictionet_core::FromIter;
use hickory_proto::op::{Message as OtherMessage, MessageType, OpCode, Query as OtherQuery};
use hickory_proto::rr::{Name as OtherName, RData, Record as OtherRecord, RecordType, rdata};

fn name_error<E>(_: E) -> Failure {
    Failure::Name
}

fn message_error<E>(_: E) -> Failure {
    Failure::Message
}

fn query(kind: u16) -> Result<Query, Failure> {
    Ok(Query {
        id: 371,
        name: Name::new(b"\x03www\x07example\0")?,
        kind,
        local: Endpoint {
            address: Address::V4([192, 0, 2, 10]),
            port: 41001,
        },
        server: Endpoint {
            address: Address::V4([192, 0, 2, 53]),
            port: 53,
        },
        deadline: Time(100),
    })
}

fn submit(resolver: &mut Resolver, query: Query) {
    resolver.step(
        Time(1),
        &mut FromIter(core::iter::once(ResolverCommand::Query(query))),
    );
}

fn outgoing(resolver: &mut Resolver) -> Result<Datagram<[u8; 512]>, Failure> {
    Source::<Datagram<[u8; 512]>>::next(resolver).ok_or(Failure::Message)
}

fn result(resolver: &mut Resolver) -> Option<Resolution> {
    let ResolverEvent::Resolution(resolution) = Source::<ResolverEvent>::next(resolver)?;
    Some(resolution)
}

fn response(query: Query, address: Address) -> Result<Datagram<[u8; 512]>, Failure> {
    encode(
        query.server,
        query.local,
        Message {
            id: query.id,
            flags: 0x8400,
            name: query.name,
            kind: query.kind,
            address: Some(address),
        },
        60,
    )
}

#[test]
fn authority_and_resolver_preserve_the_query_and_both_address_families() -> Result<(), Failure> {
    for address in [Address::V4([203, 0, 113, 7]), Address::V6([7; 16])] {
        let query = query(address.kind())?;
        let mut authority = Authority::<4>::new(query.server, 50);
        let mut resolver = Resolver::new();
        submit(&mut resolver, query);
        SM::<Datagram<[u8; 512]>>::step(&mut authority, Time(2), &mut resolver);
        answer(&mut authority, Some(address), 60)?;
        SM::<Datagram<[u8; 512]>>::step(&mut resolver, Time(3), &mut authority);
        let resolution = result(&mut resolver).ok_or(Failure::Message)?;
        assert!(resolution.query == query);
        assert!(resolution.result == Ok(address));
        assert!(result(&mut resolver).is_none());
    }
    Ok(())
}

#[test]
fn every_key_component_is_required_even_when_the_id_only_control_accepts() -> Result<(), Failure> {
    let query = query(1)?;
    let address = Address::V4([203, 0, 113, 9]);
    for change in 0..7 {
        let mut altered = query;
        match change {
            0 => altered.id ^= 1,
            1 => altered.name = Name::new(b"\x03bad\x07example\0")?,
            2 => altered.kind = 28,
            3 => altered.server.address = Address::V4([192, 0, 2, 54]),
            4 => altered.server.port ^= 1,
            5 => altered.local.address = Address::V4([192, 0, 2, 11]),
            _ => altered.local.port ^= 1,
        }
        let mut resolver = Resolver::new();
        submit(&mut resolver, query);
        let _ = outgoing(&mut resolver)?;
        let packet = response(altered, address)?;
        let id_only_accepts = parse(Time(0), Piece::new(payload(&packet).as_ref()))?.id == query.id;
        assert!(id_only_accepts == (change != 0));
        resolver.step(Time(2), &mut FromIter(core::iter::once(packet)));
        assert!(result(&mut resolver).is_none());
        resolver.step(
            Time(3),
            &mut FromIter(core::iter::once(response(query, address)?)),
        );
        assert!(matches!(result(&mut resolver), Some(r) if r.result == Ok(address)));
    }
    Ok(())
}

#[test]
fn deadline_cancels_unsent_work_and_backpressure_preserves_inputs() -> Result<(), Failure> {
    let query = query(1)?;
    let mut resolver = Resolver::new();
    submit(&mut resolver, query);
    let mut queued = FromIter(core::iter::once(ResolverCommand::Query(query)));
    resolver.step(Time(2), &mut queued);
    assert!(queued.next().is_some());
    let mut incoming = FromIter(core::iter::once(response(query, Address::V4([1; 4]))?));
    resolver.step(query.deadline, &mut incoming);
    assert!(incoming.next().is_some());
    assert!(outgoing(&mut resolver).is_err());
    assert!(matches!(result(&mut resolver), Some(r) if r.result == Err(Failure::Timeout)));
    assert!(result(&mut resolver).is_none());
    Ok(())
}

#[test]
fn malformed_truncated_and_query_packets_cannot_publish_an_address() -> Result<(), Failure> {
    let query = query(1)?;
    let address = Address::V4([203, 0, 113, 5]);
    let packet = response(query, address)?;
    for cut in 0..payload(&packet).len() {
        let mut resolver = Resolver::new();
        submit(&mut resolver, query);
        let mut bytes = Piece::new(payload(&packet).as_ref());
        bytes.truncate(cut);
        resolver.step(
            Time(2),
            &mut FromIter(core::iter::once(Datagram::Packet {
                source: query.server,
                destination: query.local,
                bytes,
            })),
        );
        assert!(result(&mut resolver).is_none());
    }
    for flags in [0x0100, 0x8200, 0x8800] {
        let mut resolver = Resolver::new();
        submit(&mut resolver, query);
        let packet = encode(
            query.server,
            query.local,
            Message {
                id: query.id,
                flags,
                name: query.name,
                kind: query.kind,
                address: Some(address),
            },
            60,
        )?;
        resolver.step(Time(2), &mut FromIter(core::iter::once(packet)));
        assert!(result(&mut resolver).is_none());
    }
    Ok(())
}

#[test]
fn hickory_reads_authority_answers_and_supplies_resolver_answers() -> Result<(), Failure> {
    for address in [Address::V4([203, 0, 113, 8]), Address::V6([8; 16])] {
        let query = query(address.kind())?;
        let mut resolver = Resolver::new();
        submit(&mut resolver, query);
        let packet = outgoing(&mut resolver)?;
        let request = OtherMessage::from_vec(payload(&packet).as_ref()).map_err(message_error)?;
        assert!(
            request
                .queries
                .iter()
                .all(|q| u16::from(q.query_type()) == query.kind)
        );
        let mut other = request.clone();
        other.metadata.message_type = MessageType::Response;
        let name = request
            .queries
            .first()
            .ok_or(Failure::Message)?
            .name()
            .clone();
        let data = match address {
            Address::V4(value) => RData::A(rdata::A(value.into())),
            Address::V6(value) => RData::AAAA(rdata::AAAA(value.into())),
        };
        other.add_answer(OtherRecord::from_rdata(name, 60, data));
        let bytes = other.to_vec().map_err(message_error)?;
        resolver.step(
            Time(2),
            &mut FromIter(core::iter::once(Datagram::Packet {
                source: query.server,
                destination: query.local,
                bytes: Piece::new(bytes.as_slice()),
            })),
        );
        assert!(
            matches!(result(&mut resolver), Some(r) if r.query == query && r.result == Ok(address))
        );

        let mut authority = Authority::<4>::new(query.server, 50);
        authority.step(Time(3), &mut FromIter(core::iter::once(packet)));
        answer(&mut authority, Some(address), 60)?;
        let packet = Source::<Datagram<[u8; 512]>>::next(&mut authority).ok_or(Failure::Message)?;
        let answer = OtherMessage::from_vec(payload(&packet).as_ref()).map_err(message_error)?;
        assert!(answer.authoritative);
        assert!(answer.id == request.id);
        assert!(answer.queries == request.queries);
        let expected = &other.answers.first().ok_or(Failure::Message)?.data;
        assert!(answer.answers.iter().any(|r| &r.data == expected));
    }
    Ok(())
}

#[test]
fn case_and_compression_preserve_name_identity_and_wrong_record_owners_do_not_resolve()
-> Result<(), Failure> {
    let query = query(1)?;
    let upper = Name::new(b"\x03WWW\x07EXAMPLE\0")?;
    assert!(upper == query.name);
    let mut other = OtherMessage::new(query.id, MessageType::Response, OpCode::Query);
    let name = OtherName::from_ascii("WWW.EXAMPLE.").map_err(name_error)?;
    other.add_query(OtherQuery::query(name, RecordType::A));
    other.add_answer(OtherRecord::from_rdata(
        OtherName::from_ascii("bad.example.").map_err(name_error)?,
        60,
        RData::A(rdata::A([203, 0, 113, 8].into())),
    ));
    let bytes = other.to_vec().map_err(message_error)?;
    let mut resolver = Resolver::new();
    submit(&mut resolver, query);
    resolver.step(
        Time(2),
        &mut FromIter(core::iter::once(Datagram::Packet {
            source: query.server,
            destination: query.local,
            bytes: Piece::new(bytes.as_slice()),
        })),
    );
    assert!(matches!(result(&mut resolver), Some(r) if r.result == Err(Failure::NoAddress)));
    Ok(())
}

#[test]
fn authority_refuses_unserved_names_and_drops_when_full() -> Result<(), Failure> {
    let query = query(1)?;
    let mut authority = Authority::<1>::new(query.server, 50);
    let mut resolver = Resolver::new();
    submit(&mut resolver, query);
    SM::<Datagram<[u8; 512]>>::step(&mut authority, Time(2), &mut resolver);
    let mut other = Resolver::new();
    submit(&mut other, query);
    SM::<Datagram<[u8; 512]>>::step(&mut authority, Time(3), &mut other);
    assert!(outgoing(&mut other).is_err());
    assert!(authority.dropped() > 0);
    answer(&mut authority, None, 0)?;
    SM::<Datagram<[u8; 512]>>::step(&mut resolver, Time(4), &mut authority);
    assert!(matches!(result(&mut resolver), Some(r) if r.result == Err(Failure::Response(5))));
    Ok(())
}

fn payload<B>(packet: &Datagram<B>) -> &Piece<B> {
    let Datagram::Packet { bytes, .. } = packet;
    bytes
}

fn answer<const N: usize>(
    authority: &mut Authority<N>,
    address: Option<Address>,
    ttl: u32,
) -> Result<(), Failure> {
    let AuthorityEvent::Question { question, .. } =
        Source::<AuthorityEvent>::next(authority).ok_or(Failure::Message)?;
    authority.step(
        Time(3),
        &mut FromIter(core::iter::once(AuthorityCommand::Answer {
            question,
            address,
            ttl,
        })),
    );
    Ok(())
}

#[test]
fn pending_questions_expire_and_late_or_duplicate_answers_do_nothing() -> Result<(), Failure> {
    let query = query(1)?;
    let address = Address::V4([203, 0, 113, 7]);
    let mut authority = Authority::<1>::new(query.server, 5);
    let mut resolver = Resolver::new();
    submit(&mut resolver, query);
    SM::<Datagram<[u8; 512]>>::step(&mut authority, Time(2), &mut resolver);
    let AuthorityEvent::Question {
        question: old,
        query: pending,
    } = Source::<AuthorityEvent>::next(&mut authority).ok_or(Failure::Message)?;
    assert!(pending.deadline > Time(2));
    assert!(Source::<AuthorityEvent>::next(&mut authority).is_none());
    authority.step(
        pending.deadline,
        &mut FromIter(core::iter::once(AuthorityCommand::Answer {
            question: old,
            address: Some(address),
            ttl: 60,
        })),
    );
    assert!(Source::<Datagram<[u8; 512]>>::next(&mut authority).is_none());
    let mut resolver = Resolver::new();
    submit(&mut resolver, query);
    SM::<Datagram<[u8; 512]>>::step(&mut authority, pending.deadline, &mut resolver);
    let AuthorityEvent::Question {
        question: fresh, ..
    } = Source::<AuthorityEvent>::next(&mut authority).ok_or(Failure::Message)?;
    assert!(fresh > old);
    for (question, value) in [
        (old, address),
        (fresh, address),
        (fresh, Address::V4([8; 4])),
    ] {
        authority.step(
            pending.deadline,
            &mut FromIter(core::iter::once(AuthorityCommand::Answer {
                question,
                address: Some(value),
                ttl: 60,
            })),
        );
        if question == old {
            assert!(Source::<Datagram<[u8; 512]>>::next(&mut authority).is_none());
        }
    }
    let packet = Source::<Datagram<[u8; 512]>>::next(&mut authority).ok_or(Failure::Message)?;
    assert!(Source::<Datagram<[u8; 512]>>::next(&mut authority).is_none());
    resolver.step(pending.deadline, &mut FromIter(core::iter::once(packet)));
    assert!(matches!(result(&mut resolver), Some(r) if r.result == Ok(address)));
    Ok(())
}

#[test]
fn unanswered_question_does_not_block_other_answers_and_commands_are_drained() -> Result<(), Failure>
{
    let query = query(1)?;
    let mut authority = Authority::<2>::new(query.server, 50);
    for _ in 0..2 {
        let mut resolver = Resolver::new();
        submit(&mut resolver, query);
        SM::<Datagram<[u8; 512]>>::step(&mut authority, Time(2), &mut resolver);
    }
    let AuthorityEvent::Question {
        question: first, ..
    } = Source::<AuthorityEvent>::next(&mut authority).ok_or(Failure::Message)?;
    let AuthorityEvent::Question {
        question: second, ..
    } = Source::<AuthorityEvent>::next(&mut authority).ok_or(Failure::Message)?;
    let mut commands = FromIter(
        [
            AuthorityCommand::Answer {
                question: second,
                address: None,
                ttl: 0,
            },
            AuthorityCommand::Answer {
                question: second,
                address: None,
                ttl: 0,
            },
        ]
        .into_iter(),
    );
    authority.step(Time(3), &mut commands);
    assert!(commands.next().is_none());
    assert!(Source::<Datagram<[u8; 512]>>::next(&mut authority).is_some());
    assert!(Source::<Datagram<[u8; 512]>>::next(&mut authority).is_none());
    authority.step(
        Time(3),
        &mut FromIter(core::iter::once(AuthorityCommand::Answer {
            question: first,
            address: None,
            ttl: 0,
        })),
    );
    assert!(Source::<Datagram<[u8; 512]>>::next(&mut authority).is_some());
    assert!(Source::<Datagram<[u8; 512]>>::next(&mut authority).is_none());
    Ok(())
}

#[test]
fn empty_capacity_exhausted_names_and_clock_overflow_drop_without_reuse() -> Result<(), Failure> {
    let query = query(1)?;
    for mut authority in [
        Authority::<1>::new(query.server, 0),
        Authority::<1>::new(query.server, u64::MAX),
    ] {
        let mut resolver = Resolver::new();
        submit(&mut resolver, query);
        SM::<Datagram<[u8; 512]>>::step(&mut authority, Time(2), &mut resolver);
        assert!(authority.dropped() > 0);
        assert!(Source::<AuthorityEvent>::next(&mut authority).is_none());
    }
    let mut empty = Authority::<0>::new(query.server, 50);
    let mut resolver = Resolver::new();
    submit(&mut resolver, query);
    SM::<Datagram<[u8; 512]>>::step(&mut empty, Time(2), &mut resolver);
    assert!(empty.dropped() > 0);
    let mut authority = Authority::<1>::new(query.server, 50);
    authority.serial = Some(u64::MAX);
    let mut resolver = Resolver::new();
    submit(&mut resolver, query);
    SM::<Datagram<[u8; 512]>>::step(&mut authority, Time(2), &mut resolver);
    answer(&mut authority, None, 0)?;
    assert!(Source::<Datagram<[u8; 512]>>::next(&mut authority).is_some());
    let mut resolver = Resolver::new();
    submit(&mut resolver, query);
    SM::<Datagram<[u8; 512]>>::step(&mut authority, Time(4), &mut resolver);
    assert!(authority.dropped() > 0);
    assert!(Source::<AuthorityEvent>::next(&mut authority).is_none());
    Ok(())
}

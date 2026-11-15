use super::*;
use fictionet_core::FromIter;
use hickory_proto::op::{Message as OtherMessage, MessageType, OpCode, Query as OtherQuery};
use hickory_proto::rr::{Name as OtherName, RData, Record as OtherRecord, RecordType, rdata};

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
    resolver.step(Time(1), &mut FromIter(core::iter::once(query)));
}

fn outgoing(resolver: &mut Resolver) -> Result<Datagram<[u8; 512]>, Failure> {
    Source::<Datagram<[u8; 512]>>::next(resolver).ok_or(Failure::Message)
}

fn result(resolver: &mut Resolver) -> Option<Resolution> {
    Source::<Resolution>::next(resolver)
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
        let records = [Record {
            name: query.name,
            address,
            ttl: 60,
        }];
        let mut authority = Authority::new(query.server, &records);
        let mut resolver = Resolver::new();
        submit(&mut resolver, query);
        authority.step(Time(2), &mut resolver);
        resolver.step(Time(3), &mut authority);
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
        let id_only_accepts = parse(Piece::new(packet.bytes.as_ref()))?.id == query.id;
        assert!(id_only_accepts == (change != 0));
        resolver.step(Time(2), &mut FromIter(core::iter::once(packet)));
        assert!(result(&mut resolver).is_none());
        resolver.step(
            Time(3),
            &mut FromIter(core::iter::once(response(query, address)?)),
        );
        assert!(result(&mut resolver).is_some_and(|r| r.result == Ok(address)));
    }
    Ok(())
}

#[test]
fn deadline_cancels_unsent_work_and_backpressure_preserves_inputs() -> Result<(), Failure> {
    let query = query(1)?;
    let mut resolver = Resolver::new();
    submit(&mut resolver, query);
    let mut queued = FromIter(core::iter::once(query));
    resolver.step(Time(2), &mut queued);
    assert!(queued.next().is_some());
    let mut incoming = FromIter(core::iter::once(response(query, Address::V4([1; 4]))?));
    resolver.step(query.deadline, &mut incoming);
    assert!(incoming.next().is_some());
    assert!(outgoing(&mut resolver).is_err());
    assert!(result(&mut resolver).is_some_and(|r| r.result == Err(Failure::Timeout)));
    assert!(result(&mut resolver).is_none());
    Ok(())
}

#[test]
fn malformed_truncated_and_query_packets_cannot_publish_an_address() -> Result<(), Failure> {
    let query = query(1)?;
    let address = Address::V4([203, 0, 113, 5]);
    let packet = response(query, address)?;
    for cut in 0..packet.bytes.len() {
        let mut resolver = Resolver::new();
        submit(&mut resolver, query);
        let mut bytes = Piece::new(packet.bytes.as_ref());
        bytes.truncate(cut);
        resolver.step(
            Time(2),
            &mut FromIter(core::iter::once(Datagram {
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
        let request =
            OtherMessage::from_vec(packet.bytes.as_ref()).map_err(|_| Failure::Message)?;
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
        let bytes = other.to_vec().map_err(|_| Failure::Message)?;
        resolver.step(
            Time(2),
            &mut FromIter(core::iter::once(Datagram {
                source: query.server,
                destination: query.local,
                bytes: Piece::new(bytes.as_slice()),
            })),
        );
        assert!(result(&mut resolver).is_some_and(|r| r.query == query && r.result == Ok(address)));

        let records = [Record {
            name: query.name,
            address,
            ttl: 60,
        }];
        let mut authority = Authority::new(query.server, &records);
        authority.step(Time(3), &mut FromIter(core::iter::once(packet)));
        let packet = authority.next().ok_or(Failure::Message)?;
        let answer = OtherMessage::from_vec(packet.bytes.as_ref()).map_err(|_| Failure::Message)?;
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
    let name = OtherName::from_ascii("WWW.EXAMPLE.").map_err(|_| Failure::Name)?;
    other.add_query(OtherQuery::query(name, RecordType::A));
    other.add_answer(OtherRecord::from_rdata(
        OtherName::from_ascii("bad.example.").map_err(|_| Failure::Name)?,
        60,
        RData::A(rdata::A([203, 0, 113, 8].into())),
    ));
    let bytes = other.to_vec().map_err(|_| Failure::Message)?;
    let mut resolver = Resolver::new();
    submit(&mut resolver, query);
    resolver.step(
        Time(2),
        &mut FromIter(core::iter::once(Datagram {
            source: query.server,
            destination: query.local,
            bytes: Piece::new(bytes.as_slice()),
        })),
    );
    assert!(result(&mut resolver).is_some_and(|r| r.result == Err(Failure::NoAddress)));
    Ok(())
}

#[test]
fn authority_refuses_unserved_names_and_preserves_output_backpressure() -> Result<(), Failure> {
    let query = query(1)?;
    let mut authority = Authority::new(query.server, &[]);
    let mut resolver = Resolver::new();
    submit(&mut resolver, query);
    authority.step(Time(2), &mut resolver);
    let mut other = Resolver::new();
    submit(&mut other, query);
    authority.step(Time(3), &mut other);
    assert!(outgoing(&mut other).is_ok());
    resolver.step(Time(4), &mut authority);
    assert!(result(&mut resolver).is_some_and(|r| r.result == Err(Failure::Response(5))));
    Ok(())
}

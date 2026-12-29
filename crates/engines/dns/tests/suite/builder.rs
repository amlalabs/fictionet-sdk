//! How a server is made: the settings and limits that are refused, tables of
//! the program, and a copy.

use std::net::Ipv4Addr;

use fictionet_engine_dns::responder::{
    Arenas, Ask, BlockedRow, BuildError, LayoutError, Limits, Memory, Outcome, RecordRow, Server,
    Table, Transport, Zone, ZoneRow, layout,
};
use fictionet_engine_dns::{Class, Data, Name, Record, Soa};
use fictionet_proto_dns::dns_message;

const LIMITS: Limits = Limits {
    zones: 1,
    records: 60,
    blocked: 1,
    octets: 4096,
    reply_records: 60,
};

/// A query for the addresses of `ns.example.`, from a client that takes 4,096
/// octets over UDP.
const QUERY: &[u8] = b"\0\x01\0\0\0\x01\0\0\0\0\0\x01\x02ns\x07example\0\0\x01\0\x01\
    \0\0\x29\x10\0\0\0\0\0\0\0";

/// Adds `example.` with `addresses` addresses of `ns.example.`.
fn fill<M: Memory>(server: &mut Server<M>, addresses: u8) {
    let origin = Name::from_text("example.").unwrap();
    let name_server = Name::from_text("ns.example.").unwrap();
    let zone = Zone {
        origin: &origin,
        class: Class::IN,
        soa: Soa {
            primary: &name_server,
            mailbox: &Name::from_text("admin.example.").unwrap(),
            serial: 1,
            refresh_s: 3600,
            retry_s: 600,
            expire_s: 86400,
            minimum_s: 300,
        },
        soa_ttl_s: 3600,
        name_server: &name_server,
        name_server_ttl_s: 3600,
    };
    let zone = server.add_zone(&zone).unwrap();
    for host in 0..addresses {
        let address = Record {
            owner: &name_server,
            ttl_s: 300,
            data: Data::A(Ipv4Addr::new(192, 0, 2, host)),
        };
        server.add_record(zone, &address).unwrap();
    }
}

/// The length and the TC bit of the reply over UDP.
fn reply<M: Memory>(server: &mut Server<M>) -> (usize, bool) {
    let mut out = [0; 4096];
    match server.answer(Transport::Udp, QUERY, &mut out, Ask::Never) {
        Outcome::Reply { length } => (length, out[2] & 2 != 0),
        other => panic!("no reply: {other:?}"),
    }
}

#[test]
fn a_reply_over_udp_is_as_long_as_the_settings_allow() {
    let make = |payload, most| {
        let mut server = Server::builder(LIMITS)
            .udp_payload_bytes(payload)
            .udp_reply_bytes(most)
            .build()
            .unwrap();
        fill(&mut server, 50);
        reply(&mut server)
    };
    let (whole, cut) = make(4096, 4096);
    assert!(whole > 800 && !cut);
    for (payload, most) in [(512, 4096), (4096, 512)] {
        let (length, cut) = make(payload, most);
        assert!(length <= 512 && cut);
    }
}

#[test]
fn a_setting_or_a_limit_out_of_its_range_is_named() {
    let refused = |builder: fictionet_engine_dns::responder::Builder| builder.build().err();
    let builder = || Server::builder(LIMITS);
    assert_eq!(
        refused(builder().udp_payload_bytes(511)),
        Some(BuildError::UdpPayload {
            bytes: 511,
            least: 512
        })
    );
    assert_eq!(
        refused(builder().udp_reply_bytes(511)),
        Some(BuildError::UdpReply {
            bytes: 511,
            least: 512
        })
    );
    for records in [0, 65_536, usize::MAX] {
        let limits = Limits {
            reply_records: records,
            ..LIMITS
        };
        let error = LayoutError::ReplyRecords {
            records,
            least: 1,
            most: 65_535,
        };
        assert_eq!(layout(&limits), Err(error));
        assert_eq!(
            refused(Server::builder(limits)),
            Some(BuildError::Layout(error))
        );
    }
}

/// Limits past the address space are an answer, not a panic.
#[test]
fn limits_past_the_address_space_are_refused() {
    let limits = Limits {
        octets: usize::MAX,
        ..LIMITS
    };
    let Err(error @ LayoutError::Octets { most, .. }) = layout(&limits) else {
        panic!("{:?}", layout(&limits));
    };
    assert_eq!(
        Server::builder(limits).build().err(),
        Some(BuildError::Layout(error))
    );
    let most = Limits {
        octets: most,
        reply_records: 65_535,
        ..LIMITS
    };
    assert!(layout(&most).is_ok());
    for limits in [
        most,
        Limits {
            zones: usize::MAX,
            ..LIMITS
        },
    ] {
        assert_eq!(
            Server::builder(limits).build().err(),
            Some(BuildError::Allocation)
        );
    }
}

/// Tables of a program's own type.
struct Vectors;

impl Memory for Vectors {
    type Zones = Vec<ZoneRow>;
    type Records = Vec<RecordRow>;
    type Blocked = Vec<BlockedRow>;
    type Octets = Vec<u8>;
    type Stage = Vec<u8>;
    type Sections = Vec<dns_message::Record>;
}

fn vectors() -> Arenas<Vectors> {
    let size = layout(&LIMITS).unwrap();
    Arenas {
        zones: vec![ZoneRow::EMPTY; size.zones],
        records: vec![RecordRow::EMPTY; size.records],
        blocked: vec![BlockedRow::EMPTY; size.blocked],
        octets: vec![0; size.octets],
        stage: vec![0; size.stage],
        sections: vec![dns_message::Record::EMPTY; size.sections],
    }
}

#[test]
fn a_server_works_in_tables_of_the_program() {
    let mut own = Server::builder(LIMITS).build_in(vectors()).unwrap();
    let mut heap = Server::builder(LIMITS).build().unwrap();
    fill(&mut own, 50);
    fill(&mut heap, 50);
    assert_eq!(reply(&mut own), reply(&mut heap));
}

#[test]
fn a_table_of_another_length_is_named() {
    let size = layout(&LIMITS).unwrap();
    type Change = fn(&mut Arenas<Vectors>);
    let shorter: [(Table, usize, Change); 6] = [
        (Table::Zones, size.zones, |a| _ = a.zones.pop()),
        (Table::Records, size.records, |a| _ = a.records.pop()),
        (Table::Blocked, size.blocked, |a| _ = a.blocked.pop()),
        (Table::Octets, size.octets, |a| _ = a.octets.pop()),
        (Table::Stage, size.stage, |a| _ = a.stage.pop()),
        (Table::Sections, size.sections, |a| _ = a.sections.pop()),
    ];
    for (table, needed, shorten) in shorter {
        let mut arenas = vectors();
        shorten(&mut arenas);
        assert_eq!(
            Server::builder(LIMITS).build_in(arenas).err(),
            Some(BuildError::TableLength {
                table,
                length: needed - 1,
                needed
            })
        );
    }
    let mut longer = vectors();
    longer.octets.push(0);
    assert_eq!(
        Server::builder(LIMITS).build_in(longer).err(),
        Some(BuildError::TableLength {
            table: Table::Octets,
            length: size.octets + 1,
            needed: size.octets
        })
    );
}

#[test]
fn a_copy_of_a_server_goes_its_own_way() {
    let mut server = Server::builder(LIMITS).build().unwrap();
    let mut copy = server.clone();
    fill(&mut server, 2);
    assert_eq!((server.zones(), copy.zones()), (1, 0));
    fill(&mut copy, 3);
    assert_eq!((server.records(), copy.records()), (4, 5));
}

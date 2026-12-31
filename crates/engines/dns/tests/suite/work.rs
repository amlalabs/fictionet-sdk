//! How much work one query is: the reads of the server's tables, counted by
//! the memory the server is given.

use std::cell::Cell;
use std::rc::Rc;

use fictionet_engine_dns::responder::{
    Arenas, Ask, BlockedRow, Limits, Memory, Outcome, RecordRow, Server, Transport, Zone, ZoneId,
    ZoneRow, layout,
};
use fictionet_engine_dns::{Class, Data, Name, Record, RecordType, Soa};
use fictionet_proto_dns::dns_message::Record as Row;

/// A table that counts how often it is read.
struct Counted<T> {
    rows: Vec<T>,
    reads: Rc<Cell<u64>>,
}

impl<T> AsRef<[T]> for Counted<T> {
    fn as_ref(&self) -> &[T] {
        self.reads.set(self.reads.get() + 1);
        &self.rows
    }
}

impl<T> AsMut<[T]> for Counted<T> {
    fn as_mut(&mut self) -> &mut [T] {
        &mut self.rows
    }
}

struct CountedTables;

impl Memory for CountedTables {
    type Zones = Vec<ZoneRow>;
    type Records = Counted<RecordRow>;
    type Blocked = Vec<BlockedRow>;
    type Octets = Vec<u8>;
    type Stage = Vec<u8>;
    type Sections = Counted<Row>;
}

const A: u16 = 1;
const NS: u16 = 2;
const MX: u16 = 15;
const SRV: u16 = 33;

/// A server with the zone `t.`, and the count of the reads of its record and
/// section tables.
fn server() -> (Server<CountedTables>, ZoneId, Rc<Cell<u64>>) {
    let limits = Limits {
        zones: 1,
        records: 1000,
        blocked: 0,
        octets: 65536,
        reply_records: 1000,
    };
    let size = layout(&limits).unwrap();
    let counter = Rc::new(Cell::new(0));
    let mut server = Server::builder(limits)
        .build_in(Arenas::<CountedTables> {
            zones: vec![ZoneRow::EMPTY; size.zones],
            records: Counted {
                rows: vec![RecordRow::EMPTY; size.records],
                reads: Rc::clone(&counter),
            },
            blocked: vec![BlockedRow::EMPTY; size.blocked],
            octets: vec![0; size.octets],
            stage: vec![0; size.stage],
            sections: Counted {
                rows: vec![Row::EMPTY; size.sections],
                reads: Rc::clone(&counter),
            },
        })
        .unwrap();
    let [origin, host] = ["t.", "h.t."].map(|text| Name::from_text(text).unwrap());
    let zone = server
        .add_zone(&Zone {
            origin: &origin,
            class: Class::IN,
            soa: Soa {
                primary: &host,
                mailbox: &host,
                serial: 1,
                refresh_s: 3600,
                retry_s: 600,
                expire_s: 86400,
                minimum_s: 300,
            },
            soa_ttl_s: 3600,
            name_server: &host,
            name_server_ttl_s: 3600,
        })
        .unwrap();
    (server, zone, counter)
}

fn add(server: &mut Server<CountedTables>, zone: ZoneId, owner: &Name, kind: u16, octets: &[u8]) {
    let data = Data::Other {
        kind: RecordType(kind),
        octets,
    };
    let record = Record {
        owner,
        ttl_s: 300,
        data,
    };
    server.add_record(zone, &record).unwrap();
}

/// The reads for one query for the records of TYPE `kind` at `name`, and how
/// many records its reply has in the additional section.
fn ask(
    server: &mut Server<CountedTables>,
    counter: &Cell<u64>,
    name: &Name,
    kind: u16,
) -> (u64, u16) {
    let query = [
        &[0, 7, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
        name.wire(),
        &kind.to_be_bytes(),
        &[0, 1],
    ]
    .concat();
    let mut out = vec![0; 65535];
    counter.set(0);
    let outcome = server.answer(Transport::Tcp, &query, &mut out, Ask::Never);
    assert!(matches!(outcome, Outcome::Reply { .. }), "{outcome:?}");
    (counter.get(), u16::from_be_bytes([out[10], out[11]]))
}

/// The reads for one query for the records of TYPE `kind` at `m.t.`, of which
/// there are `count`, all to a host that has `count` addresses.
fn reads(kind: u16, count: u16) -> u64 {
    let (mut server, zone, counter) = server();
    let [many, host] = ["m.t.", "h.t."].map(|text| Name::from_text(text).unwrap());
    for i in 0..count {
        let [high, low] = i.to_be_bytes();
        // An MX record's preference; an SRV record's priority, weight and port.
        let before: &[u8] = if kind == MX {
            &[high, low]
        } else {
            &[high, low, 0, 0, 0, 25]
        };
        add(
            &mut server,
            zone,
            &many,
            kind,
            &[before, host.wire()].concat(),
        );
        add(&mut server, zone, &host, A, &[10, 0, high, low]);
    }
    let (reads, additional) = ask(&mut server, &counter, &many, kind);
    assert_eq!(additional, count, "the reply has every address");
    reads
}

/// The reads for one query for a mail server `h.c.t.`, which has `count`
/// addresses below the zone cut `c.t.`. It is the name server of `count` names
/// below that cut, and not of the cut, so its addresses may not be sent.
fn reads_below_a_cut(count: u16) -> u64 {
    let (mut server, zone, counter) = server();
    let [mail, cut, host, other] =
        ["m.t.", "c.t.", "h.c.t.", "o.c.t."].map(|text| Name::from_text(text).unwrap());
    add(&mut server, zone, &cut, NS, other.wire());
    add(
        &mut server,
        zone,
        &mail,
        MX,
        &[&[0, 1], host.wire()].concat(),
    );
    for i in 0..count {
        let [high, low] = i.to_be_bytes();
        add(&mut server, zone, &host, A, &[10, 0, high, low]);
        let below = Name::from_text(&format!("d{i}.c.t.")).unwrap();
        add(&mut server, zone, &below, NS, host.wire());
    }
    let (reads, additional) = ask(&mut server, &counter, &mail, MX);
    assert_eq!(additional, 0, "the reply has none of the addresses");
    reads
}

/// Records that share a host: twice as many of them, and twice as many
/// addresses, are at most four times the work, and not eight.
#[test]
fn records_that_share_a_host_look_it_up_once() {
    for kind in [MX, SRV] {
        let (once, twice) = (reads(kind, 100), reads(kind, 200));
        assert!(
            twice <= 4 * once + once / 2,
            "TYPE {kind}: {once} reads, then {twice}"
        );
    }
}

/// Whether the addresses of a host below a zone cut may be sent is asked once
/// for the host: twice as many addresses and name server records are at most
/// four times the work, and not eight.
#[test]
fn a_host_below_a_cut_is_judged_once() {
    let (once, twice) = (reads_below_a_cut(100), reads_below_a_cut(200));
    assert!(twice <= 4 * once + once / 2, "{once} reads, then {twice}");
}

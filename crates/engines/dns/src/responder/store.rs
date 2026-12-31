//! The zones, their records and the blocked names: what is added, the
//! rules that keep the data valid as it is added, and the lookups the
//! answer reads.
//!
//! The zone `z` the RFC speaks of (`Zone`, RFC 2181 section 6) is the zone
//! row's origin with its cuts: the owners of its NS records below its
//! origin that are not below another such owner. Its configured data is
//! its record rows.

use super::names::{self, octet};
use super::{BlockedRow, Memory, RecordRow, Refusal, Server, ZoneId, ZoneRow, data};
use crate::zones;
use crate::{Class, Data, Name, Record, Soa};
use fictionet_codec::emit::Emit;
use fictionet_codec::parse::Span;
use fictionet_proto_dns::dns_message::{
    Message as ProtoMessage, Name as ProtoName, Record as ProtoRecord,
};

/// TYPE NS (RFC 1035 section 3.2.2).
pub(crate) const NS: u16 = 2;
/// TYPE CNAME.
pub(crate) const CNAME: u16 = 5;
/// TYPE SOA.
pub(crate) const SOA: u16 = 6;
/// TYPE MX.
pub(crate) const MX: u16 = 15;
/// TYPE A.
pub(crate) const A: u16 = 1;
/// TYPE AAAA (RFC 3596 section 2.1).
pub(crate) const AAAA: u16 = 28;
/// TYPE SRV (RFC 2782).
pub(crate) const SRV: u16 = 33;
/// TYPE DNAME (RFC 6672 section 2.1).
pub(crate) const DNAME: u16 = 39;
/// TYPE DS (RFC 4034 section 5).
pub(crate) const DS: u16 = 43;
/// TYPE NXT (RFC 2535 section 5.2).
const NXT: u16 = 30;

/// Whether a record of TYPE `kind` may be held in a zone. The three
/// Meta-TYPEs are for messages, not zones (RFC 6895 section 3.1: "There
/// are currently three Meta-TYPEs assigned: OPT [RFC6891], TSIG [RFC2845],
/// and TKEY [RFC2930]"), and 251 to 255 are QTYPEs, not TYPEs (RFC 1035
/// section 3.2.3). TYPE 0 is reserved (RFC 6895 section 3.1). Every other
/// TYPE, 256 and up too, is data held as it is given (RFC 3597 section 3:
/// "name servers and resolvers MUST handle RRs of unknown type
/// transparently"). An SOA comes only with its zone.
fn storable(kind: u16) -> bool {
    if (kind == 0) | (kind == 41) | (kind == 249) | (kind == 250) | (kind == SOA) {
        return false;
    }
    (kind < 251) | (kind > 255)
}

/// Whether a zone may have the CLASS: 0 and 65535 are reserved, and 254 and
/// 255 are the QCLASSes NONE and ANY (RFC 6895 section 3.2).
pub(crate) fn data_class(class: u16) -> bool {
    !((class == 0) | (class == 254) | (class == 255) | (class == 65535))
}

/// A record of TYPE `kind` at the origin of zone `inner`, which the zone
/// it is added to delegates: its NS records go in both zones (the cut's
/// RRSet), its DS records in the delegating zone only, which they are
/// authoritative for (RFC 4035 section 3.1.4.1: "the DS RRset for the
/// delegation of "foo.example" is stored in the "example" zone rather than
/// in the "foo.example" zone"). Nothing else is the outer zone's there.
const fn delegation_data(kind: u16, inner: usize) -> Result<Option<usize>, Refusal> {
    if kind == NS {
        return Ok(Some(inner));
    }
    if kind == DS {
        return Ok(None);
    }
    Err(Refusal::Outside)
}

/// Whether TYPE `kind` may be at a CNAME's owner beside it (RFC 2181
/// section 10.1, RFC 4035 section 2.5: SIG, KEY, NXT, RRSIG and NSEC).
pub(crate) fn beside_cname(kind: u16) -> bool {
    (kind == 24) | (kind == 25) | (kind == NXT) | (kind == 46) | (kind == 47)
}

/// Whether the RDATA of TYPE `kind` is one name (RFC 1035 section 3.3: NS,
/// MD, MF, CNAME, MB, MG, MR, PTR), compared without case.
fn one_name(kind: u16) -> bool {
    ((kind >= 2) & (kind <= 5)) | ((kind >= 7) & (kind <= 9)) | (kind == 12)
}

/// Whether two RDATAs of TYPE `kind` are the same data (`RData.canon`):
/// the names of the RFC 1035 formats without case, any other RDATA octet
/// for octet (RFC 3597 section 6). The same data has one length, so octets
/// after the names of one of them make a difference.
pub(crate) fn same_data(
    kind: u16,
    x: &[u8],
    a: usize,
    alen: usize,
    y: &[u8],
    b: usize,
    blen: usize,
) -> bool {
    if alen != blen {
        return false;
    }
    if one_name(kind) {
        return zones::same_name(x, a, y, b);
    }
    if (kind == SOA) | (kind == 14) {
        return same_two_names(kind, x, a, alen, y, b, blen);
    }
    if kind == MX {
        return same_mx(x, a, alen, y, b, blen);
    }
    same_octets(x, a, alen, y, b, blen)
}

/// SOA (two names and five numbers, RFC 1035 section 3.3.13) and MINFO
/// (two names, 3.3.7).
fn same_two_names(
    kind: u16,
    x: &[u8],
    a: usize,
    alen: usize,
    y: &[u8],
    b: usize,
    blen: usize,
) -> bool {
    if !zones::same_name(x, a, y, b) {
        return false;
    }
    let a2 = zones::name_end(x, a);
    let b2 = zones::name_end(y, b);
    if !zones::same_name(x, a2, y, b2) {
        return false;
    }
    if kind == 14 {
        return true;
    }
    let a3 = zones::name_end(x, a2);
    let b3 = zones::name_end(y, b2);
    same_octets(x, a3, alen - (a3 - a), y, b3, blen - (b3 - b))
}

/// MX: a preference and a name (RFC 1035 section 3.3.9).
fn same_mx(x: &[u8], a: usize, alen: usize, y: &[u8], b: usize, blen: usize) -> bool {
    if (alen < 3) | (blen < 3) {
        return same_octets(x, a, alen, y, b, blen);
    }
    if (octet(x, a) != octet(y, b)) | (octet(x, a + 1) != octet(y, b + 1)) {
        return false;
    }
    zones::same_name(x, a + 2, y, b + 2)
}

/// The same octets.
pub(crate) fn same_octets(
    x: &[u8],
    a: usize,
    alen: usize,
    y: &[u8],
    b: usize,
    blen: usize,
) -> bool {
    if alen != blen {
        return false;
    }
    let mut i = 0;
    while i < alen {
        if octet(x, a + i) != octet(y, b + i) {
            return false;
        }
        i += 1;
    }
    true
}

/// The type covered by a SIG or RRSIG (RFC 2181 section 5.3.1, RFC 4034
/// section 3.1.1): its first two RDATA octets; for any other TYPE, 0.
fn covered(kind: u16, x: &[u8], data: usize) -> u16 {
    if (kind == 24) | (kind == 46) {
        return ((octet(x, data) as u16) << 8) | (octet(x, data + 1) as u16);
    }
    0
}

impl<M: Memory> Server<M> {
    /// The octets arena.
    pub(crate) fn octets(&self) -> &[u8] {
        self.arenas.octets.as_ref()
    }

    /// Record row `i`.
    pub(crate) fn record(&self, i: usize) -> RecordRow {
        let rows = self.arenas.records.as_ref();
        if i < rows.len() {
            rows[i]
        } else {
            RecordRow::EMPTY
        }
    }

    /// Zone row `i`.
    pub(crate) fn zone(&self, i: usize) -> ZoneRow {
        let rows = self.arenas.zones.as_ref();
        if i < rows.len() {
            rows[i]
        } else {
            ZoneRow::EMPTY
        }
    }

    /// Whether row `i` is owned by the name at `a` in `x`.
    pub(crate) fn owned_by(&self, i: usize, x: &[u8], a: usize) -> bool {
        let row = self.record(i);
        zones::same_name(self.octets(), row.owner, x, a)
    }

    /// The zone of class `class` whose origin is the closest at or above
    /// the name at `a` in `x`: the zone whose data the name would be.
    pub(crate) fn best_zone(&self, x: &[u8], a: usize, class: u16) -> Option<usize> {
        let mut best = None;
        let mut best_labels = 0;
        let mut i = 0;
        while i < self.zones_len {
            let z = self.zone(i);
            if z.class == class {
                if zones::below(x, a, self.octets(), z.origin) {
                    let labels = zones::labels(self.octets(), z.origin);
                    let better = match best {
                        None => true,
                        Some(_) => labels > best_labels,
                    };
                    if better {
                        best = Some(i);
                        best_labels = labels;
                    }
                }
            }
            i += 1;
        }
        best
    }

    /// The highest NS record of zone `z` whose owner is strictly below the
    /// origin with the name at `a` in `x` at or below it: the zone cut the
    /// name is under (RFC 1034 section 4.3.2 step 3b).
    pub(crate) fn cut_of(&self, z: usize, x: &[u8], a: usize) -> Option<usize> {
        let origin = self.zone(z).origin;
        let mut best = None;
        let mut best_labels = 0;
        let mut i = 0;
        while i < self.records_len {
            let row = self.record(i);
            if (row.zone == z) & (row.kind == NS) {
                let o = self.octets();
                if names::strictly_below(o, row.owner, o, origin) & zones::below(x, a, o, row.owner)
                {
                    let labels = zones::labels(o, row.owner);
                    let better = match best {
                        None => true,
                        Some(_) => labels < best_labels,
                    };
                    if better {
                        best = Some(i);
                        best_labels = labels;
                    }
                }
            }
            i += 1;
        }
        best
    }

    /// Whether zone `z` holds a record owned by the name (the node exists
    /// with data, RFC 1034 section 4.3.2 step 3a).
    pub(crate) fn exists_at(&self, z: usize, x: &[u8], a: usize) -> bool {
        self.first_at(z, x, a, None).is_some()
    }

    /// The first record of zone `z` owned by the name, of TYPE `kind` when
    /// one is given.
    pub(crate) fn first_at(
        &self,
        z: usize,
        x: &[u8],
        a: usize,
        kind: Option<u16>,
    ) -> Option<usize> {
        let mut i = 0;
        while i < self.records_len {
            let row = self.record(i);
            if row.zone == z {
                let kind_ok = match kind {
                    None => true,
                    Some(k) => row.kind == k,
                };
                if kind_ok & self.owned_by(i, x, a) {
                    return Some(i);
                }
            }
            i += 1;
        }
        None
    }

    /// The lowest TYPE above `kind` that a record held has.
    pub(crate) fn next_type(&self, kind: u16) -> Option<u16> {
        let mut next = None;
        let mut i = 0;
        while i < self.records_len {
            let held = self.record(i).kind;
            let closer = match next {
                None => true,
                Some(found) => held < found,
            };
            if (held > kind) & closer {
                next = Some(held);
            }
            i += 1;
        }
        next
    }

    /// `Zone.NameExists`: zone `z` holds a record owned by the name or by a
    /// name below it (an empty non-terminal exists, RFC 4592 section 2.2.2).
    pub(crate) fn name_exists(&self, z: usize, x: &[u8], a: usize) -> bool {
        let mut i = 0;
        while i < self.records_len {
            let row = self.record(i);
            if row.zone == z {
                if zones::below(self.octets(), row.owner, x, a) {
                    return true;
                }
            }
            i += 1;
        }
        false
    }

    /// The DNAME record of zone `z` whose owner the name is strictly below
    /// (RFC 6672 section 3.2 step 3c).
    pub(crate) fn dname_above(&self, z: usize, x: &[u8], a: usize) -> Option<usize> {
        let mut i = 0;
        while i < self.records_len {
            let row = self.record(i);
            if (row.zone == z) & (row.kind == DNAME) {
                if names::strictly_below(x, a, self.octets(), row.owner) {
                    return Some(i);
                }
            }
            i += 1;
        }
        None
    }

    /// Whether the name is a blocked name or below one.
    pub(crate) fn is_blocked(&self, x: &[u8], a: usize) -> bool {
        let rows = self.arenas.blocked.as_ref();
        let mut i = 0;
        while i < self.blocked_len {
            if i < rows.len() {
                let row = rows[i];
                if zones::below(x, a, self.octets(), row.name) {
                    return true;
                }
            }
            i += 1;
        }
        false
    }

    /// Whether a zone of class `class` whose origin is not itself at or
    /// below the name `x` holds a record owned by `x` or a name below it;
    /// NS records, and DS records owned by `x` (a cut's, RFC 4034 section
    /// 5), do not count.
    fn data_below(&self, x: &[u8], class: u16) -> bool {
        let mut i = 0;
        while i < self.records_len {
            let row = self.record(i);
            if row.class == class {
                let o = self.octets();
                let inner = zones::below(o, self.zone(row.zone).origin, x, 0);
                if zones::below(o, row.owner, x, 0) & !inner {
                    let cut_ds = (row.kind == DS) & self.owned_by(i, x, 0);
                    if !((row.kind == NS) | cut_ds) {
                        return true;
                    }
                }
            }
            i += 1;
        }
        false
    }

    /// Appends `x` to the octets arena; where it starts.
    fn append(&mut self, x: &[u8]) -> Result<usize, Refusal> {
        let at = self.octets_len;
        let out = self.arenas.octets.as_mut();
        if !names::copy(x, 0, x.len(), out, at) {
            return Err(Refusal::NoRoom);
        }
        self.octets_len = at + x.len();
        Ok(at)
    }

    /// Appends the first `len` octets of the stage to the octets arena; where
    /// they start.
    fn append_staged(&mut self, len: usize) -> Result<usize, Refusal> {
        let at = self.octets_len;
        let x = &self.arenas.stage.as_ref()[..len];
        let out = self.arenas.octets.as_mut();
        if !names::copy(x, 0, x.len(), out, at) {
            return Err(Refusal::NoRoom);
        }
        self.octets_len = at + x.len();
        Ok(at)
    }

    /// Whether the record at `owner`, `data` in the octets arena with TYPE
    /// `kind` and CLASS `class` is one the encoder writes: its owner and
    /// RDATA meet the reader's rules (RFC 1035 sections 3.1 and 3.3, RFC
    /// 3597, and the RDATA rules of each TYPE the codec knows), and every
    /// name in it is in line. The encoder writes names in line, so it
    /// writes the record back octet for octet exactly when the RDATA holds
    /// no compression pointer; a pointer would name whatever sits at its
    /// offset in the reply the RDATA is later copied into (RFC 3597 section
    /// 4: "Transparently copying the RDATA into a new DNS message would
    /// cause the compression pointers to point at the corresponding
    /// location in the new message").
    fn encodable(
        &mut self,
        owner: usize,
        owner_len: usize,
        kind: u16,
        class: u16,
        data: usize,
        data_len: usize,
    ) -> bool {
        let rec = [ProtoRecord {
            name: ProtoName {
                wire: Span {
                    start: owner,
                    end: owner + owner_len,
                },
            },
            kind,
            class,
            ttl: 0,
            data: Span {
                start: data,
                end: data + data_len,
            },
        }];
        let msg = ProtoMessage {
            id: 0,
            flags: 0x8000,
            questions: &[],
            answers: &rec,
            authorities: &[],
            additionals: &[],
        };
        let bytes = self.arenas.octets.as_ref();
        let out = self.arenas.stage.as_mut();
        let written = match msg.emitter(bytes, &mut self.scratch) {
            Ok(mut writer) => writer.emit(out),
            Err(_) => return false,
        };
        let (length, done) = written;
        let at = 12 + owner_len + 10;
        if !done | (length != at + data_len) {
            return false;
        }
        same_octets(out, at, data_len, bytes, data, data_len)
    }
}

/// A zone to add, with the two records every zone starts with: its SOA and
/// one NS record (RFC 1035 section 4.2.1).
#[derive(Clone, Copy, Debug)]
pub struct Zone<'a> {
    /// The highest name of the zone, which owns both records.
    pub origin: &'a Name,
    pub class: Class,
    pub soa: Soa<'a>,
    pub soa_ttl_s: u32,
    /// The name of a server for the zone. More are added with
    /// [`Server::add_record`].
    pub name_server: &'a Name,
    pub name_server_ttl_s: u32,
}

impl<M: Memory> Server<M> {
    /// Adds a zone with its SOA record and one NS record (RFC 2181 section
    /// 6.1: "the mandatory records in every zone").
    /// Where an outer zone held here delegates the origin, the NS records
    /// of that cut and of the new origin are the same RRSet and are kept in
    /// both. The DS records of that cut stay in the outer zone, which is
    /// authoritative for them (RFC 4035 section 3.1.4.1). The new zone
    /// delegates the zones held here that are directly inside it, with their
    /// apex NS records, so a zone is added before or after its parent. The
    /// NS records an outer zone holds below the origin are the new zone's
    /// (RFC 2181 section 6), and move to it.
    /// Refused when the origin is blocked or already a zone of the class,
    /// when the origin is in an outer zone held here that does not delegate
    /// it, or when an outer zone holds other data at or below the origin
    /// than NS records and that cut's DS records.
    pub fn add_zone(&mut self, zone: &Zone<'_>) -> Result<ZoneId, Refusal> {
        let origin = zone.origin.wire();
        let class = zone.class.0;
        if !data_class(class) | (zone.soa_ttl_s >= 0x8000_0000) {
            return Err(Refusal::Data);
        }
        if self.is_blocked(origin, 0) {
            return Err(Refusal::Blocked);
        }
        let outer = self.zone_place_ok(origin, class)?;
        let rows = 3 + self.cut_rows(origin, class, outer);
        if (self.zones_len >= self.arenas.zones.as_ref().len())
            | (self.records_len + rows > self.arenas.records.as_ref().len())
        {
            return Err(Refusal::NoRoom);
        }
        let mark = self.octets_len;
        let before = self.records_len;
        let z = self.zones_len;
        let made = self.zone_rows(z, origin, class, zone.soa_ttl_s, zone.soa);
        if let Err(why) = made {
            self.octets_len = mark;
            return Err(why);
        }
        self.zones_len = z + 1;
        self.records_len = before + 1;
        self.mirror_cut(z, origin, class, outer);
        if let Some(p) = outer {
            self.move_below(p, z, origin);
        }
        let name_server = Record {
            owner: zone.origin,
            ttl_s: zone.name_server_ttl_s,
            data: Data::Ns(zone.name_server),
        };
        match self.add_record(ZoneId(z), &name_server) {
            Ok(()) => {
                self.mark_cuts(z);
                Ok(ZoneId(z))
            }
            Err(why) => {
                self.zones_len = z;
                self.records_len = before;
                self.octets_len = mark;
                if let Some(p) = outer {
                    self.move_below(z, p, origin);
                }
                Err(why)
            }
        }
    }

    /// Whether the origin of zone `k` is strictly below the name `x` with no
    /// zone of class `class` between them.
    fn directly_inside(&self, k: usize, x: &[u8], class: u16) -> bool {
        let o = self.octets();
        let inner = self.zone(k).origin;
        if !names::strictly_below(o, inner, x, 0) {
            return false;
        }
        let mut i = 0;
        while i < self.zones_len {
            let z = self.zone(i);
            if z.class == class {
                if names::strictly_below(o, z.origin, x, 0)
                    & names::strictly_below(o, inner, o, z.origin)
                {
                    return false;
                }
            }
            i += 1;
        }
        true
    }

    /// Whether a new zone at `x` takes a copy of row `i`: an NS record of
    /// class `class` at `x` (the cut an outer zone has there), or at the
    /// origin of its own zone when that is directly inside the new one (the
    /// cut the new zone has there), unless zone `outer` holds NS records
    /// there, which move to the new zone (`move_below`).
    fn shares_cut(&self, i: usize, x: &[u8], class: u16, outer: Option<usize>) -> bool {
        let row = self.record(i);
        if (row.kind != NS) | (row.class != class) {
            return false;
        }
        if self.owned_by(i, x, 0) {
            return true;
        }
        let o = self.octets();
        if !zones::same_name(o, row.owner, o, self.zone(row.zone).origin) {
            return false;
        }
        if !self.directly_inside(row.zone, x, class) {
            return false;
        }
        match outer {
            None => true,
            Some(p) => self.first_at(p, o, row.owner, Some(NS)).is_none(),
        }
    }

    /// The number of records a new zone at `x` takes a copy of.
    fn cut_rows(&self, x: &[u8], class: u16, outer: Option<usize>) -> usize {
        let mut n = 0;
        let mut i = 0;
        while i < self.records_len {
            if self.shares_cut(i, x, class, outer) {
                n += 1;
            }
            i += 1;
        }
        n
    }

    /// The origin may become a zone of `class`: not one already, not in an
    /// outer zone that does not delegate it, and no data of an outer zone
    /// at or below it but NS records and the delegation's DS records.
    /// Returns the closest outer zone.
    fn zone_place_ok(&self, origin: &[u8], class: u16) -> Result<Option<usize>, Refusal> {
        let outer = self.best_zone(origin, 0, class);
        match outer {
            None => {}
            Some(p) => {
                let o = self.octets();
                if zones::same_name(o, self.zone(p).origin, origin, 0) {
                    return Err(Refusal::Conflict);
                }
                let delegated = match self.cut_of(p, origin, 0) {
                    None => false,
                    Some(_) => true,
                };
                if !delegated {
                    return Err(Refusal::Outside);
                }
            }
        }
        if self.data_below(origin, class) {
            return Err(Refusal::Outside);
        }
        Ok(outer)
    }

    /// Writes zone row `z` and its SOA record row; the caller counts them.
    fn zone_rows(
        &mut self,
        z: usize,
        origin: &[u8],
        class: u16,
        soa_ttl: u32,
        soa: Soa<'_>,
    ) -> Result<(), Refusal> {
        let data_len = data::write_soa(soa, self.arenas.stage.as_mut())?;
        let at = self.append(origin)?;
        let data = self.append_staged(data_len)?;
        if !self.encodable(at, origin.len(), SOA, class, data, data_len) {
            return Err(Refusal::Data);
        }
        let soa_row = self.records_len;
        self.arenas.zones.as_mut()[z] = ZoneRow {
            origin: at,
            origin_len: origin.len(),
            class,
            soa: soa_row,
        };
        self.arenas.records.as_mut()[soa_row] = RecordRow {
            zone: z,
            owner: at,
            owner_len: origin.len(),
            kind: SOA,
            class,
            ttl: soa_ttl,
            data,
            data_len,
            cut: false,
        };
        Ok(())
    }

    /// Copies into the new zone `z` at `origin` the NS records of the cuts
    /// it shares (`shares_cut`), so each RRSet is the same in both zones.
    /// The caller checked the room (`cut_rows`).
    fn mirror_cut(&mut self, z: usize, origin: &[u8], class: u16, outer: Option<usize>) {
        let before = self.records_len;
        let mut i = 0;
        while i < before {
            if self.shares_cut(i, origin, class, outer) {
                let row = self.record(i);
                self.push_row(RecordRow { zone: z, ..row });
            }
            i += 1;
        }
    }

    /// Gives zone `to` the records of zone `from` strictly below the name `x`.
    fn move_below(&mut self, from: usize, to: usize, x: &[u8]) {
        let n = self.records_len;
        let mut i = 0;
        while i < n {
            let row = self.record(i);
            if (row.zone == from) & names::strictly_below(self.octets(), row.owner, x, 0) {
                self.set_row(i, RecordRow { zone: to, ..row });
            }
            i += 1;
        }
    }

    /// Writes record row `i`, which is in use.
    fn set_row(&mut self, i: usize, row: RecordRow) {
        self.arenas.records.as_mut()[i] = row;
    }

    /// Adds one record to zone `zone`, in the zone's class. A record that is
    /// already held (the same owner, TYPE and data, RFC 2181 section 5) is
    /// taken and not added again. An NS record at the origin of an inner zone held
    /// here, or at the origin of a zone an outer zone held here delegates,
    /// is added to both zones. A DS record is held only at a cut of the
    /// zone (RFC 4034 section 5).
    pub fn add_record(&mut self, zone: ZoneId, record: &Record<'_>) -> Result<(), Refusal> {
        let len = data::write_data(record.data, self.arenas.stage.as_mut())?;
        let kind = record.data.kind().0;
        self.add_staged(zone.0, record.owner.wire(), kind, record.ttl_s, len)
    }

    /// Adds the record whose RDATA is the first `len` octets of the stage.
    fn add_staged(
        &mut self,
        zone: usize,
        name: &[u8],
        kind: u16,
        ttl: u32,
        len: usize,
    ) -> Result<(), Refusal> {
        if zone >= self.zones_len {
            return Err(Refusal::Zone);
        }
        let z = self.zone(zone);
        let rdata = &self.arenas.stage.as_ref()[..len];
        let pair = self.cut_partner(zone, name, kind)?;
        self.record_ok(zone, name, kind, ttl, rdata)?;
        self.delegation_ok(zone, name, kind)?;
        if self.held(zone, name, kind, rdata) {
            return Ok(());
        }
        let room = match pair {
            None => 1,
            Some(_) => 2,
        };
        if self.records_len + room > self.arenas.records.as_ref().len() {
            return Err(Refusal::NoRoom);
        }
        let mark = self.octets_len;
        let owner = self.append(name)?;
        let data = match self.append_staged(len) {
            Ok(at) => at,
            Err(why) => {
                self.octets_len = mark;
                return Err(why);
            }
        };
        if !self.encodable(owner, name.len(), kind, z.class, data, len) {
            self.octets_len = mark;
            return Err(Refusal::Data);
        }
        let row = RecordRow {
            zone,
            owner,
            owner_len: name.len(),
            kind,
            class: z.class,
            ttl,
            data,
            data_len: len,
            cut: false,
        };
        self.push_row(row);
        match pair {
            None => {}
            Some(other) => {
                self.push_row(RecordRow { zone: other, ..row });
                self.mark_cut(other, owner);
            }
        }
        self.mark_cut(zone, owner);
        Ok(())
    }

    /// Appends a record row; the caller checked the room.
    fn push_row(&mut self, row: RecordRow) {
        let n = self.records_len;
        let rows = self.arenas.records.as_mut();
        if n < rows.len() {
            rows[n] = row;
            self.records_len = n + 1;
        }
    }

    /// Marks the NS records of zone `z` at a new record's owner, the name at
    /// `owner`, and below it. If the name is a cut of the zone, its NS records
    /// are at a cut, and the ones below it no longer are. If it is not, the
    /// record changed no cut.
    fn mark_cut(&mut self, z: usize, owner: usize) {
        if !self.is_cut(z, self.octets(), owner) {
            return;
        }
        let n = self.records_len;
        let mut i = 0;
        while i < n {
            let row = self.record(i);
            if (row.zone == z) & (row.kind == NS) {
                let o = self.octets();
                if zones::below(o, row.owner, o, owner) {
                    let cut = zones::same_name(o, row.owner, o, owner);
                    self.set_row(i, RecordRow { cut, ..row });
                }
            }
            i += 1;
        }
    }

    /// Marks every NS record of the new zone `z`.
    fn mark_cuts(&mut self, z: usize) {
        let n = self.records_len;
        let mut i = 0;
        while i < n {
            let row = self.record(i);
            if (row.zone == z) & (row.kind == NS) {
                let cut = self.is_cut(z, self.octets(), row.owner);
                self.set_row(i, RecordRow { cut, ..row });
            }
            i += 1;
        }
    }

    /// The checks of one record that need no other zone: an owner at
    /// or below the origin and not blocked, a TYPE a zone holds, a TTL
    /// below 2^31 (RFC 2181 section 8), and the rules of the zone's data. A
    /// record that is held already met the rules on other data at its name.
    fn record_ok(
        &self,
        zone: usize,
        owner: &[u8],
        kind: u16,
        ttl: u32,
        data: &[u8],
    ) -> Result<(), Refusal> {
        if !storable(kind) | (ttl >= 0x8000_0000) {
            return Err(Refusal::Data);
        }
        let z = self.zone(zone);
        if !zones::below(owner, 0, self.octets(), z.origin) {
            return Err(Refusal::Outside);
        }
        if self.is_blocked(owner, 0) {
            return Err(Refusal::Blocked);
        }
        if !self.held(zone, owner, kind, data) {
            self.rules_ok(zone, owner, kind)?;
        }
        self.ttl_ok(z.class, owner, kind, ttl, data)
    }

    /// CNAME exclusivity (RFC 1034 section 3.6.2, RFC 2181 section 10.1),
    /// nothing below a DNAME and one DNAME per owner (RFC 6672 section
    /// 2.4), and one NXT per owner (RFC 2181 section 5.3.2).
    fn rules_ok(&self, zone: usize, x: &[u8], kind: u16) -> Result<(), Refusal> {
        if self.dname_above(zone, x, 0).is_some() {
            return Err(Refusal::Conflict);
        }
        if kind == DNAME {
            if self.first_at(zone, x, 0, Some(DNAME)).is_some() {
                return Err(Refusal::Conflict);
            }
            if self.below_owner(zone, x) {
                return Err(Refusal::Conflict);
            }
        }
        if kind == CNAME {
            if self.other_than_cname(zone, x) {
                return Err(Refusal::Conflict);
            }
            if self.first_at(zone, x, 0, Some(CNAME)).is_some() {
                return Err(Refusal::Conflict);
            }
        } else if !beside_cname(kind) {
            if self.first_at(zone, x, 0, Some(CNAME)).is_some() {
                return Err(Refusal::Conflict);
            }
        }
        if kind == NXT {
            if self.first_at(zone, x, 0, Some(NXT)).is_some() {
                return Err(Refusal::Conflict);
            }
        }
        Ok(())
    }

    /// RFC 4034 section 5: "The DS RR appears only on the upper (parental)
    /// side of a delegation, and is authoritative data in the parent zone".
    /// A DS record of zone `zone` is at one of its cuts, and an NS record
    /// strictly below the zone's origin puts none of its DS records below a
    /// cut. No cut has a DNAME record (`dname_at_cut`).
    fn delegation_ok(&self, zone: usize, x: &[u8], kind: u16) -> Result<(), Refusal> {
        if self.dname_at_cut(zone, x, kind) {
            return Err(Refusal::Conflict);
        }
        if (kind == DS) & !self.is_cut(zone, x, 0) {
            return Err(Refusal::Outside);
        }
        if kind == NS {
            let origin = self.zone(zone).origin;
            if names::strictly_below(x, 0, self.octets(), origin) & self.ds_below(zone, x) {
                return Err(Refusal::Conflict);
            }
        }
        Ok(())
    }

    /// Whether a record of TYPE `kind` at the name `x` puts a DNAME and an NS
    /// record of zone `zone` at one owner below its origin (RFC 6672 section
    /// 2.3: "DNAME RRs MUST NOT appear at the same owner name as an NS RR
    /// unless the owner name is the zone apex").
    fn dname_at_cut(&self, zone: usize, x: &[u8], kind: u16) -> bool {
        let other = if kind == NS {
            DNAME
        } else if kind == DNAME {
            NS
        } else {
            return false;
        };
        let origin = self.zone(zone).origin;
        names::strictly_below(x, 0, self.octets(), origin)
            & self.first_at(zone, x, 0, Some(other)).is_some()
    }

    /// Whether the name at `a` in `x` is a cut of zone `zone`: the highest
    /// NS record of the zone strictly below its origin with the name at or
    /// below its owner is owned by the name (`Zone.cuts`, RFC 2181 section 6).
    pub(crate) fn is_cut(&self, zone: usize, x: &[u8], a: usize) -> bool {
        match self.cut_of(zone, x, a) {
            None => false,
            Some(i) => self.owned_by(i, x, a),
        }
    }

    /// Whether zone `zone` holds a DS record strictly below the name `x`.
    fn ds_below(&self, zone: usize, x: &[u8]) -> bool {
        let mut i = 0;
        while i < self.records_len {
            let row = self.record(i);
            if (row.zone == zone) & (row.kind == DS) {
                if names::strictly_below(self.octets(), row.owner, x, 0) {
                    return true;
                }
            }
            i += 1;
        }
        false
    }

    /// Whether zone `zone` holds data strictly below the name `x`.
    fn below_owner(&self, zone: usize, x: &[u8]) -> bool {
        let mut i = 0;
        while i < self.records_len {
            let row = self.record(i);
            if row.zone == zone {
                if names::strictly_below(self.octets(), row.owner, x, 0) {
                    return true;
                }
            }
            i += 1;
        }
        false
    }

    /// Whether zone `zone` holds, at the name `x`, a record of a TYPE that
    /// may not be beside a CNAME.
    fn other_than_cname(&self, zone: usize, x: &[u8]) -> bool {
        let mut i = 0;
        while i < self.records_len {
            let row = self.record(i);
            if (row.zone == zone) & !beside_cname(row.kind) & (row.kind != CNAME) {
                if self.owned_by(i, x, 0) {
                    return true;
                }
            }
            i += 1;
        }
        false
    }

    /// RFC 2181 section 5.2: every record of the RRSet the new one joins,
    /// in any zone, has its TTL.
    fn ttl_ok(
        &self,
        class: u16,
        owner: &[u8],
        kind: u16,
        ttl: u32,
        data: &[u8],
    ) -> Result<(), Refusal> {
        let cover = covered(kind, data, 0);
        let mut i = 0;
        while i < self.records_len {
            let row = self.record(i);
            if (row.class == class) & (row.kind == kind) & (row.ttl != ttl) {
                let o = self.octets();
                if self.owned_by(i, owner, 0) & (covered(row.kind, o, row.data) == cover) {
                    return Err(Refusal::Ttl);
                }
            }
            i += 1;
        }
        Ok(())
    }

    /// Whether zone `zone` already holds the record.
    fn held(&self, zone: usize, owner: &[u8], kind: u16, data: &[u8]) -> bool {
        let mut i = 0;
        while i < self.records_len {
            let row = self.record(i);
            if (row.zone == zone) & (row.kind == kind) {
                let o = self.octets();
                if self.owned_by(i, owner, 0)
                    & same_data(row.kind, o, row.data, row.data_len, data, 0, data.len())
                {
                    return true;
                }
            }
            i += 1;
        }
        false
    }

    /// Where the owner's data is, for a record of zone `zone`: in no other
    /// zone (`Ok(None)`), or an NS record at a cut whose two sides are both
    /// held here (`Ok(Some(other zone))`). Anything else is in another zone
    /// (RFC 2181 section 6: a name's data is the property of its zone).
    fn cut_partner(&self, zone: usize, owner: &[u8], kind: u16) -> Result<Option<usize>, Refusal> {
        let class = self.zone(zone).class;
        let Some(best) = self.best_zone(owner, 0, class) else {
            return Err(Refusal::Outside);
        };
        let o = self.octets();
        if best != zone {
            let inner_apex = zones::same_name(o, self.zone(best).origin, owner, 0);
            if inner_apex {
                if let Some(outer) = self.delegating(best) {
                    if outer == zone {
                        return delegation_data(kind, best);
                    }
                }
            }
            return Err(Refusal::Outside);
        }
        let apex = zones::same_name(o, self.zone(zone).origin, owner, 0);
        if (kind == NS) & apex {
            return Ok(self.delegating(zone));
        }
        Ok(None)
    }

    /// The outer zone held here that delegates zone `zone`'s origin: it
    /// holds NS records owned by that origin.
    pub(crate) fn delegating(&self, zone: usize) -> Option<usize> {
        let z = self.zone(zone);
        let mut i = 0;
        while i < self.records_len {
            let row = self.record(i);
            if (row.zone != zone) & (row.kind == NS) & (row.class == z.class) {
                let o = self.octets();
                if zones::same_name(o, row.owner, o, z.origin) {
                    return Some(row.zone);
                }
            }
            i += 1;
        }
        None
    }

    /// Blocks `name` and every name below it. One in no zone gets NXDOMAIN.
    /// One in a zone is answered as that zone answers it, so a wildcard, a
    /// DNAME or a zone cut above it still applies (RFC 1034 section 4.3.2,
    /// RFC 4592 section 3.3.1). Every NXDOMAIN for a blocked name carries
    /// the Blocked extended error (RFC 8914 section 4.16) when the query has
    /// OPT. Refused when any zone holds data at or below the name.
    pub fn block(&mut self, name: &Name) -> Result<(), Refusal> {
        let name = name.wire();
        if self.any_data_below(name) {
            return Err(Refusal::Blocked);
        }
        if self.blocked_len >= self.arenas.blocked.as_ref().len() {
            return Err(Refusal::NoRoom);
        }
        let at = self.append(name)?;
        let n = self.blocked_len;
        self.arenas.blocked.as_mut()[n] = BlockedRow {
            name: at,
            len: name.len(),
        };
        self.blocked_len = n + 1;
        Ok(())
    }

    /// Whether any zone, of any class, holds data at or below the name.
    fn any_data_below(&self, x: &[u8]) -> bool {
        let mut i = 0;
        while i < self.records_len {
            let row = self.record(i);
            if zones::below(self.octets(), row.owner, x, 0) {
                return true;
            }
            i += 1;
        }
        false
    }
}

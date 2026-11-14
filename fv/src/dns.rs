//! Fictionet's DNS: the wire codec it reads messages with, the
//! authoritative answer, names and serial numbers, against any message and
//! any zone the input builds.
//!
//! The code under test is `read_message` and `Request::parse` with
//! hickory's codec under them, `dname_substitute`, the zone builder and
//! `zone::answer`, and hickory's `SerialNumber`, which the DNSSEC code
//! compares signature times with. The specification is written here from
//! the RFCs, as the deleted Lean files in `verification/dns/lean` were,
//! and takes nothing from the code:
//!
//! * **Names on the wire** (RFC 1035 sections 3.1, 2.3.4 and 4.1.4, as
//!   `Wire.lean`'s `readName` reads them): a label of at most 63 octets,
//!   a name of at most 255, and a compression pointer only to a prior
//!   occurrence, before the name it is part of, so no chain of pointers
//!   loops or leaves the message (`decode_rejects_forward_pointer`,
//!   `decode_terminates`, `name_valid`). Every message a decoder takes
//!   has the questions the reference reads; every message of valid
//!   questions it takes (`decode_wf`).
//! * **Decode of encode** (`decode_encode`, `decode_reencode`): a message
//!   decoded and written again decodes to itself, and every name the
//!   writer wrote reads back by the rules above.
//! * **The DNAME substitution** (RFC 6672 section 2.2): the labels of the
//!   name above the owner, then the target, and nothing past 255 octets.
//! * **Serial numbers** (RFC 1982 section 3, `Dnssec.lean`'s
//!   `serialLt`): the order and addition with SERIAL_BITS 32.
//! * **Zones** (RFC 1034 section 4.2.1, RFC 2181 sections 10.1 and 10.3,
//!   RFC 9471 section 3.1, `Zone.lean`): a zone is built exactly when its
//!   data keeps the rules, a CNAME alone at its owner, nothing but glue at
//!   or below a cut and no cut below another, in-domain glue for every
//!   delegation, and no NS or MX target that is an alias.
//! * **The answer** (RFC 1034 section 4.3.2, with RFC 4592 for wildcards,
//!   RFC 2308 for negative answers, RFC 6604 for the RCODE after a chain,
//!   RFC 1035 sections 3.3 and 4.1.1 for the additional section and the
//!   header, and RFC 9471 section 3 for glue; `Zone.lean`'s `answer`):
//!   after every change to the zone, every question about every name of
//!   the input's name space is answered by the code and by the reference
//!   below, and the two must agree: exact match, CNAME chasing inside the
//!   zone with loops refused, referrals at cuts with their glue,
//!   wildcards at the closest encloser, NXDOMAIN and NODATA with the SOA
//!   at min(SOA TTL, MINIMUM), and REFUSED outside the zone.
//!
//! The zone's names are the apex `z.`, every name of one or two labels
//! from `a`, `b` and `*` below it, and `o.` and `a.o.` outside it. The
//! resolver's bailiwick rule is not stated here; see the report.

use std::collections::{BTreeMap, BTreeSet};

use fictionet::stdlib::network::Transport;
use fictionet::stdlib::protocols::dns::op::Message;
use fictionet::stdlib::protocols::dns::rr::rdata::{A, CNAME, MX, NS, SOA, TXT};
use fictionet::stdlib::protocols::dns::rr::{
    Name, RData, Record, RecordSet, RecordType, SerialNumber,
};
use fictionet::stdlib::protocols::dns::{Parsed, Request, dname_substitute, read_message};
use fictionet::stdlib::services::dns::zone::{Answered, AnyResponse, Zone, answer};

use crate::input::Input;
use crate::seed::Seed;
use crate::spec::{Spec, Why};

/// A name as its labels, from the leftmost; the root has none.
pub type Labels = Vec<Vec<u8>>;

/// RFC 1035 section 4.1.4 and the limits of section 2.3.4, as
/// `Wire.lean` writes them.
pub mod wire {
    use super::Labels;

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum Err {
        /// Past the end of the message, or of what a pointer may reach.
        Bounds,
        /// A pointer to the name it is in, or after it.
        Forward,
        /// A length octet starting 01 or 10, "reserved for future use".
        LabelType,
        /// A name over 255 octets.
        BadName,
        /// The message ends inside its header or a question.
        Short,
    }

    /// The octets a name takes on the wire, uncompressed: each label and
    /// its length octet, and the root's zero.
    pub fn wire_len(labels: &Labels) -> usize {
        labels.iter().map(|l| l.len() + 1).sum::<usize>() + 1
    }

    /// `Wire.lean`'s `name`: reads the name at `pos` of `msg`, staying
    /// before `lim`, and the position after it. A pointer "to a prior
    /// occurance of the same name" must point before the start of the
    /// labels it is read in (`seg`), and what it points to is read before
    /// that start.
    pub fn name(msg: &[u8], lim: usize, pos: usize) -> Result<(Labels, usize), Err> {
        let (mut lim, mut seg, mut pos) = (lim, pos, pos);
        let mut labels = Labels::new();
        let mut end = None;
        // Each turn reads a label forward of the last, or follows a
        // pointer to before the last segment: `Wire.lean`'s `fuel`.
        for _ in 0..msg.len() * msg.len() + msg.len() + 256 {
            if lim <= pos {
                return Err(Err::Bounds);
            }
            let Some(&b) = msg.get(pos) else {
                return Err(Err::Bounds);
            };
            let b = usize::from(b);
            if b == 0 {
                let end = end.unwrap_or(pos + 1);
                if wire_len(&labels) > 255 {
                    return Err(Err::BadName);
                }
                return Ok((labels, end));
            } else if b < 64 {
                if pos + 1 + b > lim {
                    return Err(Err::Bounds);
                }
                labels.push(msg[pos + 1..pos + 1 + b].to_vec());
                pos += 1 + b;
            } else if b >= 192 {
                let Some(&c) = msg.get(pos + 1) else {
                    return Err(Err::Bounds);
                };
                let to = (b - 192) * 256 + usize::from(c);
                if to >= seg {
                    return Err(Err::Forward);
                }
                end.get_or_insert(pos + 2);
                lim = seg;
                seg = to;
                pos = to;
            } else {
                return Err(Err::LabelType);
            }
        }
        unreachable!("readName_fuel: the fuel suffices")
    }

    /// The header's question count and each question: its name, QTYPE
    /// and QCLASS (RFC 1035 sections 4.1.1 and 4.1.2).
    pub fn questions(msg: &[u8]) -> Result<Vec<(Labels, u16, u16)>, Err> {
        if msg.len() < 12 {
            return Err(Err::Short);
        }
        let count = u16::from_be_bytes([msg[4], msg[5]]);
        let mut at = 12;
        let mut out = Vec::new();
        for _ in 0..count {
            let (labels, end) = name(msg, msg.len(), at)?;
            let Some(rest) = msg.get(end..end + 4) else {
                return Err(Err::Short);
            };
            out.push((
                labels,
                u16::from_be_bytes([rest[0], rest[1]]),
                u16::from_be_bytes([rest[2], rest[3]]),
            ));
            at = end + 4;
        }
        Ok(out)
    }
}

/// RFC 1982 section 3 with SERIAL_BITS 32.
pub mod serial {
    use std::cmp::Ordering;

    const HALF: u64 = 1 << 31;

    /// Section 3.2: i1 < i2 when i2 is ahead by less than 2^31, either way
    /// round the wrap; numbers 2^31 apart have no order.
    pub fn cmp(i1: u32, i2: u32) -> Option<Ordering> {
        let (a, b) = (u64::from(i1), u64::from(i2));
        if a == b {
            Some(Ordering::Equal)
        } else if (a < b && b - a < HALF) || (a > b && a - b > HALF) {
            Some(Ordering::Less)
        } else if (a < b && b - a > HALF) || (a > b && a - b < HALF) {
            Some(Ordering::Greater)
        } else {
            None
        }
    }

    /// Section 3.1: s' = (s + n) modulo 2^32, for n up to 2^31 - 1.
    pub fn add(s: u32, n: u32) -> Option<u32> {
        (u64::from(n) < HALF).then(|| ((u64::from(s) + u64::from(n)) % (1 << 32)) as u32)
    }
}

// ---------------------------------------------------------------------------
// Zones and the answer

/// The names the input speaks of: the apex, every name of one or two
/// labels from `a`, `b` and `*` below it, and two names outside it.
fn universe() -> Vec<Labels> {
    let l: [&[u8]; 3] = [b"a", b"b", b"*"];
    let z = b"z".to_vec();
    let mut names = vec![vec![z.clone()]];
    for x in l {
        names.push(vec![x.to_vec(), z.clone()]);
    }
    for y in l {
        for x in l {
            names.push(vec![x.to_vec(), y.to_vec(), z.clone()]);
        }
    }
    names.push(vec![b"o".to_vec()]);
    names.push(vec![b"a".to_vec(), b"o".to_vec()]);
    names
}

/// The in-zone names, as indices into [`universe`].
const IN_ZONE: usize = 13;
/// Names with no `*` label, which may own NS.
const PLAIN: [u8; 7] = [0, 1, 2, 4, 5, 7, 8];
/// The outside name the apex's NS names.
const OUTSIDE: u8 = 13;
const TTL: u32 = 300;

/// Record data, as the reference writes it.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Data {
    A([u8; 4]),
    Cname(Labels),
    Ns(Labels),
    Mx(u16, Labels),
    Txt(Vec<u8>),
    Soa {
        mname: Labels,
        rname: Labels,
        serial: u32,
        minimum: u32,
    },
    /// Anything else the code puts in a reply, by its type.
    Other(u16),
}

impl Data {
    fn rtype(&self) -> u16 {
        match self {
            Data::A(_) => 1,
            Data::Ns(_) => 2,
            Data::Cname(_) => 5,
            Data::Soa { .. } => 6,
            Data::Mx(..) => 15,
            Data::Txt(_) => 16,
            Data::Other(_) => 0,
        }
    }
    /// The name whose addresses RFC 1035 section 3.3 has the additional
    /// section carry: an NS's NSDNAME (3.3.11) and an MX's EXCHANGE
    /// (3.3.9). CNAME, SOA, TXT and A cause none.
    fn target(&self) -> Option<&Labels> {
        match self {
            Data::Ns(t) | Data::Mx(_, t) => Some(t),
            _ => None,
        }
    }
}

/// One record of a reply: owner, TTL and data.
pub type Rec = (Labels, u32, Data);

/// What the input adds: a record of `kind` at `owner`, naming `target`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Rr {
    A(u8),
    Cname(u8),
    Ns(u8),
    Mx(u8, u8),
    Txt(u8),
}

/// The reference zone: its records by owner, and the SOA's TTL and
/// MINIMUM.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct RefZone {
    records: BTreeSet<(u8, Rr)>,
    soa_ttl: u32,
    minimum: u32,
}

fn below_or_at(name: &Labels, of: &Labels) -> bool {
    name.len() >= of.len() && name[name.len() - of.len()..] == of[..]
}

fn parent(name: &Labels) -> Labels {
    name[1..].to_vec()
}

/// What the reference answers.
#[derive(Clone, Debug, Default)]
struct RefAnswer {
    rcode: u16,
    /// `None` where the RFCs leave AA open.
    aa: Option<bool>,
    answer: BTreeSet<Rec>,
    /// For SERVFAIL after a loop, the answer may hold any part of the
    /// chain.
    answer_subset: bool,
    authority_required: BTreeSet<Rec>,
    authority_allowed: BTreeSet<Rec>,
    additional_required: BTreeSet<Rec>,
    additional_allowed: BTreeSet<Rec>,
}

impl RefZone {
    fn new() -> RefZone {
        RefZone {
            records: [(0, Rr::Ns(OUTSIDE))].into_iter().collect(),
            soa_ttl: 3600,
            minimum: 60,
        }
    }

    fn data(&self, u: &[Labels], rr: &Rr) -> Data {
        match *rr {
            Rr::A(x) => Data::A([10, 0, 0, x]),
            Rr::Cname(t) => Data::Cname(u[usize::from(t)].clone()),
            Rr::Ns(t) => Data::Ns(u[usize::from(t)].clone()),
            Rr::Mx(p, t) => Data::Mx(u16::from(p), u[usize::from(t)].clone()),
            Rr::Txt(x) => Data::Txt(vec![b't', b'0' + x]),
        }
    }

    fn soa(&self) -> Data {
        Data::Soa {
            mname: vec![b"o".to_vec()],
            rname: vec![b"h".to_vec(), b"o".to_vec()],
            serial: 1,
            minimum: self.minimum,
        }
    }

    /// Every record, the SOA among them, by owner.
    fn by_owner(&self, u: &[Labels]) -> BTreeMap<Labels, BTreeSet<Data>> {
        let mut map: BTreeMap<Labels, BTreeSet<Data>> = BTreeMap::new();
        map.entry(u[0].clone()).or_default().insert(self.soa());
        for (owner, rr) in &self.records {
            map.entry(u[usize::from(*owner)].clone())
                .or_default()
                .insert(self.data(u, rr));
        }
        map
    }

    /// Whether the zone keeps the rules of RFC 1034 section 4.2.1, RFC
    /// 2181 sections 10.1 and 10.3, and RFC 9471 section 3.1.
    fn valid(&self, u: &[Labels]) -> bool {
        let apex = &u[0];
        let map = self.by_owner(u);
        // Every owner at or below the apex (RFC 1034 section 4.2).
        if map.keys().any(|o| !below_or_at(o, apex)) {
            return false;
        }
        let cuts: Vec<&Labels> = map
            .iter()
            .filter(|(o, d)| *o != apex && d.iter().any(|d| matches!(d, Data::Ns(_))))
            .map(|(o, _)| o)
            .collect();
        for (owner, data) in &map {
            for cut in &cuts {
                if !below_or_at(owner, cut) {
                    continue;
                }
                // Below a cut the parent holds only glue, and at the cut
                // its NS RRset (RFC 1034 section 4.2.1); a cut below
                // another is data below it.
                for d in data {
                    let glue = matches!(d, Data::A(_));
                    let ns_here = owner == *cut && matches!(d, Data::Ns(_));
                    if !glue && !ns_here {
                        return false;
                    }
                }
            }
            // A CNAME is alone at its owner, and one (RFC 1034 section
            // 3.6.2, RFC 2181 section 10.1).
            let cnames = data.iter().filter(|d| matches!(d, Data::Cname(_))).count();
            if cnames > 0 && data.len() > 1 {
                return false;
            }
        }
        // In-domain glue for every delegation (RFC 9471 section 3.1).
        for cut in &cuts {
            for d in &map[*cut] {
                if let Data::Ns(t) = d
                    && below_or_at(t, cut)
                    && !map
                        .get(t)
                        .is_some_and(|ds| ds.iter().any(|d| matches!(d, Data::A(_))))
                {
                    return false;
                }
            }
        }
        // No NS or MX names an alias (RFC 2181 section 10.3).
        for data in map.values() {
            for d in data {
                if let Some(t) = d.target()
                    && map
                        .get(t)
                        .is_some_and(|ds| ds.iter().any(|d| matches!(d, Data::Cname(_))))
                {
                    return false;
                }
            }
        }
        true
    }

    /// RFC 1034 section 4.3.2 for `qname` and `qtype`.
    fn answer(&self, u: &[Labels], qname: &Labels, qtype: u16) -> RefAnswer {
        let apex = &u[0];
        let map = self.by_owner(u);
        let rec = |owner: &Labels, d: &Data| -> Rec {
            let ttl = if matches!(d, Data::Soa { .. }) {
                self.soa_ttl
            } else {
                TTL
            };
            (owner.clone(), ttl, d.clone())
        };
        // RFC 2308 section 3: the SOA of a negative answer has the TTL
        // min(SOA TTL, MINIMUM).
        let negative_soa: Rec = (apex.clone(), self.soa_ttl.min(self.minimum), self.soa());
        let apex_ns: BTreeSet<Rec> = map[apex]
            .iter()
            .filter(|d| matches!(d, Data::Ns(_)))
            .map(|d| rec(apex, d))
            .collect();
        // The address records the zone holds for `t`, its own or glue.
        let addresses = |t: &Labels| -> BTreeSet<Rec> {
            map.get(t)
                .into_iter()
                .flatten()
                .filter(|d| matches!(d, Data::A(_)))
                .map(|d| rec(t, d))
                .collect()
        };
        // A name exists when it owns records or has a name below it that
        // does (RFC 4592 section 2.2.2).
        let exists = |n: &Labels| map.keys().any(|o| below_or_at(o, n));
        let is_cut = |n: &Labels| {
            n != apex
                && map
                    .get(n)
                    .is_some_and(|d| d.iter().any(|d| matches!(d, Data::Ns(_))))
        };

        let mut out = RefAnswer::default();
        if !below_or_at(qname, apex) {
            // No zone of this server holds QNAME: refused (RFC 1035
            // section 4.1.1, RCODE 5).
            out.rcode = 5;
            out.aa = Some(false);
            return out;
        }
        let mut chain: BTreeSet<Rec> = BTreeSet::new();
        let mut seen: Vec<Labels> = Vec::new();
        let mut name = qname.clone();
        loop {
            // Step 3: match down, label by label, from the apex.
            let mut at_cut = None;
            let mut absent = None;
            for k in (0..name.len() - apex.len()).rev() {
                let a = name[k..].to_vec();
                if !exists(&a) {
                    absent = Some(parent(&a));
                    break;
                }
                if is_cut(&a) {
                    at_cut = Some(a);
                    break;
                }
            }
            // The RRsets matched: at the name, or, with no name there, at
            // the wildcard of the closest encloser (RFC 4592 section 3.3).
            let matched: Option<&BTreeSet<Data>> = match (&at_cut, &absent) {
                (Some(_), _) => None,
                (None, Some(encloser)) => {
                    let mut wild = vec![b"*".to_vec()];
                    wild.extend(encloser.iter().cloned());
                    if !exists(&wild) {
                        // Step 3c: NXDOMAIN with the SOA (RFC 2308 section
                        // 2.1), for the last name of a chain too (RFC 6604
                        // section 2).
                        out.rcode = 3;
                        out.aa = Some(true);
                        out.answer = chain;
                        out.authority_required.insert(negative_soa.clone());
                        out.authority_allowed = apex_ns;
                        out.authority_allowed.insert(negative_soa);
                        return out;
                    }
                    if is_cut(&wild) {
                        at_cut = Some(wild);
                        None
                    } else {
                        Some(map.get(&wild).unwrap_or(&EMPTY))
                    }
                }
                (None, None) => Some(map.get(&name).unwrap_or(&EMPTY)),
            };
            if let Some(cut) = at_cut {
                // Step 3b: a referral, the NS RRset in the authority
                // section, and the in-domain glue, which RFC 9471 section 3
                // requires; other addresses may follow.
                out.rcode = 0;
                // RFC 1035 section 4.1.1: AA is for the name that matches
                // QNAME, or the first owner of the answer section.
                out.aa = Some(!chain.is_empty());
                out.answer = chain;
                for d in &map[&cut] {
                    if let Data::Ns(t) = d {
                        out.authority_required.insert(rec(&cut, d));
                        let a = addresses(t);
                        if below_or_at(t, &cut) {
                            out.additional_required.extend(a.iter().cloned());
                        }
                        out.additional_allowed.extend(a);
                    }
                }
                out.authority_allowed = out.authority_required.clone();
                return out;
            }
            let sets = matched.expect("matched or referred");
            let cname = sets.iter().find_map(|d| match d {
                Data::Cname(t) => Some(t.clone()),
                _ => None,
            });
            let matching: Vec<&Data> = sets.iter().filter(|d| d.rtype() == qtype).collect();
            match cname {
                Some(target) if qtype != 5 => {
                    // Step 3a: the CNAME, and QNAME becomes its target.
                    chain.insert(rec(&name, &Data::Cname(target.clone())));
                    if target == name || seen.contains(&target) {
                        // A loop is an error (RFC 1034 section 3.6.2).
                        out.rcode = 2;
                        out.aa = None;
                        out.answer = chain;
                        out.answer_subset = true;
                        return out;
                    }
                    if !below_or_at(&target, apex) {
                        // The chain leaves the zone: the answer so far.
                        out.rcode = 0;
                        out.aa = Some(true);
                        out.answer = chain;
                        return out;
                    }
                    seen.push(std::mem::replace(&mut name, target));
                }
                _ => {
                    out.rcode = 0;
                    out.aa = Some(true);
                    if matching.is_empty() {
                        // NODATA (RFC 2308 section 2.2).
                        out.authority_required.insert(negative_soa.clone());
                        out.authority_allowed = apex_ns.clone();
                        out.authority_allowed.insert(negative_soa);
                    } else {
                        out.authority_allowed = apex_ns.clone();
                        for d in matching {
                            // Owned by the name asked, a wildcard's too.
                            chain.insert(rec(&name, d));
                            if let Some(t) = d.target() {
                                out.additional_allowed.extend(addresses(t));
                            }
                        }
                    }
                    out.answer = chain;
                    return out;
                }
            }
        }
    }
}

static EMPTY: BTreeSet<Data> = BTreeSet::new();

fn to_name(labels: &Labels) -> Name {
    let mut n = Name::from_labels(labels.iter().map(|l| l.as_slice())).expect("a short name");
    n.set_fqdn(true);
    n
}

fn labels_of(name: &Name) -> Labels {
    name.iter().map(|l| l.to_ascii_lowercase()).collect()
}

/// The code's reply records, as the reference writes them.
fn records(rs: &[Record]) -> BTreeSet<Rec> {
    rs.iter()
        .map(|r| {
            let data = match &r.data {
                RData::A(a) => Data::A(a.0.octets()),
                RData::CNAME(c) => Data::Cname(labels_of(&c.0)),
                RData::NS(n) => Data::Ns(labels_of(&n.0)),
                RData::MX(m) => Data::Mx(m.preference, labels_of(&m.exchange)),
                RData::TXT(t) => {
                    Data::Txt(t.txt_data.iter().flat_map(|s| s.iter().copied()).collect())
                }
                RData::SOA(s) => Data::Soa {
                    mname: labels_of(&s.mname),
                    rname: labels_of(&s.rname),
                    serial: s.serial,
                    minimum: s.minimum,
                },
                other => Data::Other(u16::from(other.record_type())),
            };
            (labels_of(&r.name), r.ttl, data)
        })
        .collect()
}

/// The code's zone of the reference's records.
fn build(z: &RefZone, u: &[Labels]) -> Result<Zone, ()> {
    let soa = SOA::new(
        to_name(&vec![b"o".to_vec()]),
        to_name(&vec![b"h".to_vec(), b"o".to_vec()]),
        1,
        7200,
        3600,
        1_209_600,
        z.minimum,
    );
    let mut builder = Zone::builder(to_name(&u[0]), soa, z.soa_ttl);
    // One RRset per record: the builder merges them by owner and type.
    for (owner, rr) in &z.records {
        let name = to_name(&u[usize::from(*owner)]);
        let (rtype, rdata) = match *rr {
            Rr::A(x) => (RecordType::A, RData::A(A::new(10, 0, 0, x))),
            Rr::Cname(t) => (
                RecordType::CNAME,
                RData::CNAME(CNAME(to_name(&u[usize::from(t)]))),
            ),
            Rr::Ns(t) => (RecordType::NS, RData::NS(NS(to_name(&u[usize::from(t)])))),
            Rr::Mx(p, t) => (
                RecordType::MX,
                RData::MX(MX::new(u16::from(p), to_name(&u[usize::from(t)]))),
            ),
            Rr::Txt(x) => (
                RecordType::TXT,
                RData::TXT(TXT::from_bytes(vec![&[b't', b'0' + x][..]])),
            ),
        };
        let mut set = RecordSet::with_ttl(name.clone(), rtype, TTL);
        set.set_records(vec![Record::from_rdata(name, TTL, rdata)]);
        builder = builder.rrset(set);
    }
    builder.build().map_err(|_| ())
}

/// A query for `qname` and `qtype`, written by RFC 1035 section 4.1.
fn query(qname: &Labels, qtype: u16) -> Vec<u8> {
    let mut q = vec![0xbe, 0xef, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0];
    for l in qname {
        q.push(l.len() as u8);
        q.extend_from_slice(l);
    }
    q.push(0);
    q.extend_from_slice(&qtype.to_be_bytes());
    q.extend_from_slice(&1u16.to_be_bytes());
    q
}

const QTYPES: [u16; 6] = [1, 2, 5, 15, 6, 16];

/// Compares the code's answer to every question of the name space with
/// the reference's.
fn compare_answers(z: &RefZone, zone: &Zone, u: &[Labels]) -> Result<(), Why> {
    for qname in u {
        for qtype in QTYPES {
            let bytes = query(qname, qtype);
            let parsed = Request::parse(&bytes, Transport::Udp);
            ensure!(
                matches!(parsed, Parsed::Request(_)),
                "a query the RFC allows was not taken: {qname:?} {qtype}"
            );
            let Parsed::Request(req) = parsed else {
                return Ok(());
            };
            let answered = answer(zone, &req, AnyResponse::All);
            ensure!(
                matches!(answered, Answered::Response(_)),
                "a complete zone did not know a fact: {qname:?} {qtype}"
            );
            let Answered::Response(resp) = answered else {
                return Ok(());
            };
            let m = &resp.message;
            let want = z.answer(u, qname, qtype);
            let got_answer = records(&m.answers);
            let got_authority = records(&m.authorities);
            let got_additional = records(&m.additionals);
            // RFC 1035 section 4.1.1: the ID and the question come back.
            ensure!(
                m.metadata.id == 0xbeef && m.queries == [req.question.clone()],
                "a reply with an ID or question other than the query's: {qname:?} {qtype}"
            );
            // RFC 1034 section 4.3.2 and the RFCs after it: the RCODE of
            // an exact match, a referral, a loop, NXDOMAIN, and REFUSED.
            // mutant: src/stdlib/services/dns/zone/answer.rs:chase `..Found::new(ResponseCode::ServFail, true)` -> `..Found::new(ResponseCode::NoError, true)`
            // input: seed-1
            // mutant: src/stdlib/services/dns/zone/answer.rs:step `Loc::Outside => Ok(Out::Done(Found::new(ResponseCode::Refused, false))),` -> `Loc::Outside => Ok(Out::Done(Found::new(ResponseCode::NXDomain, false))),`
            // input: seed-1
            // mutant: src/stdlib/services/dns/zone/answer.rs:step `let wild = wildcard(&encloser);` -> `let wild = encloser.clone();`
            // input: seed-1
            // mutant: src/stdlib/services/dns/zone/answer.rs:step `..Found::new(ResponseCode::NXDomain, true)` -> `..Found::new(ResponseCode::NoError, true)`
            // input: seed-1
            ensure!(
                u16::from(m.metadata.response_code) == want.rcode,
                "an RCODE other than the RFC's: {qname:?} type {qtype} in {:?}, code {:?}, rfc {want:?}",
                z.records,
                m.metadata.response_code
            );
            // RFC 1035 section 4.1.1: AA for the name that matches QNAME
            // or the first owner in the answer; clear in a referral.
            // mutant: src/stdlib/services/dns/zone/answer.rs:chase `found.aa |= !answer.is_empty();` -> `found.aa |= false;`
            // input: seed-1
            // mutant: src/stdlib/services/dns/zone/answer.rs:referral `..Found::new(ResponseCode::NoError, false)` -> `..Found::new(ResponseCode::NoError, true)`
            // input: seed-1
            ensure!(
                want.aa.is_none_or(|aa| aa == m.metadata.authoritative),
                "an AA bit other than the RFC's: {qname:?} type {qtype} in {:?}, rfc {want:?}",
                z.records
            );
            let answer_ok = if want.answer_subset {
                got_answer.is_subset(&want.answer)
            } else {
                got_answer == want.answer
            };
            // mutant: src/stdlib/services/dns/zone/answer.rs:exact `let mut found = positive(vec![owned(set, &owner)], proof);` -> `let mut found = positive(vec![RecordSet::clone(set)], proof);`
            // input: seed-1
            ensure!(
                answer_ok,
                "an answer section other than the RFC's: {qname:?} type {qtype} in {:?}, code {got_answer:?}, rfc {want:?}",
                z.records
            );
            // RFC 2308 sections 2 and 3: a negative answer's SOA, at
            // min(SOA TTL, MINIMUM).
            // mutant: src/stdlib/services/dns/zone/cover.rs:negative_ttl `minimum.map_or(soa.ttl(), |minimum| soa.ttl().min(minimum))` -> `soa.ttl()`
            // input: seed-1
            ensure!(
                want.authority_required.is_subset(&got_authority)
                    && got_authority.is_subset(&want.authority_allowed),
                "an authority section other than the RFC's: {qname:?} type {qtype} in {:?}, code {got_authority:?}, rfc {want:?}",
                z.records
            );
            // RFC 9471 section 3: a referral carries its in-domain glue;
            // RFC 1035 section 3.3: only addresses of NS and MX targets.
            // mutant: src/stdlib/services/dns/zone/answer.rs:referral `is_address(set) && targets.contains(&owner) && cut.zone_of(&owner)` -> `is_address(set) && targets.contains(&owner) && !cut.zone_of(&owner)`
            // input: seed-1
            ensure!(
                want.additional_required.is_subset(&got_additional)
                    && got_additional.is_subset(&want.additional_allowed),
                "an additional section other than the RFC's: {qname:?} type {qtype} in {:?}, code {got_additional:?}, rfc {want:?}",
                z.records
            );
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Messages on the wire

/// One piece of a question's name, as the input writes it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Tok {
    /// A length octet of `len` (64 and 65 are reserved label types) and
    /// that many octets of `byte`.
    Label(u8, u8),
    /// A compression pointer to `offset`.
    Ptr(u16),
    /// One octet as it is.
    Raw(u8),
}

/// A message the input writes: a header with `id` and `flags` (opcode
/// QUERY), its questions, and, when `counts` is set, those three counts
/// and `tail` after the questions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Msg {
    id: u16,
    flags: u16,
    questions: Vec<(Vec<Tok>, u16, u16)>,
    counts: [u16; 3],
    tail: Vec<u8>,
}

impl Msg {
    fn bytes(&self) -> Vec<u8> {
        let mut b = Vec::new();
        b.extend_from_slice(&self.id.to_be_bytes());
        b.extend_from_slice(&(self.flags & !0x7800).to_be_bytes());
        b.extend_from_slice(&(self.questions.len() as u16).to_be_bytes());
        for c in self.counts {
            b.extend_from_slice(&c.to_be_bytes());
        }
        for (toks, qtype, qclass) in &self.questions {
            let mut ended = false;
            for t in toks {
                match *t {
                    Tok::Label(len, byte) => {
                        b.push(len);
                        b.extend(std::iter::repeat_n(byte, usize::from(len)));
                    }
                    Tok::Ptr(to) => {
                        b.extend_from_slice(&(0xc000 | (to & 0x3fff)).to_be_bytes());
                        ended = true;
                        break;
                    }
                    Tok::Raw(o) => b.push(o),
                }
            }
            if !ended {
                b.push(0);
            }
            b.extend_from_slice(&qtype.to_be_bytes());
            b.extend_from_slice(&qclass.to_be_bytes());
        }
        b.extend_from_slice(&self.tail);
        b
    }

    /// Only questions, nothing after them.
    fn plain(&self) -> bool {
        self.counts == [0; 3] && self.tail.is_empty()
    }
}

/// A decoder of whole messages.
type Decoder = fn(&[u8]) -> Option<Message>;

fn decoders() -> [(&'static str, Decoder); 2] {
    [
        ("read_message", |b| read_message(b).ok()),
        ("Message::from_vec", |b| Message::from_vec(b).ok()),
    ]
}

/// The questions of a decoded message, as the reference writes them.
fn questions_of(m: &Message) -> Vec<(Labels, u16, u16)> {
    m.queries
        .iter()
        .map(|q| {
            (
                q.name().iter().map(<[u8]>::to_vec).collect(),
                u16::from(q.query_type()),
                u16::from(q.query_class()),
            )
        })
        .collect()
}

/// Checks a message's octets against the reference reader, and decode of
/// encode, for each decoder.
fn check_wire(bytes: &[u8], plain: bool) -> Result<(), Why> {
    let reference = wire::questions(bytes);
    for (name, decode) in decoders() {
        let decoded = decode(bytes);
        let agrees = match (&decoded, &reference) {
            (Some(m), Ok(qs)) => questions_of(m) == *qs,
            (None, Err(_)) => true,
            (None, Ok(_)) => !plain,
            (Some(_), Err(_)) => false,
        };
        // A message taken has the questions RFC 1035 section 4.1.4 reads,
        // and one of valid questions alone is taken (`decode_wf`,
        // `decode_rejects_forward_pointer`).
        // mutant: src/stdlib/protocols/dns/request.rs:read_message `message.queries = queries;` -> `message.queries = queries.into_iter().take(1).collect();`
        // input: seed-9
        ensure!(
            agrees,
            "a decoder read questions other than RFC 1035's: {name} read {:?}, the RFC {reference:?}, octets {bytes:02x?}",
            decoded.as_ref().map(questions_of)
        );
        let Some(m) = decoded else { continue };
        let Ok(again) = m.to_vec() else { continue };
        let back = decode(&again);
        // Decode of encode: what was read, written again, reads the same,
        // and every name written reads back by section 4.1.4
        // (`decode_reencode`).
        // mutant: src/stdlib/protocols/dns/request.rs:read_message `message.metadata = metadata;` -> `message.metadata = metadata; message.metadata.id ^= 1;`
        // input: seed-9
        ensure!(
            back.as_ref() == Some(&m) && wire::questions(&again).ok() == Some(questions_of(&m)),
            "a message read and written again reads back otherwise: {name}, {m:?} as {again:02x?}, back {back:?}"
        );
    }
    Ok(())
}

/// RFC 6672 section 2.2: the DNAME at `owner` with `target` makes of
/// `name`, strictly below `owner`, the labels above `owner` followed by
/// `target`, when that is at most 255 octets.
fn substitute(name: &Labels, owner: &Labels, target: &Labels) -> Option<Labels> {
    if name.len() <= owner.len() || !below_or_at(name, owner) {
        return None;
    }
    let mut out: Labels = name[..name.len() - owner.len()].to_vec();
    out.extend(target.iter().cloned());
    (wire::wire_len(&out) <= 255).then_some(out)
}

/// RFC 1035 section 2.3.4: labels of 1 to 63 octets and a name of at
/// most 255.
fn valid_name(labels: &Labels) -> bool {
    labels.iter().all(|l| (1..=63).contains(&l.len())) && wire::wire_len(labels) <= 255
}

// ---------------------------------------------------------------------------
// The resolver's bailiwick

/// A small hierarchy for the resolver: the root at 192.0.2.1 delegates
/// `t.` to 192.0.2.2, which holds `v.t.` and `h.t.` and delegates `e.t.`
/// to 192.0.2.3. That server is any server: it answers every query with
/// what the input chooses, in any section, about any name.
mod bailiwick {
    use std::net::{IpAddr, Ipv4Addr, SocketAddr};
    use std::sync::Arc;
    use std::time::{Duration, UNIX_EPOCH};

    use fictionet::stdlib::network::Transport;
    use fictionet::stdlib::protocols::dns::dnssec::Ring;
    use fictionet::stdlib::protocols::dns::op::{Message, MessageType, OpCode, Query};
    use fictionet::stdlib::protocols::dns::read_message;
    use fictionet::stdlib::protocols::dns::rr::rdata::{A, CNAME, NS, SOA};
    use fictionet::stdlib::protocols::dns::rr::{Name, RData, Record, RecordSet, RecordType};
    use fictionet::stdlib::services::dns::authority::{AuthorityEngine, ServerConfig, Zones};
    use fictionet::stdlib::services::dns::memory::{Exchanges, MemoryNet, drive};
    use fictionet::stdlib::services::dns::resolver::{Config, Entry, Resolver};
    use fictionet::stdlib::services::dns::zone::{AnyResponse, Zone, ZoneData};
    use fictionet::stdlib::services::dns::{Client, ClientQuery, Input, Transmit, WallClock};
    use fictionet::time::Instant;
    use fictionet::{Entropy, Seed, SeededEntropy};

    use super::{Labels, labels_of};
    use crate::spec::Why;

    const ROOT: [u8; 4] = [192, 0, 2, 1];
    const TLD: [u8; 4] = [192, 0, 2, 2];
    const ANY: [u8; 4] = [192, 0, 2, 3];
    /// Addresses only the server for `e.t.` sends, so whatever carries one
    /// came from it.
    const MARK: [u8; 2] = [66, 66];

    fn name(s: &str) -> Name {
        Name::from_ascii(s).expect("a name")
    }

    fn set(owner: &str, rdata: RData) -> RecordSet {
        let n = name(owner);
        let mut s = RecordSet::with_ttl(n.clone(), rdata.record_type(), 300);
        s.set_records(vec![Record::from_rdata(n, 300, rdata)]);
        s
    }

    fn a(o: [u8; 4]) -> RData {
        RData::A(A::new(o[0], o[1], o[2], o[3]))
    }

    fn zone(apex: &str, sets: Vec<RecordSet>, cuts: Vec<(&str, &str, [u8; 4])>) -> Zone {
        let soa = SOA::new(name("r."), name("h.r."), 1, 7200, 3600, 1_209_600, 60);
        let mut b = Zone::builder(name(apex), soa, 300);
        for s in sets {
            b = b.rrset(s);
        }
        for (child, ns, glue) in cuts {
            b = b.delegate(
                name(child),
                set(child, RData::NS(NS(name(ns)))),
                vec![set(ns, a(glue))],
                None,
            );
        }
        b.build().expect("a valid zone")
    }

    fn serve(net: &mut MemoryNet, at: [u8; 4], z: Zone) {
        let addr = IpAddr::from(at);
        let config = ServerConfig {
            ede: false,
            any: AnyResponse::All,
            ..ServerConfig::generic()
        };
        let zones = Zones::new(vec![Arc::new(z) as Arc<dyn ZoneData>]);
        net.serve(
            addr,
            AuthorityEngine::new(zones, config, SocketAddr::new(addr, 53)),
        );
    }

    /// What the server for `e.t.` puts in a reply: a section (0 answer, 1
    /// authority, 2 additional), an owner, and a record of a kind.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Lie {
        pub section: u8,
        pub owner: u8,
        pub kind: u8,
        pub x: u8,
    }

    /// The owners a reply may name: the question, names in `e.t.`, and
    /// names outside it.
    const OWNERS: [&str; 6] = ["", "x.e.t.", "e.t.", "v.t.", "h.t.", "t."];

    fn lie(l: &Lie, qname: &Name) -> (u8, RecordSet) {
        let owner = match OWNERS[usize::from(l.owner) % OWNERS.len()] {
            "" => qname.to_string(),
            o => o.to_string(),
        };
        let rdata = match l.kind % 3 {
            0 => a([MARK[0], MARK[1], 0, l.x]),
            1 => RData::NS(NS(name(if l.x.is_multiple_of(2) {
                "v.t."
            } else {
                "x.e.t."
            }))),
            _ => RData::CNAME(CNAME(name(if l.x.is_multiple_of(2) {
                "v.t."
            } else {
                "h.t."
            }))),
        };
        (l.section % 3, set(&owner, rdata))
    }

    /// The honest hierarchy, and the server for `e.t.` saying `lies`.
    struct Net {
        honest: MemoryNet,
        lies: Vec<Lie>,
    }

    impl Exchanges for Net {
        fn exchange(&mut self, t: &Transmit, now: Instant, entropy: &dyn Entropy) -> Vec<Input> {
            if t.to.ip() != IpAddr::from(ANY) {
                return self.honest.exchange(t, now, entropy);
            }
            let Ok(q) = read_message(&t.bytes) else {
                return Vec::new();
            };
            let Some(query) = q.queries.first() else {
                return Vec::new();
            };
            let mut reply = Message::new(q.metadata.id, MessageType::Response, OpCode::Query);
            reply.metadata.authoritative = true;
            reply.add_query(query.clone());
            for l in &self.lies {
                let (section, s) = lie(l, query.name());
                let records = s.records_without_rrsigs().cloned();
                match section {
                    0 => reply.answers.extend(records),
                    1 => reply.authorities.extend(records),
                    _ => reply.additionals.extend(records),
                }
            }
            let Ok(bytes) = reply.to_vec() else {
                return Vec::new();
            };
            vec![Input::Reply {
                token: t.token,
                from: t.to,
                transport: t.transport,
                bytes,
            }]
        }
    }

    /// The questions a client asks, by index.
    pub const ASKS: [(&str, RecordType); 5] = [
        ("x.e.t.", RecordType::A),
        ("v.t.", RecordType::A),
        ("h.t.", RecordType::A),
        ("e.t.", RecordType::NS),
        ("y.e.t.", RecordType::A),
    ];

    /// Whether a record carries what only the server for `e.t.` sends.
    fn marked(r: &Record) -> bool {
        match &r.data {
            RData::A(x) => x.0.octets()[..2] == MARK,
            _ => false,
        }
    }

    fn below_e_t(owner: &Labels) -> bool {
        owner.ends_with(&[b"e".to_vec(), b"t".to_vec()])
    }

    /// RFC 2181 section 5.4.1 and `Resolution.tla`'s `NoPoison`: data from
    /// a server is used only for names in the zone that server was asked
    /// about. Asks `asks` in order, with the server for `e.t.` saying
    /// `lies`; after each, no answer to the client and no cached RRset
    /// holds an address only that server sent for a name outside `e.t.`,
    /// and the answers about `v.t.` and `h.t.` are their zone's.
    pub fn check(lies: &[Lie], asks: &[u8]) -> Result<(), Why> {
        let mut honest = MemoryNet::new();
        serve(
            &mut honest,
            ROOT,
            zone(
                ".",
                vec![set(".", RData::NS(NS(name("r.")))), set("r.", a(ROOT))],
                vec![("t.", "ns.t.", TLD)],
            ),
        );
        serve(
            &mut honest,
            TLD,
            zone(
                "t.",
                vec![
                    set("t.", RData::NS(NS(name("ns.t.")))),
                    set("ns.t.", a(TLD)),
                    set("v.t.", a([192, 0, 2, 11])),
                    set("h.t.", a([192, 0, 2, 10])),
                ],
                vec![("e.t.", "ns.e.t.", ANY)],
            ),
        );
        let mut net = Net {
            honest,
            lies: lies.to_vec(),
        };
        let config = Config {
            hints: vec![(name("r."), IpAddr::V4(Ipv4Addr::from(ROOT)))],
            local: Vec::new(),
            minimise: None,
            anchors: None,
            ede: false,
            aggressive_nsec: false,
            ..Config::new()
        };
        let clock = WallClock {
            start: UNIX_EPOCH + Duration::from_secs(1_750_000_000),
        };
        let Ok(mut resolver) = Resolver::new(config, Ring, clock, &fictionet::Budgets::default())
        else {
            fail!("a resolver of the default cache size was refused");
        };
        let entropy = SeededEntropy::new(Seed::from_u64(53));
        let client = Client {
            peer: "198.51.100.7:5300".parse().expect("an address"),
            local: "192.0.2.53:53".parse().expect("an address"),
            transport: Transport::Udp,
            connection: None,
            sandbox: None,
        };
        for &i in asks {
            let (qname, qtype) = ASKS[usize::from(i) % ASKS.len()];
            let mut m = Message::new(4242, MessageType::Query, OpCode::Query);
            m.metadata.recursion_desired = true;
            m.add_query(Query::query(name(qname), qtype));
            let query = ClientQuery {
                budget: None,
                client: client.clone(),
                bytes: m.to_vec().unwrap_or_default(),
            };
            let answers = drive(
                &mut resolver,
                &mut net,
                vec![query],
                Instant::ZERO,
                &entropy,
            );
            for answer in &answers {
                let Ok(reply) = Message::from_vec(&answer.bytes) else {
                    fail!("a resolver answer that does not decode: {qname} {qtype}");
                };
                let poisoned = reply
                    .answers
                    .iter()
                    .chain(&reply.authorities)
                    .chain(&reply.additionals)
                    .find(|r| marked(r) && !below_e_t(&labels_of(&r.name)));
                // RFC 2181 section 5.4.1 (`Resolution.tla`'s `NoPoison`): no
                // answer carries what the server for `e.t.` said of a name
                // outside it. Two rules keep it out: the answer section is
                // cut to the server's zone, and a CNAME chain stops where
                // it leaves the zone.
                // mutant: src/stdlib/services/dns/resolver/resolution.rs:answered `let answers: Vec<RecordSet> = answers` -> `let answers: Vec<RecordSet> = answers.iter().map(normalized).collect(); let _bounded: Vec<RecordSet> = answers`
                // and: src/stdlib/services/dns/resolver/resolution.rs:store_chain `if !zone.zone_of(&target) {` -> `if false {`
                // input: seed-12
                ensure!(
                    poisoned.is_none(),
                    "an answer with data from outside its server's zone: asked {qname} {qtype}, got {poisoned:?}, told {lies:?}"
                );
                if let ("v.t." | "h.t.", RecordType::A) = (qname, qtype) {
                    let want = if qname == "v.t." { 11 } else { 10 };
                    let got: Vec<[u8; 4]> = reply
                        .answers
                        .iter()
                        .filter_map(|r| match &r.data {
                            RData::A(x) => Some(x.0.octets()),
                            _ => None,
                        })
                        .collect();
                    // The names outside `e.t.` answer with their zone's data.
                    ensure!(
                        got == [[192, 0, 2, want]] && reply.answers.len() == 1,
                        "an answer other than its zone's data: asked {qname} A, got {got:?}, told {lies:?}"
                    );
                }
            }
            let poisoned = resolver
                .cache()
                .entries(Instant::ZERO)
                .find(|(key, entry)| {
                    matches!(entry, Entry::Positive { set, .. }
                    if set.records_without_rrsigs().any(marked)
                        && !below_e_t(&labels_of(&Name::from(&key.name))))
                });
            // No cached RRset holds it either.
            // mutant: src/stdlib/services/dns/resolver/resolution.rs:store_glue `&& zone.zone_of(set.name())` -> `&& (zone.zone_of(set.name()) || true)`
            // input: seed-12
            ensure!(
                poisoned.is_none(),
                "a cached RRset with data from outside its server's zone: after {qname} {qtype}, {poisoned:?}, told {lies:?}"
            );
        }
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// The spec

#[derive(Clone, Debug)]
pub enum Choice {
    /// A record added to the zone.
    Add(u8, Rr),
    /// The SOA's TTL and MINIMUM.
    Soa(u16, u16),
    /// A message's octets, written from parts.
    Message(Msg),
    /// A message's octets as they are.
    Raw(Vec<u8>),
    /// A DNAME substitution: a name of labels of these lengths, its
    /// suffix of `owner` labels as the owner (or a name of its own when
    /// longer), and a target of labels of these lengths.
    Dname {
        name: Vec<u8>,
        owner: u8,
        target: Vec<u8>,
    },
    /// Two serial numbers.
    Serial(u32, u32),
    /// What the server for `e.t.` says to every query, and the questions
    /// a client asks a resolver, by index into `bailiwick::ASKS`.
    Poison {
        lies: Vec<bailiwick::Lie>,
        asks: Vec<u8>,
    },
}

pub struct State {
    universe: Vec<Labels>,
    zone: RefZone,
    verdict: Result<(), Why>,
}

/// The specification of Fictionet's DNS.
pub struct Dns;

fn tokens(input: &mut Input<'_>) -> Vec<Tok> {
    let n = input.u8() % 41;
    (0..n)
        .map(|_| match input.u8() % 3 {
            0 => Tok::Label(input.u8() % 66, input.u8()),
            1 => Tok::Ptr(input.u16()),
            _ => Tok::Raw(input.u8()),
        })
        .collect()
}

/// An owner: one of the zone's names, or, for 240 and up, a name outside
/// it, which no zone may hold.
fn owner(o: u8) -> u8 {
    if o >= 240 {
        IN_ZONE as u8 + o % 2
    } else {
        o % IN_ZONE as u8
    }
}

fn rr(input: &mut Input<'_>) -> (u8, Rr) {
    let o = input.u8();
    let kind = input.u8() % 5;
    let x = input.u8();
    let target = x % 15;
    match kind {
        0 => (owner(o), Rr::A(x)),
        1 => (owner(o), Rr::Cname(target)),
        2 => (PLAIN[usize::from(o) % PLAIN.len()], Rr::Ns(target)),
        3 => (owner(o), Rr::Mx(input.u8() % 3, target)),
        _ => (owner(o), Rr::Txt(x % 4)),
    }
}

/// Writes `choices` as the input [`Dns`] decodes them from.
pub fn spell(choices: &[Choice]) -> Vec<u8> {
    let mut s = Seed::new();
    for c in choices {
        match c {
            Choice::Add(owner, rr) => {
                s.u8(0);
                let owner = &if usize::from(*owner) >= IN_ZONE {
                    240 + (owner - IN_ZONE as u8)
                } else {
                    *owner
                };
                match *rr {
                    Rr::A(x) => s.u8(*owner).u8(0).u8(x),
                    Rr::Cname(t) => s.u8(*owner).u8(1).u8(t),
                    Rr::Ns(t) => {
                        let at = PLAIN
                            .iter()
                            .position(|p| p == owner)
                            .expect("a plain owner");
                        s.u8(at as u8).u8(2).u8(t)
                    }
                    Rr::Mx(p, t) => s.u8(*owner).u8(3).u8(t).u8(p),
                    Rr::Txt(x) => s.u8(*owner).u8(4).u8(x),
                };
            }
            Choice::Soa(ttl, min) => {
                s.u8(1).u16(*ttl).u16(*min);
            }
            Choice::Message(m) => {
                s.u8(2).u16(m.id).u16(m.flags).u8(m.questions.len() as u8);
                for (toks, qtype, qclass) in &m.questions {
                    s.u8(toks.len() as u8);
                    for t in toks {
                        match *t {
                            Tok::Label(len, byte) => s.u8(0).u8(len).u8(byte),
                            Tok::Ptr(to) => s.u8(1).u16(to),
                            Tok::Raw(o) => s.u8(2).u8(o),
                        };
                    }
                    s.u16(*qtype).u16(*qclass);
                }
                s.u16(m.counts[0])
                    .u16(m.counts[1])
                    .u16(m.counts[2])
                    .bytes(&m.tail);
            }
            Choice::Raw(b) => {
                s.u8(3).bytes(b);
            }
            Choice::Dname {
                name,
                owner,
                target,
            } => {
                s.u8(4).bytes(name).u8(*owner).bytes(target);
            }
            Choice::Serial(a, b) => {
                s.u8(5).u32(*a).u32(*b);
            }
            Choice::Poison { lies, asks } => {
                s.u8(6).u8(lies.len() as u8);
                for l in lies {
                    s.u8(l.section).u8(l.owner).u8(l.kind).u8(l.x);
                }
                s.bytes(asks);
            }
        }
    }
    s.take()
}

impl Dns {
    fn rezone(&self, s: &State) -> Result<(), Why> {
        let u = &s.universe;
        let valid = s.zone.valid(u);
        let built = build(&s.zone, u);
        // A zone is built exactly when its data keeps the rules: a CNAME
        // alone, nothing but glue below a cut, in-domain glue, no alias as
        // a target, every owner in the zone (`Zone.lean`).
        // mutant: src/stdlib/services/dns/zone/zone.rs:check `if others || set.records_count() > 1 {` -> `if set.records_count() > 1 {`
        // input: seed-2
        // mutant: src/stdlib/services/dns/zone/zone.rs:check `if let Some(owner) = data_owners().find(|owner| child.zone_of(owner)) {` -> `if let Some(owner) = data_owners().find(|owner| child.zone_of(owner) && false) {`
        // input: seed-3
        // mutant: src/stdlib/services/dns/zone/zone.rs:check `if child.zone_of(&target) && !glued {` -> `if child.zone_of(&target) && !glued && false {`
        // input: seed-4
        // mutant: src/stdlib/services/dns/zone/zone.rs:check `self.sets.contains_key(&(target.clone(), RecordType::CNAME)) || below_dname(target)` -> `below_dname(target)`
        // input: seed-5
        // mutant: src/stdlib/services/dns/zone/zone.rs:check `if let Some(set) = all_sets().find(|set| !apex.zone_of(&LowerName::new(set.name()))) {` -> `if let Some(set) = all_sets().find(|set| !apex.zone_of(&LowerName::new(set.name())) && false) {`
        // input: seed-6
        ensure!(
            built.is_ok() == valid,
            "a zone built where the RFCs forbid it, or refused where they allow it: {:?}, built {}, valid {valid}",
            s.zone.records,
            built.is_ok()
        );
        match built {
            Ok(zone) => compare_answers(&s.zone, &zone, u),
            Err(()) => Ok(()),
        }
    }

    /// The DNAME substitution of names of labels of these lengths.
    fn dname(&self, name: &[u8], owner: u8, target: &[u8]) -> Result<(), Why> {
        let labels = |lens: &[u8]| -> Labels {
            lens.iter()
                .enumerate()
                .map(|(i, &n)| vec![b'a' + (i % 26) as u8; usize::from(n % 70)])
                .collect()
        };
        let name = labels(name);
        let target = labels(target);
        let owner: Labels = if usize::from(owner) <= name.len() {
            name[name.len() - usize::from(owner)..].to_vec()
        } else {
            vec![b"x".to_vec(); usize::from(owner % 4)]
        };
        let mut made = Vec::new();
        for l in [&name, &owner, &target] {
            let n = Name::from_labels(l.iter().map(|l| l.as_slice()));
            // Names within 63 and 255 octets (RFC 1035 section 2.3.4): a
            // name is made exactly when its labels and length keep them.
            // This is hickory's code, outside the repository: no record.
            ensure!(
                n.is_ok() == valid_name(l),
                "a name made against RFC 1035's limits, or refused within them: {:?}, made {}",
                l.iter().map(Vec::len).collect::<Vec<_>>(),
                n.is_ok()
            );
            made.extend(n.ok());
        }
        let [n, o, t] = made.as_slice() else {
            return Ok(());
        };
        let got = dname_substitute(n, o, t).map(|n| labels_of(&n));
        let lower = |l: &Labels| -> Labels { l.iter().map(|x| x.to_ascii_lowercase()).collect() };
        // RFC 6672 section 2.2.
        // mutant: src/stdlib/protocols/dns/names.rs:dname_substitute `.filter(|keep| *keep > 0)?;` -> `.filter(|keep| *keep >= 0)?;`
        // input: seed-10
        ensure_eq!(
            got,
            substitute(&lower(&name), &lower(&owner), &lower(&target)),
            "a DNAME substitution other than RFC 6672's"
        );
        Ok(())
    }

    fn step(&self, s: &mut State, choice: Choice) -> Result<(), Why> {
        match choice {
            Choice::Add(owner, rr) => {
                s.zone.records.insert((owner, rr));
                self.rezone(s)
            }
            Choice::Soa(ttl, min) => {
                s.zone.soa_ttl = u32::from(ttl);
                s.zone.minimum = u32::from(min);
                self.rezone(s)
            }
            Choice::Message(m) => check_wire(&m.bytes(), m.plain()),
            Choice::Raw(b) => check_wire(&b, false),
            Choice::Dname {
                name,
                owner,
                target,
            } => self.dname(&name, owner, &target),
            Choice::Poison { lies, asks } => bailiwick::check(&lies, &asks),
            Choice::Serial(a, b) => {
                let (x, y) = (SerialNumber::new(a), SerialNumber::new(b));
                let n = b & 0x7fff_ffff;
                let sum = x + SerialNumber::new(n);
                // RFC 1982 section 3. This is hickory's code, outside the
                // repository: no record.
                ensure!(
                    x.partial_cmp(&y) == serial::cmp(a, b)
                        && Some(sum.get()) == serial::add(a, n)
                        && (n == 0 || x.partial_cmp(&sum) == Some(std::cmp::Ordering::Less)),
                    "serial arithmetic other than RFC 1982's: {a} against {b}, {a} + {n} = {}",
                    sum.get()
                );
                Ok(())
            }
        }
    }
}

impl Spec for Dns {
    type State = State;
    type Choice = Choice;
    type Key = (RefZone, Result<(), Why>);

    fn start(&self) -> State {
        let mut s = State {
            universe: universe(),
            zone: RefZone::new(),
            verdict: Ok(()),
        };
        s.verdict = self.rezone(&s);
        s
    }

    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        // Records that make cuts, glue, chains, loops, wildcards and
        // targets; each is offered until it is in the zone.
        let adds = [
            (1, Rr::A(1)),
            (1, Rr::Cname(2)),
            (2, Rr::Cname(1)),
            (2, Rr::Ns(4)),
            (4, Rr::A(4)),
            (3, Rr::Cname(14)),
            (6, Rr::Mx(1, 1)),
            (0, Rr::Mx(0, 2)),
            (3, Rr::Txt(1)),
        ];
        for (owner, rr) in adds {
            if state.verdict.is_ok() && !state.zone.records.contains(&(owner, rr.clone())) {
                out.push(Choice::Add(owner, rr));
            }
        }
    }

    fn decode(&self, _state: &State, input: &mut Input<'_>) -> Option<Choice> {
        if input.is_empty() {
            return None;
        }
        Some(match input.u8() % 7 {
            0 => {
                let (owner, rr) = rr(input);
                Choice::Add(owner, rr)
            }
            1 => Choice::Soa(input.u16(), input.u16()),
            2 => {
                let id = input.u16();
                let flags = input.u16();
                let n = input.u8() % 9;
                let questions = (0..n)
                    .map(|_| (tokens(input), input.u16(), input.u16()))
                    .collect();
                Choice::Message(Msg {
                    id,
                    flags,
                    questions,
                    counts: [input.u16(), input.u16(), input.u16()],
                    tail: input.bytes(64).to_vec(),
                })
            }
            3 => Choice::Raw(input.bytes(512).to_vec()),
            4 => Choice::Dname {
                name: input.bytes(140).to_vec(),
                owner: input.u8(),
                target: input.bytes(140).to_vec(),
            },
            5 => Choice::Serial(input.u32(), input.u32()),
            _ => {
                let n = input.u8() % 9;
                let lies = (0..n)
                    .map(|_| bailiwick::Lie {
                        section: input.u8(),
                        owner: input.u8(),
                        kind: input.u8(),
                        x: input.u8(),
                    })
                    .collect();
                Choice::Poison {
                    lies,
                    asks: input.bytes(8).to_vec(),
                }
            }
        })
    }

    fn apply(&self, s: &mut State, choice: Choice) {
        if s.verdict.is_ok() {
            s.verdict = self.step(s, choice);
        }
    }

    fn check(&self, s: &State) -> Result<(), Why> {
        s.verdict.clone()
    }

    fn key(&self, s: &State) -> (RefZone, Result<(), Why>) {
        (s.zone.clone(), s.verdict.clone())
    }
}

pub fn run(data: &[u8]) {
    crate::spec::run(&Dns, data);
}

/// Inputs that reach every check.
///
/// The names by index: 0 `z.`; 1 `a.z.`, 2 `b.z.`, 3 `*.z.`; 4 `a.a.z.`,
/// 5 `b.a.z.`, 6 `*.a.z.`, 7 `a.b.z.`, 8 `b.b.z.`, 9 `*.b.z.`, 10
/// `a.*.z.`, 11 `b.*.z.`, 12 `*.*.z.`; 13 `o.`, 14 `a.o.`.
pub fn seeds() -> Vec<Vec<u8>> {
    let add = Choice::Add;
    let mut seeds = vec![Vec::new()];
    // seed-1: a zone with an address, a delegation of `b.z.` with its
    // in-domain glue, a chain to a name that does not exist, a wildcard
    // CNAME out of the zone, a loop, a chain into the delegation, an MX
    // whose target has an address, a wildcard TXT, and a new SOA; every
    // question about every name after each.
    seeds.push(spell(&[
        add(1, Rr::A(1)),
        add(7, Rr::A(7)),
        add(2, Rr::Ns(7)),
        add(4, Rr::Cname(5)),
        add(6, Rr::Cname(14)),
        add(10, Rr::Cname(11)),
        add(11, Rr::Cname(10)),
        add(12, Rr::Cname(8)),
        add(0, Rr::Mx(0, 1)),
        add(3, Rr::Txt(1)),
        Choice::Soa(100, 30),
    ]));
    // seed-2 to seed-8: zones the RFCs forbid: a CNAME beside other data,
    // data below a cut, a delegation with no in-domain glue, an MX naming
    // an alias, an owner outside the zone, a cut below a cut, and two
    // CNAMEs at one owner.
    for zone in [
        vec![add(1, Rr::A(1)), add(1, Rr::Cname(2))],
        vec![add(7, Rr::A(7)), add(2, Rr::Ns(7)), add(8, Rr::Txt(0))],
        vec![add(2, Rr::Ns(7))],
        vec![add(1, Rr::Cname(13)), add(0, Rr::Mx(0, 1))],
        vec![add(13, Rr::A(1))],
        vec![add(7, Rr::A(7)), add(2, Rr::Ns(7)), add(7, Rr::Ns(13))],
        vec![add(3, Rr::Cname(9)), add(3, Rr::Cname(12))],
    ] {
        seeds.push(spell(&zone));
    }
    // seed-9: messages: two questions, the second a pointer to the first;
    // a pointer forward; a pointer to itself; a reserved label type; a
    // name of 255 octets and one of 256; a question cut short; and a
    // message with records after its question, written and read again.
    let q = |toks: Vec<Tok>| (toks, 1u16, 1u16);
    let msg = |questions: Vec<(Vec<Tok>, u16, u16)>| Msg {
        id: 0x1234,
        flags: 0x0100,
        questions,
        counts: [0; 3],
        tail: Vec::new(),
    };
    let label = |n: u8| Tok::Label(n, b'x');
    let mut raw = query(&vec![b"w".to_vec(), b"z".to_vec()], 15);
    raw[7] = 1;
    raw.extend_from_slice(&[0xc0, 12, 0, 1, 0, 1, 0, 0, 0, 60, 0, 4, 10, 0, 0, 9]);
    seeds.push(spell(&[
        Choice::Message(msg(vec![
            q(vec![label(3), Tok::Label(1, b'z')]),
            q(vec![label(1), Tok::Ptr(12)]),
        ])),
        Choice::Message(msg(vec![q(vec![Tok::Ptr(40)])])),
        Choice::Message(msg(vec![q(vec![label(2), Tok::Ptr(12)])])),
        Choice::Message(msg(vec![q(vec![Tok::Label(64, b'x')])])),
        Choice::Message(msg(vec![q(vec![
            label(63),
            label(63),
            label(63),
            label(61),
        ])])),
        Choice::Message(msg(vec![q(vec![
            label(63),
            label(63),
            label(63),
            label(62),
        ])])),
        Choice::Raw(query(&vec![b"cut".to_vec()], 1)[..15].to_vec()),
        Choice::Raw(raw),
    ]));
    // seed-10: DNAME substitutions: below the owner, at it, past 255
    // octets, and names with labels of 0 and 64 octets.
    seeds.push(spell(&[
        Choice::Dname {
            name: vec![3, 3, 3],
            owner: 2,
            target: vec![63, 63, 63],
        },
        Choice::Dname {
            name: vec![3, 3],
            owner: 2,
            target: vec![5],
        },
        Choice::Dname {
            name: vec![5, 3],
            owner: 1,
            target: vec![63, 63, 63, 61],
        },
        Choice::Dname {
            name: vec![3, 0],
            owner: 1,
            target: vec![64],
        },
    ]));
    // seed-11: serial numbers on both sides of the wrap and 2^31 apart.
    seeds.push(spell(&[
        Choice::Serial(0, 1),
        Choice::Serial(1, 0),
        Choice::Serial(0, 1 << 31),
        Choice::Serial((1 << 31) + 5, 3),
        Choice::Serial(u32::MAX, 0),
    ]));
    // seed-12: the server for `e.t.` answers with addresses for `v.t.` in
    // its answer, a delegation to `v.t.` with an address for it, and a
    // CNAME to `v.t.`; a client asks about `x.e.t.`, `v.t.`, `y.e.t.` and
    // `h.t.`.
    let lie = |section: u8, owner: u8, kind: u8, x: u8| bailiwick::Lie {
        section,
        owner,
        kind,
        x,
    };
    seeds.push(spell(&[
        Choice::Poison {
            lies: vec![lie(0, 3, 0, 1), lie(0, 0, 0, 2)],
            asks: vec![0, 1],
        },
        Choice::Poison {
            lies: vec![lie(1, 1, 1, 0), lie(2, 3, 0, 3)],
            asks: vec![0, 1, 2],
        },
        Choice::Poison {
            lies: vec![lie(0, 0, 2, 0), lie(0, 3, 0, 4), lie(2, 4, 0, 5)],
            asks: vec![4, 3, 1, 2],
        },
    ]));
    seeds
}

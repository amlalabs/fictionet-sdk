//! The heap a cached RRset holds, record type by record type, as the
//! cache charges it to its budget.
//!
//! Each count follows the type's layout in memory: every vector, boxed
//! slice and string at its length times its element's size, and a name's
//! labels only when they spill from the name onto the heap. It holds for
//! what the cache keeps: `normalized` (cache.rs) clones every record and
//! sets its vectors to their length, so nothing it keeps has spare room.
//! A type whose layout is not known here has no count, and the cache
//! keeps none of it.

use fictionet::stdlib::protocols::dns::dnssec::PublicKey;
use fictionet::stdlib::protocols::dns::dnssec::rdata::DNSSECRData;
use fictionet::stdlib::protocols::dns::rr::rdata::svcb::{SVCB, SvcParamKey, SvcParamValue};
use fictionet::stdlib::protocols::dns::rr::rdata::{
    A, AAAA, ANAME, CNAME, NS, PTR, tsig::TsigAlgorithm,
};
use fictionet::stdlib::protocols::dns::rr::{Name, RData, Record, RecordSet, RecordType};
use fictionet::stdlib::protocols::dns::serialize::binary::BinEncodable;

/// The bytes a name keeps inline before its labels spill onto the heap,
/// and the label ends it keeps inline before those do (hickory's `Name`).
const INLINE_LABEL_BYTES: usize = 32;
const INLINE_LABEL_ENDS: usize = 24;

/// The bytes a label keeps inline before it spills (hickory's `Label`).
const INLINE_LABEL: usize = 24;

/// A node of a `BTreeSet<RecordType>` as std lays one out: its parent
/// and its place there, its length, and eleven types; and the twelve
/// edges a node inside the tree has besides.
const TYPE_LEAF: usize = (size_of::<usize>() + 2 * size_of::<u16>() + 11 * size_of::<RecordType>())
    .next_multiple_of(align_of::<usize>());
const TYPE_EDGES: usize = 12 * size_of::<usize>();

/// The fewest types a node holds and the fewest edges a node inside the
/// tree has, but the root's (std's `MIN_LEN`, and one more).
const MIN_TYPES: usize = 5;
const MIN_EDGES: usize = 6;

/// The heap `name` holds: its label bytes and its label ends, each when
/// there are more than it keeps inline.
pub(super) fn name(name: &Name) -> usize {
    let (labels, bytes) = name.iter().fold((0, 0), |(labels, bytes), label| {
        (labels + 1, bytes + label.len())
    });
    spilled(bytes, INLINE_LABEL_BYTES) + spilled(labels, INLINE_LABEL_ENDS)
}

/// `len` bytes, when that is more than fits inline in `inline`.
fn spilled(len: usize, inline: usize) -> usize {
    if len > inline { len } else { 0 }
}

/// A slice of `len` elements of `T`.
fn slice<T>(len: usize) -> usize {
    len * size_of::<T>()
}

/// The heap of a set of `count` record types: its B-tree's nodes, each
/// holding at least [`MIN_TYPES`] types but the root, of which those
/// inside the tree, each the parent of at least [`MIN_EDGES`] but the
/// root, hold edges too.
fn types(count: usize) -> usize {
    let nodes = count.div_ceil(MIN_TYPES);
    let inside = (nodes + MIN_EDGES - 3) / MIN_EDGES;
    nodes * TYPE_LEAF + inside * TYPE_EDGES
}

/// The octets `value` takes on the wire, written alone.
fn wire(value: &impl BinEncodable) -> Option<usize> {
    value.to_bytes().ok().map(|bytes| bytes.len())
}

/// The heap `data` holds, or `None` for a type whose layout is not known
/// here.
pub(super) fn rdata(data: &RData) -> Option<usize> {
    Some(match data {
        RData::A(A(_)) | RData::AAAA(AAAA(_)) | RData::Update0(_) => 0,
        RData::ANAME(ANAME(n)) | RData::CNAME(CNAME(n)) | RData::NS(NS(n)) | RData::PTR(PTR(n)) => {
            name(n)
        }
        RData::MX(mx) => name(&mx.exchange),
        RData::SRV(srv) => name(&srv.target),
        RData::SOA(soa) => name(&soa.mname) + name(&soa.rname),
        RData::NAPTR(naptr) => {
            naptr.flags.len() + naptr.services.len() + naptr.regexp.len() + name(&naptr.replacement)
        }
        RData::TXT(txt) => {
            let strings = &txt.txt_data;
            slice::<Box<[u8]>>(strings.len()) + strings.iter().map(|s| s.len()).sum::<usize>()
        }
        RData::HINFO(hinfo) => hinfo.cpu.len() + hinfo.os.len(),
        RData::CAA(caa) => caa.tag.len() + caa.value.len(),
        RData::CERT(cert) => cert.cert_data.len(),
        RData::CSYNC(csync) => {
            types(csync.type_bit_maps.iter().count()) + wire(&csync.type_bit_maps)?
        }
        RData::NULL(null) | RData::Unknown { rdata: null, .. } => null.anything.len(),
        RData::OPENPGPKEY(key) => key.public_key.len(),
        RData::SSHFP(sshfp) => sshfp.fingerprint.len(),
        RData::TLSA(tlsa) => tlsa.cert_data.len(),
        RData::SMIMEA(smimea) => smimea.0.cert_data.len(),
        RData::SVCB(svcb) => service(svcb),
        RData::HTTPS(https) => service(&https.0),
        RData::TSIG(tsig) => {
            let algorithm = match &tsig.algorithm {
                TsigAlgorithm::Unknown(n) => name(n),
                _ => 0,
            };
            algorithm + tsig.mac.len() + tsig.other.len()
        }
        RData::DNSSEC(dnssec) => dnssec_rdata(data, dnssec)?,
        _ => return None,
    })
}

/// The heap of a service binding: its target and its parameters.
fn service(svcb: &SVCB) -> usize {
    let mut heap =
        name(&svcb.target_name) + slice::<(SvcParamKey, SvcParamValue)>(svcb.svc_params.len());
    for (_, value) in &svcb.svc_params {
        heap += match value {
            SvcParamValue::Mandatory(keys) => slice::<SvcParamKey>(keys.0.len()),
            SvcParamValue::Alpn(alpn) => {
                slice::<String>(alpn.0.len()) + alpn.0.iter().map(String::len).sum::<usize>()
            }
            SvcParamValue::NoDefaultAlpn | SvcParamValue::Port(_) => 0,
            SvcParamValue::Ipv4Hint(hint) => slice::<A>(hint.0.len()),
            SvcParamValue::Ipv6Hint(hint) => slice::<AAAA>(hint.0.len()),
            SvcParamValue::EchConfigList(list) => list.0.len(),
            SvcParamValue::Unknown(unknown) => unknown.0.len(),
        };
    }
    heap
}

/// The heap of DNSSEC data `dnssec`, which is `data`.
fn dnssec_rdata(data: &RData, dnssec: &DNSSECRData) -> Option<usize> {
    Some(match dnssec {
        DNSSECRData::DNSKEY(key) => key.public_key().public_bytes().len(),
        // Its key is what follows the flags, protocol and algorithm.
        DNSSECRData::CDNSKEY(_) => wire(data)?.checked_sub(4)?,
        DNSSECRData::KEY(key) => key.public_key().len(),
        DNSSECRData::DS(ds) => ds.digest().len(),
        DNSSECRData::CDS(cds) => cds.digest().len(),
        DNSSECRData::RRSIG(sig) => sig.sig().len() + name(&sig.input().signer_name),
        DNSSECRData::SIG(sig) => sig.sig().len() + name(&sig.input().signer_name),
        // The set of types keeps the octets it was read from, at most what
        // follows the next name on the wire.
        DNSSECRData::NSEC(nsec) => {
            let next = nsec.next_domain_name();
            let bitmap = wire(data)?.checked_sub(wire(next)?)?;
            name(next) + types(nsec.type_bit_maps().count()) + bitmap
        }
        // Its set of types keeps the octets it was read from, at most what
        // follows the hash, the flags, the iterations, the salt and the
        // next hashed owner, each length before it.
        DNSSECRData::NSEC3(nsec3) => {
            let salt = nsec3.salt().len();
            let next = nsec3.next_hashed_owner_name().len();
            let bitmap = wire(data)?.checked_sub(4 + 1 + salt + 1 + next)?;
            let base32 = nsec3
                .next_hashed_owner_name_base32()
                .map_or(0, |label| spilled(label.len(), INLINE_LABEL));
            salt + next + base32 + types(nsec3.type_bit_maps().count()) + bitmap
        }
        DNSSECRData::NSEC3PARAM(param) => param.salt().len(),
        DNSSECRData::Unknown { rdata, .. } => rdata.anything.len(),
        _ => return None,
    })
}

/// The heap `record` holds past its own struct: its owner's and its
/// data's.
fn record(record: &Record) -> Option<usize> {
    Some(name(&record.name) + rdata(&record.data)?)
}

/// The heap `set` holds past its own struct: its owner's, and for every
/// record and RRSIG, its place in the set's vectors and its own heap.
pub(super) fn rrset(set: &RecordSet) -> Option<usize> {
    let mut heap = name(set.name());
    for each in set.records_without_rrsigs().chain(set.rrsigs()) {
        heap += size_of::<Record>() + record(each)?;
    }
    Some(heap)
}

/// The heap `sets` holds: the vector's places, and each set's heap.
pub(super) fn rrsets(sets: &Vec<RecordSet>) -> Option<usize> {
    sets.iter()
        .try_fold(slice::<RecordSet>(sets.capacity()), |heap, set| {
            Some(heap + rrset(set)?)
        })
}

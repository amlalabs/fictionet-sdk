//! Signed zones: a complete zone signed once, the way `dnssec-signzone`
//! signs a master file, and any zone data signed as it is asked.
//!
//! Both add the zone's DNSKEY RRset at the apex and an RRSIG for every
//! RRset the zone is authoritative for: everything but the NS RRsets at
//! zone cuts and glue (RFC 4035 §2.2). With a key-signing key and a
//! zone-signing key, as the real root has, the key-signing keys sign the
//! DNSKEY, CDS, and CDNSKEY RRsets and the zone-signing keys sign the
//! rest; with keys of one kind only, every key signs every RRset.
//!
//! [`Zone::signed`] also adds a complete NSEC or NSEC3 chain. [`Signed`]
//! cannot: its data may grow, and a chain made now would deny names added
//! later to any resolver that reuses denials (RFC 8198). It makes denial
//! records for each negative answer with [`cover`] instead.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::convert::Infallible;
use std::sync::Arc;

use fictionet::stdlib::layer::{BoundedMap, Budget, Charge};
use fictionet::stdlib::protocols::dns::ProtoError;
use fictionet::stdlib::protocols::dns::dnssec::rdata::{DNSKEY, DNSSECRData, NSEC3PARAM};
use fictionet::stdlib::protocols::dns::dnssec::{
    KeyFlags, KeySet, Nsec3HashAlgorithm, PublicKey, Sign, Window, sign,
};
use fictionet::stdlib::protocols::dns::op::Query;
use fictionet::stdlib::protocols::dns::rr::{
    LowerName, Name, RData, Record, RecordSet, RecordType,
};
use fictionet::stdlib::protocols::dns::serialize::binary::BinEncodable;
use fictionet::sync::Mutex;

use super::answer::{AnyResponse, resolve};
use super::cover::{Nsec3Params, cover, negative_ttl, node_types, nsec_set, nsec3_hash, nsec3_set};
use super::data::{Denied, Fact, Revision, View, ZoneData};
use super::zone::{Node, Zone, ZoneBuilder};

/// How a signed zone proves that names and types do not exist.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Denial {
    /// NSEC records (RFC 4034 §4).
    Nsec,
    /// NSEC3 records with SHA-1 and zero iterations (RFC 5155,
    /// RFC 9276 §3.1), and an NSEC3PARAM record at the apex.
    Nsec3 {
        /// Whether unsigned delegations are left out of the chain, so the
        /// records spanning them say that an unsigned delegation may be
        /// there (RFC 5155 §6).
        opt_out: bool,
        /// The salt every hash is taken with. RFC 9276 §3.1 recommends
        /// none.
        salt: Vec<u8>,
    },
}

impl Zone {
    /// This zone signed with `keys` for `window`, with a complete chain of
    /// denial records, as `dnssec-signzone` signs a master file.
    ///
    /// The signed zone holds the DNSKEY RRset of `keys` at the apex, with
    /// the SOA RRset's TTL, an RRSIG for every authoritative RRset, and
    /// the chain `denial` asks for: an NSEC at every name that holds data
    /// or a zone cut, or an NSEC3 at the hash of every name, empty
    /// non-terminals included, leaving out unsigned delegations when
    /// opt-out is set (RFC 5155 §7.1). Empty non-terminals that lead only
    /// to unsigned delegations keep their NSEC3, as RFC 7129 §5.1
    /// recommends. Denial records take the negative TTL of RFC 9077.
    ///
    /// DNSSEC records the zone held before (DNSKEY and NSEC3PARAM at the
    /// apex, NSEC, NSEC3, and RRSIGs) are replaced, so signing a signed
    /// zone again signs it afresh. The signed zone is a new zone, at
    /// revision 0 as every built zone is.
    ///
    /// The error is hickory's, for a record whose data does not encode, so
    /// it could not be signed or served.
    pub fn signed(
        &self,
        keys: &KeySet,
        window: Window,
        denial: Denial,
    ) -> Result<Zone, ProtoError> {
        let signing = Signing::new(self.apex(), keys.clone(), window, denial);
        let soa = View::soa(self);
        let mut nodes = BTreeMap::new();
        for (name, node) in self.nodes() {
            let node = signing.node(name, node, soa, &mut |set| signing.sign(set))?;
            nodes.insert(name.clone(), node);
        }
        let ttl = negative_ttl(soa);
        let chain = match &signing.denial {
            Denial::Nsec => nsec_chain(&signing.apex, &nodes, ttl),
            Denial::Nsec3 { opt_out, salt } => {
                let params = Nsec3Params {
                    opt_out: *opt_out,
                    salt,
                    ttl,
                };
                nsec3_chain(&signing.apex, &nodes, &params)
            }
        };

        let signed_soa = match nodes.get(self.apex()) {
            Some(Node::Data(sets)) => sets.get(&RecordType::SOA).cloned(),
            _ => None,
        };
        let signed_soa = signed_soa.expect("a zone's apex holds its SOA RRset");
        let mut builder = ZoneBuilder::with_soa(signing.apex.clone(), signed_soa);
        for (name, node) in nodes {
            builder = match node {
                Node::Data(sets) => sets
                    .into_iter()
                    .filter(|(rtype, _)| !(*rtype == RecordType::SOA && name == *self.apex()))
                    .fold(builder, |builder, (_, set)| builder.rrset(set)),
                Node::Dname(dname, sets) => std::iter::once(dname)
                    .chain(sets.into_values())
                    .fold(builder, ZoneBuilder::rrset),
                Node::Cut { ns, ds, glue } => builder.delegate(Name::from(&name), ns, glue, ds),
                Node::Empty => builder,
            };
        }
        for set in chain {
            builder = builder.rrset(signing.sign(&set)?);
        }
        Ok(builder
            .build()
            .expect("signing a zone keeps every rule it was built under"))
    }
}

/// The NSEC chain over `nodes`: one NSEC at each name that holds data or
/// a zone cut, in canonical order, the last pointing back at the apex
/// (RFC 4035 §2.3). Empty non-terminals have none.
fn nsec_chain(apex: &Name, nodes: &BTreeMap<LowerName, Node>, ttl: u32) -> Vec<RecordSet> {
    let owners: Vec<(&LowerName, &Node)> = nodes
        .iter()
        .filter(|(_, node)| !matches!(node, Node::Empty))
        .collect();
    owners
        .iter()
        .enumerate()
        .map(|(index, (owner, node))| {
            let next = match owners.get(index + 1) {
                Some((next, _)) => Name::from(*next),
                None => apex.clone(),
            };
            nsec_set(&Name::from(*owner), next, &node_types(node).0, ttl)
        })
        .collect()
}

/// The NSEC3 chain over `nodes`: one NSEC3 at the hash of each name,
/// empty non-terminals included and unsigned delegations left out under
/// opt-out, in hash order, the last pointing back at the first
/// (RFC 5155 §7.1).
fn nsec3_chain(
    apex: &Name,
    nodes: &BTreeMap<LowerName, Node>,
    params: &Nsec3Params<'_>,
) -> Vec<RecordSet> {
    let mut hashed: Vec<(Vec<u8>, &Node)> = nodes
        .iter()
        .filter(|(_, node)| !(params.opt_out && matches!(node, Node::Cut { ds: None, .. })))
        .map(|(name, node)| (nsec3_hash(&Name::from(name), params.salt), node))
        .collect();
    hashed.sort_by(|a, b| a.0.cmp(&b.0));
    hashed
        .iter()
        .enumerate()
        .map(|(index, (hash, node))| {
            let next = hashed[(index + 1) % hashed.len()].0.clone();
            let (types, signed) = node_types(node);
            nsec3_set(apex, hash, next, &types, signed, params)
        })
        .collect()
}

/// Zone data signed as it is asked: every RRset a view serves is signed,
/// and every denial is made for its question with [`cover`].
///
/// The supplied store remembers signatures per RRset, key, and window,
/// so an RRset it holds is not signed again. The data is trusted world code; nothing it
/// returns reaches a validator except through the records served.
///
/// A view holds the facts its question reads from the data's view, each
/// node signed, with the DNSKEY RRset (and with NSEC3, the NSEC3PARAM
/// RRset) at the apex. Other names read as unknown. An RRset whose data
/// does not encode is served without RRSIGs, which a validator rejects.
pub struct Signed<D: ZoneData> {
    data: D,
    signing: Arc<Signing>,
}

impl<D: ZoneData> Signed<D> {
    /// `data` signed with `keys` for `window`, denying with `denial`,
    /// and remembering signatures in the supplied shared store.
    pub fn new(
        data: D,
        keys: KeySet,
        window: Window,
        denial: Denial,
        signatures: SignatureStore,
    ) -> Signed<D> {
        let remembered = KeySet {
            keys: keys
                .keys
                .into_iter()
                .map(|key| {
                    Arc::new(Remembered {
                        key,
                        signatures: signatures.clone(),
                    }) as Arc<dyn Sign>
                })
                .collect(),
        };
        let signing = Signing::new(data.apex(), remembered, window, denial);
        Signed {
            data,
            signing: Arc::new(signing),
        }
    }
}

impl<D: ZoneData> ZoneData for Signed<D> {
    fn apex(&self) -> &LowerName {
        self.data.apex()
    }

    fn view(&self, question: &Query) -> Arc<dyn View + Send + Sync> {
        let inner = self.data.view(question);
        // The names the answer reads. They do not depend on DO, on how ANY
        // is answered, or on the DNSSEC records signing adds.
        let reads = Reads {
            view: &*inner,
            names: RefCell::new(BTreeSet::new()),
        };
        let qname = LowerName::new(question.name());
        let _ = resolve(
            &reads,
            &qname,
            question.query_type(),
            false,
            AnyResponse::All,
        );

        let signing = &self.signing;
        let soa = inner.soa();
        let mut sign =
            |set: &RecordSet| -> Result<RecordSet, Infallible> { Ok(signing.sign_or_leave(set)) };
        let facts = reads
            .names
            .into_inner()
            .into_iter()
            .map(|name| {
                let fact = match inner.node(&name) {
                    Fact::Present(node) => {
                        let Ok(node) = signing.node(&name, node, soa, &mut sign);
                        Fact::Present(node)
                    }
                    Fact::Absent => Fact::Absent,
                    Fact::Unknown => Fact::Unknown,
                };
                (name, fact)
            })
            .collect();
        Arc::new(SignedView {
            apex: self.data.apex().clone(),
            revision: inner.revision(),
            soa: signing.sign_or_leave(soa),
            facts,
            answers_empty: inner.answers_empty(),
            signing: self.signing.clone(),
        })
    }
}

/// A shared, bounded store of signatures, charged to its world's budget.
///
/// When either bound is reached it evicts entries in key order to remember
/// new work. Retained signatures stay useful for repeated questions, including
/// signers whose signatures vary on each call. Signing still works when one
/// signature cannot fit or remembering is disabled.
/// Clones share both entries and limits; passing one store to several
/// signed zones bounds their combined population.
#[derive(Clone)]
pub struct SignatureStore {
    signatures: Arc<Mutex<BoundedMap<SignatureKey, Signature>>>,
    budget: Budget,
}

/// The full DNSKEY and signed bytes distinguish keys even when tags collide.
type SignatureKey = (Box<[u8]>, Box<[u8]>);

struct Signature {
    bytes: Box<[u8]>,
    _charge: Charge,
}

impl SignatureStore {
    /// An empty store retaining at most `max_entries` signatures and
    /// charging their keys, signed bytes, signatures, and index storage
    /// to `budget`. The index is charged now; `None` means it did not
    /// fit. Zero disables remembering and costs nothing.
    pub fn new(max_entries: usize, budget: Budget) -> Option<Self> {
        Some(Self {
            signatures: Arc::new(Mutex::new(BoundedMap::new(&budget, max_entries)?)),
            budget,
        })
    }

    /// How many signatures are remembered across every clone.
    pub fn len(&self) -> usize {
        self.signatures.lock().len()
    }

    /// Whether no signatures are remembered.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    fn sign(&self, key: &dyn Sign, tbs: &[u8]) -> Vec<u8> {
        let Ok(dnskey) = key.dnskey().to_bytes() else {
            return key.sign(tbs);
        };
        let identity = (dnskey.into_boxed_slice(), tbs.to_vec().into_boxed_slice());
        let mut signatures = self.signatures.lock();
        if let Some(signature) = signatures.get(&identity) {
            return signature.bytes.to_vec();
        }
        let signature = key.sign(tbs);
        if signatures.limit() != 0 {
            let bytes = identity.0.len() + identity.1.len() + signature.len();
            loop {
                if signatures.len() < signatures.limit()
                    && let Some(charge) = self.budget.charge(bytes)
                {
                    let _ = signatures.insert(
                        identity,
                        Signature {
                            bytes: signature.clone().into_boxed_slice(),
                            _charge: charge,
                        },
                    );
                    break;
                }
                // Releasing a charge can wake a caller that reads the store.
                let evicted = signatures.pop_first();
                drop(signatures);
                if evicted.is_none() {
                    break;
                }
                drop(evicted);
                signatures = self.signatures.lock();
                if let Some(remembered) = signatures.get(&identity) {
                    return remembered.bytes.to_vec();
                }
            }
        }
        signature
    }
}

/// A key using the supplied store. The signed bytes include the RRset's
/// canonical form and the RRSIG's window.
struct Remembered {
    key: Arc<dyn Sign>,
    signatures: SignatureStore,
}

impl Sign for Remembered {
    fn dnskey(&self) -> DNSKEY {
        self.key.dnskey()
    }

    fn sign(&self, tbs: &[u8]) -> Vec<u8> {
        self.signatures.sign(&*self.key, tbs)
    }
}

/// What signing one zone needs: its keys, split by what they sign, the
/// window, and how it denies.
struct Signing {
    apex: Name,
    lower_apex: LowerName,
    keys: KeySet,
    /// The keys that sign the DNSKEY, CDS, and CDNSKEY RRsets.
    entry: Vec<Arc<dyn Sign>>,
    /// The keys that sign every other RRset.
    data: Vec<Arc<dyn Sign>>,
    window: Window,
    denial: Denial,
}

impl Signing {
    /// The keys are split per algorithm, since every RRset needs an RRSIG
    /// from a key of each algorithm in the DNSKEY RRset (RFC 4035 §2.2).
    /// Within one algorithm, keys with the Secure Entry Point flag sign
    /// the DNSKEY, CDS, and CDNSKEY RRsets and the others sign the rest;
    /// when all of its keys or none have the flag, they all sign
    /// everything.
    fn new(apex: &LowerName, keys: KeySet, window: Window, denial: Denial) -> Signing {
        let algorithm = |key: &Arc<dyn Sign>| u8::from(key.dnskey().public_key().algorithm());
        let mut algorithms: Vec<u8> = Vec::new();
        for key in &keys.keys {
            if !algorithms.contains(&algorithm(key)) {
                algorithms.push(algorithm(key));
            }
        }
        let (mut entry, mut data) = (Vec::new(), Vec::new());
        for each in algorithms {
            let (sep, other): (Vec<_>, Vec<_>) = keys
                .keys
                .iter()
                .filter(|key| algorithm(key) == each)
                .cloned()
                .partition(|key| KeyFlags(key.dnskey().flags()).secure_entry_point());
            if sep.is_empty() || other.is_empty() {
                let all: Vec<_> = sep.into_iter().chain(other).collect();
                entry.extend(all.iter().cloned());
                data.extend(all);
            } else {
                entry.extend(sep);
                data.extend(other);
            }
        }
        Signing {
            apex: Name::from(apex),
            lower_apex: apex.clone(),
            keys,
            entry,
            data,
            window,
            denial,
        }
    }

    /// `set` with its old RRSIGs replaced by one from each key that signs
    /// its type.
    fn sign(&self, set: &RecordSet) -> Result<RecordSet, ProtoError> {
        let keys = match set.record_type() {
            RecordType::DNSKEY | RecordType::CDS | RecordType::CDNSKEY => &self.entry,
            _ => &self.data,
        };
        let mut signed = bare(set);
        for key in keys {
            signed.insert_rrsig(sign(key.as_ref(), &signed, &self.apex, self.window)?);
        }
        Ok(signed)
    }

    /// `set` signed, or without RRSIGs when its data does not encode.
    fn sign_or_leave(&self, set: &RecordSet) -> RecordSet {
        self.sign(set).unwrap_or_else(|_| bare(set))
    }

    /// `node` at `name` as the signed zone holds it, its RRsets passed
    /// through `sign`. DNSSEC records the node held are dropped; the apex
    /// gets the DNSKEY RRset, with `soa`'s TTL, and with NSEC3 the
    /// NSEC3PARAM RRset.
    fn node<E>(
        &self,
        name: &LowerName,
        node: &Node,
        soa: &RecordSet,
        sign: &mut dyn FnMut(&RecordSet) -> Result<RecordSet, E>,
    ) -> Result<Node, E> {
        let apex = *name == self.lower_apex;
        let mut signed_sets = |sets: &BTreeMap<RecordType, RecordSet>| {
            let mut kept: BTreeMap<RecordType, RecordSet> = sets
                .iter()
                .filter(|(rtype, _)| {
                    !matches!(
                        **rtype,
                        RecordType::RRSIG | RecordType::NSEC | RecordType::NSEC3
                    ) && !(apex && matches!(**rtype, RecordType::DNSKEY | RecordType::NSEC3PARAM))
                })
                .map(|(rtype, set)| (*rtype, set.clone()))
                .collect();
            if apex {
                kept.insert(
                    RecordType::DNSKEY,
                    self.keys.dnskey_rrset(&self.apex, soa.ttl()),
                );
                if let Some(param) = self.nsec3param(soa) {
                    kept.insert(RecordType::NSEC3PARAM, param);
                }
            }
            kept.into_iter()
                .map(|(rtype, set)| Ok((rtype, sign(&set)?)))
                .collect::<Result<BTreeMap<_, _>, E>>()
        };
        Ok(match node {
            Node::Data(sets) => Node::Data(signed_sets(sets)?),
            Node::Dname(dname, sets) => {
                let sets = signed_sets(sets)?;
                Node::Dname(sign(dname)?, sets)
            }
            Node::Cut { ns, ds, glue } => Node::Cut {
                ns: bare(ns),
                ds: ds.as_ref().map(&mut *sign).transpose()?,
                glue: glue.iter().map(bare).collect(),
            },
            Node::Empty => Node::Empty,
        })
    }

    /// The NSEC3PARAM RRset for an NSEC3 denial, with the denial records'
    /// TTL. Its flags are zero (RFC 5155 §4.1.2).
    fn nsec3param(&self, soa: &RecordSet) -> Option<RecordSet> {
        let Denial::Nsec3 { salt, .. } = &self.denial else {
            return None;
        };
        let rdata = NSEC3PARAM::new(Nsec3HashAlgorithm::SHA1, false, 0, salt.clone());
        let ttl = negative_ttl(soa);
        let mut set = RecordSet::with_ttl(self.apex.clone(), RecordType::NSEC3PARAM, ttl);
        set.set_records(vec![Record::from_rdata(
            self.apex.clone(),
            ttl,
            RData::DNSSEC(DNSSECRData::NSEC3PARAM(rdata)),
        )]);
        Some(set)
    }
}

/// `set` without its RRSIGs.
fn bare(set: &RecordSet) -> RecordSet {
    let mut set = set.clone();
    set.clear_rrsigs();
    set
}

/// A view that notes every name read from it.
struct Reads<'v> {
    view: &'v dyn View,
    names: RefCell<BTreeSet<LowerName>>,
}

impl View for Reads<'_> {
    fn apex(&self) -> &LowerName {
        self.view.apex()
    }

    fn revision(&self) -> Revision {
        self.view.revision()
    }

    fn soa(&self) -> &RecordSet {
        self.view.soa()
    }

    fn node(&self, name: &LowerName) -> Fact<&Node> {
        self.names.borrow_mut().insert(name.clone());
        self.view.node(name)
    }

    /// The answer runs without DO, so it never asks.
    fn denial(&self, _name: &LowerName, _kind: Denied) -> Fact<Vec<RecordSet>> {
        Fact::Present(Vec::new())
    }
}

/// The signed facts one question reads, at the data's revision.
struct SignedView {
    apex: LowerName,
    revision: Revision,
    soa: RecordSet,
    facts: BTreeMap<LowerName, Fact<Node>>,
    answers_empty: bool,
    signing: Arc<Signing>,
}

impl View for SignedView {
    fn apex(&self) -> &LowerName {
        &self.apex
    }

    fn revision(&self) -> Revision {
        self.revision
    }

    fn soa(&self) -> &RecordSet {
        &self.soa
    }

    fn node(&self, name: &LowerName) -> Fact<&Node> {
        if !self.apex.zone_of(name) {
            return Fact::Absent;
        }
        match self.facts.get(name) {
            Some(Fact::Present(node)) => Fact::Present(node),
            Some(Fact::Absent) => Fact::Absent,
            Some(Fact::Unknown) | None => Fact::Unknown,
        }
    }

    fn denial(&self, name: &LowerName, kind: Denied) -> Fact<Vec<RecordSet>> {
        cover(self, name, kind, &self.signing.denial).map(|sets| {
            sets.iter()
                .map(|set| self.signing.sign_or_leave(set))
                .collect()
        })
    }

    fn answers_empty(&self) -> bool {
        self.answers_empty
    }

    fn sign(&self, set: &RecordSet) -> Option<RecordSet> {
        self.signing.sign(set).ok()
    }
}


//! A zone that grows from a [`Provider`] as names are asked.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use super::super::{heap, resolver::heap::rrset};
use fictionet::stdlib::layer::{BoundedMap, Budget, Charge};
use fictionet::stdlib::protocols::dns::op::Query;
use fictionet::stdlib::protocols::dns::rr::rdata::SOA;
use fictionet::stdlib::protocols::dns::rr::{
    LowerName, Name, RData, Record, RecordSet, RecordType,
};
use fictionet::sync::Mutex;

use super::answer::{AnyResponse, resolve};
use super::data::{Denied, Fact, Provider, Revision, View, ZoneData};
use super::zone::{Node, additional_targets, union};

/// A zone whose names come from a [`Provider`], asked the first time a
/// question needs them.
///
/// The zone holds its apex (the SOA and NS RRsets) from the start. Each
/// view asks the provider about the names its question needs that the
/// zone does not hold yet: every name on the path from the apex to the
/// question's name, then whatever else the answer reads, such as the
/// wildcard where the name is absent, CNAME and DNAME targets inside the
/// zone, and the NS, MX, and SRV targets whose addresses the answer adds.
/// `Present` RRsets are kept up to the configured population. Each
/// present answer advances the revision, including one used only by a view.
/// `Absent` and `Unknown` are not kept, so the provider is asked again
/// next time, and a world whose names come into being as it runs needs
/// nothing more.
///
/// A view takes the zone's lock once, asks the provider under it, and
/// copies out the facts its question read, so it is one revision. The
/// provider runs under this lock only.
///
/// RRsets with NS below the apex make a zone cut. The provider is then
/// asked about the cut's NS targets at or below it, and their address
/// RRsets become the cut's glue; while one of those targets is unknown,
/// so is the cut. RRsets with a DNAME make a DNAME node. Names the
/// provider gives RRsets to make the ancestors it calls absent empty
/// non-terminals, so a question for such a parent gets NODATA. An
/// ancestor it does not know stays unknown, and so do the names below
/// it.
pub struct Lazy<P: Provider> {
    apex: Arc<Apex>,
    unknown: Arc<Snapshot>,
    empty: Arc<PaidNode>,
    budget: Budget,
    provider: P,
    max_names: usize,
    held: Mutex<Held>,
}

/// The names a [`Lazy`] zone holds.
struct Held {
    nodes: BTreeMap<LowerName, Arc<PaidNode>>,
    revision: Revision,
}

struct Apex {
    name: LowerName,
    soa: RecordSet,
    _charge: Charge,
}

/// Shared by the zone and every snapshot that reads this node.
struct PaidNode {
    node: Node,
    _charge: Charge,
}

fn name_heap(name: &LowerName) -> usize {
    heap::name(name)
}

fn node_heap(node: &Node) -> Option<usize> {
    let sets = |sets: &BTreeMap<RecordType, RecordSet>| {
        Some(
            BoundedMap::<RecordType, RecordSet>::storage(sets.len())?
                + sets.values().map(rrset).sum::<Option<usize>>()?,
        )
    };
    match node {
        Node::Data(data) => sets(data),
        Node::Dname(dname, data) => Some(rrset(dname)? + sets(data)?),
        Node::Cut { ns, ds, glue } => Some(
            rrset(ns)?
                + match ds {
                    Some(ds) => rrset(ds)?,
                    None => 0,
                }
                + glue.len() * size_of::<RecordSet>()
                + glue.iter().map(rrset).sum::<Option<usize>>()?,
        ),
        Node::Empty => Some(0),
    }
}

impl PaidNode {
    fn new(node: Node, name: &LowerName, budget: &Budget) -> Option<Arc<Self>> {
        // Clone only after admission: cloned record vectors have no spare
        // capacity, which is the representation counted by the DNS cache.
        let bytes = size_of::<Self>()
            + 2 * size_of::<usize>()
            + BoundedMap::<LowerName, Arc<Self>>::storage(1)?
            + name_heap(name)
            + node_heap(&node)?;
        let charge = budget.charge(bytes)?;
        Some(Arc::new(Self {
            node: node.clone(),
            _charge: charge,
        }))
    }
}

impl<P: Provider> Lazy<P> {
    /// A zone at `apex` with an SOA record of `soa` and `ttl` and the apex
    /// NS RRset `ns`, whose other names come from `provider`.
    /// At most `max_names` other names are retained; the apex is always
    /// kept. Overflow answers live only in the requesting view. Nothing
    /// is evicted while building a view, so all its facts share one
    /// revision, including aliases and additional records. All retained nodes
    /// and snapshots share `budget`. A node that cannot be paid is unknown;
    /// `None` means the apex and empty view did not fit.
    pub fn new(
        apex: Name,
        soa: SOA,
        ns: RecordSet,
        ttl: u32,
        max_names: usize,
        provider: P,
        budget: Budget,
    ) -> Option<Lazy<P>> {
        let mut soa_set = RecordSet::with_ttl(apex.clone(), RecordType::SOA, ttl);
        soa_set.set_records(vec![Record::from_rdata(apex.clone(), ttl, RData::SOA(soa))]);
        let apex = LowerName::new(&apex);
        let sets = BTreeMap::from([(RecordType::SOA, soa_set.clone()), (RecordType::NS, ns)]);
        let node = PaidNode::new(Node::Data(sets), &apex, &budget)?;
        let empty = PaidNode::new(Node::Empty, &apex, &budget)?;
        let charge = budget.charge(
            size_of::<Apex>() + 2 * size_of::<usize>() + name_heap(&apex) + rrset(&soa_set)?,
        )?;
        let apex = Arc::new(Apex {
            name: apex,
            soa: soa_set,
            _charge: charge,
        });
        let unknown = Arc::new(Snapshot {
            apex: apex.clone(),
            revision: Revision(0),
            facts: BTreeMap::new(),
            _charge: budget.charge(size_of::<Snapshot>() + 2 * size_of::<usize>())?,
        });
        Some(Lazy {
            held: Mutex::new(Held {
                nodes: BTreeMap::from([(apex.name.clone(), node)]),
                revision: Revision(0),
            }),
            apex,
            unknown,
            empty,
            budget,
            provider,
            max_names,
        })
    }

    /// Asks the provider about `name` and keeps what is present. A zone
    /// cut whose glue for an NS target at or below it is unknown is not
    /// kept: it stays unknown until the provider knows the glue.
    fn ask(
        &self,
        held: &mut Held,
        said: &mut BTreeMap<LowerName, Fact<Arc<PaidNode>>>,
        name: LowerName,
    ) {
        let node = match self.provider.lookup(&name) {
            Fact::Present(sets) => self.node_of(&name, sets),
            Fact::Absent => Fact::Absent,
            Fact::Unknown => Fact::Unknown,
        };
        match node {
            Fact::Present(node) => {
                let Some(node) = PaidNode::new(node, &name, &self.budget) else {
                    said.insert(name, Fact::Unknown);
                    return;
                };
                if held.nodes.len() - 1 < self.max_names {
                    held.nodes.insert(name, node);
                } else {
                    said.insert(name, Fact::Present(node));
                }
                held.revision = Revision(held.revision.0 + 1);
            }
            Fact::Absent => {
                said.insert(name, Fact::Absent);
            }
            Fact::Unknown => {
                said.insert(name, Fact::Unknown);
            }
        }
    }

    /// The node the provider's RRsets for `name` make, or `Unknown` for a
    /// zone cut whose glue the provider does not know: a referral without
    /// the glue for an NS target at or below the cut cannot be followed
    /// (RFC 9471 §3.1).
    fn node_of(&self, name: &LowerName, sets: Vec<RecordSet>) -> Fact<Node> {
        let mut by_type: BTreeMap<RecordType, RecordSet> = BTreeMap::new();
        for set in sets.into_iter().filter(|set| !set.is_empty()) {
            // The provider is trusted, so records of one RRset with
            // different TTLs are kept as they are.
            let kept = by_type.remove(&set.record_type()).unwrap_or_else(|| {
                RecordSet::with_ttl(set.name().clone(), set.record_type(), set.ttl())
            });
            let set = union(kept, set, &mut None);
            by_type.insert(set.record_type(), set);
        }
        if let Some(ns) = by_type.remove(&RecordType::NS) {
            let ds = by_type.remove(&RecordType::DS);
            let mut glue = Vec::new();
            for target in additional_targets(&ns)
                .into_iter()
                .filter(|t| name.zone_of(t))
            {
                match self.provider.lookup(&target) {
                    Fact::Present(sets) => glue.extend(sets.into_iter().filter(|set| {
                        matches!(set.record_type(), RecordType::A | RecordType::AAAA)
                    })),
                    Fact::Absent => {}
                    Fact::Unknown => return Fact::Unknown,
                }
            }
            return Fact::Present(Node::Cut { ns, ds, glue });
        }
        Fact::Present(match by_type.remove(&RecordType::DNAME) {
            Some(dname) => Node::Dname(dname, by_type),
            None => Node::Data(by_type),
        })
    }
}

impl<P: Provider> ZoneData for Lazy<P> {
    fn apex(&self) -> &LowerName {
        &self.apex.name
    }

    fn view(&self, question: &Query) -> Arc<dyn View + Send + Sync> {
        let qname = LowerName::new(question.name());
        let qtype = question.query_type();
        let mut held = self.held.lock();
        // Facts used only by this view, including present names past
        // the population limit.
        let mut said = BTreeMap::new();
        // Every name from the apex down to the question's name first, so a
        // name the provider gives RRsets to is found even when it calls
        // its ancestors absent; they become empty non-terminals.
        let mut path = Vec::new();
        let mut name = qname.clone();
        while self.apex.name.zone_of(&name) && name != self.apex.name {
            path.push(name.clone());
            name = name.base_name();
        }
        for name in path.into_iter().rev() {
            if !held.nodes.contains_key(&name) {
                self.ask(&mut held, &mut said, name);
            }
        }
        loop {
            let probe = Probe {
                lazy: self,
                held: &held,
                said: &said,
                read: RefCell::new(BTreeSet::new()),
                wanted: RefCell::new(BTreeSet::new()),
            };
            // The names an answer reads do not depend on DO or on how ANY
            // is answered, so one run finds them for every request.
            let _ = resolve(&probe, &qname, qtype, false, AnyResponse::All);
            let wanted = probe.wanted.take();
            if wanted.is_empty() {
                let snapshot = probe.snapshot().map_or_else(
                    || self.unknown.clone() as Arc<dyn View + Send + Sync>,
                    |snapshot| Arc::new(snapshot),
                );
                drop(probe);
                drop(held);
                // Unused facts may release memory and wake another reader.
                drop(said);
                return snapshot;
            }
            for name in wanted {
                self.ask(&mut held, &mut said, name);
            }
        }
    }
}

/// A view over the zone as it is while a view is being made. Names it has
/// not asked the provider about read as unknown and are noted, so they
/// can be asked before the answer runs again.
struct Probe<'a, P: Provider> {
    lazy: &'a Lazy<P>,
    held: &'a Held,
    said: &'a BTreeMap<LowerName, Fact<Arc<PaidNode>>>,
    read: RefCell<BTreeSet<LowerName>>,
    wanted: RefCell<BTreeSet<LowerName>>,
}

/// The node of a name with nothing of its own and names below it.
static EMPTY: Node = Node::Empty;

impl<P: Provider> Probe<'_, P> {
    /// The view of exactly the facts this run read.
    fn snapshot(&self) -> Option<Snapshot> {
        let read = self.read.borrow();
        let bytes = size_of::<Snapshot>()
            + 2 * size_of::<usize>()
            + BoundedMap::<LowerName, Fact<Arc<PaidNode>>>::storage(read.len())?
            + read.iter().map(name_heap).sum::<usize>();
        let charge = self.lazy.budget.charge(bytes)?;
        let facts = read
            .iter()
            .map(|name| {
                let fact = match self.fact(name) {
                    Fact::Present(_) => Fact::Present(
                        self.held
                            .nodes
                            .get(name)
                            .or_else(|| match self.said.get(name) {
                                Some(Fact::Present(node)) => Some(node),
                                _ => None,
                            })
                            .unwrap_or(&self.lazy.empty)
                            .clone(),
                    ),
                    Fact::Absent => Fact::Absent,
                    Fact::Unknown => Fact::Unknown,
                };
                (name.clone(), fact)
            })
            .collect();
        Some(Snapshot {
            apex: self.lazy.apex.clone(),
            revision: self.held.revision,
            facts,
            _charge: charge,
        })
    }

    fn fact(&self, name: &LowerName) -> Fact<&Node> {
        if let Some(node) = self.held.nodes.get(name) {
            return Fact::Present(&node.node);
        }
        // What the provider said comes first: a name it does not know
        // stays unknown whatever is below it.
        match self.said.get(name) {
            Some(Fact::Present(node)) => Fact::Present(&node.node),
            Some(Fact::Absent) => {
                // Names below `name` follow it directly in canonical order.
                let below = self
                    .held
                    .nodes
                    .range(name.clone()..)
                    .next()
                    .is_some_and(|(other, _)| name.zone_of(other))
                    || self
                        .said
                        .range(name.clone()..)
                        .take_while(|(other, _)| name.zone_of(other))
                        .any(|(_, fact)| matches!(fact, Fact::Present(_)));
                if below {
                    Fact::Present(&EMPTY)
                } else {
                    Fact::Absent
                }
            }
            Some(_) => Fact::Unknown,
            None => {
                self.wanted.borrow_mut().insert(name.clone());
                Fact::Unknown
            }
        }
    }
}

impl<P: Provider> View for Probe<'_, P> {
    fn apex(&self) -> &LowerName {
        &self.lazy.apex.name
    }

    fn revision(&self) -> Revision {
        self.held.revision
    }

    fn soa(&self) -> &RecordSet {
        &self.lazy.apex.soa
    }

    fn node(&self, name: &LowerName) -> Fact<&Node> {
        if !self.lazy.apex.name.zone_of(name) {
            return Fact::Absent;
        }
        self.read.borrow_mut().insert(name.clone());
        self.fact(name)
    }

    fn denial(&self, _name: &LowerName, _kind: Denied) -> Fact<Vec<RecordSet>> {
        Fact::Present(Vec::new())
    }
}

/// The facts one question read from a [`Lazy`] zone, at one revision.
/// Every other name is unknown.
struct Snapshot {
    apex: Arc<Apex>,
    revision: Revision,
    facts: BTreeMap<LowerName, Fact<Arc<PaidNode>>>,
    _charge: Charge,
}

impl View for Snapshot {
    fn apex(&self) -> &LowerName {
        &self.apex.name
    }

    fn revision(&self) -> Revision {
        self.revision
    }

    fn soa(&self) -> &RecordSet {
        &self.apex.soa
    }

    fn node(&self, name: &LowerName) -> Fact<&Node> {
        if !self.apex.name.zone_of(name) {
            return Fact::Absent;
        }
        match self.facts.get(name) {
            Some(Fact::Present(node)) => Fact::Present(&node.node),
            Some(Fact::Absent) => Fact::Absent,
            Some(Fact::Unknown) | None => Fact::Unknown,
        }
    }

    /// A lazy zone is unsigned.
    fn denial(&self, _name: &LowerName, _kind: Denied) -> Fact<Vec<RecordSet>> {
        Fact::Present(Vec::new())
    }
}

#[cfg(test)]
mod tests {
    use super::super::signed::tests::{a, ask, builder, name, rrset};
    use super::*;

    fn paid_zone(budget: Budget, max_names: usize) -> Option<Lazy<impl Provider>> {
        Lazy::new(
            name("example."),
            SOA::new(
                name("ns.example."),
                name("hostmaster.example."),
                1,
                3600,
                600,
                86400,
                300,
            ),
            rrset(
                "example.",
                vec![super::super::signed::tests::ns("ns.example.")],
            ),
            300,
            max_names,
            |owner: &LowerName| Fact::Present(vec![rrset(&owner.to_string(), vec![a(42)])]),
            budget,
        )
    }

    #[test]
    fn nodes_and_views_keep_their_payment_until_the_last_reader_leaves() {
        let budget = Budget::new(1 << 20);
        let zone = paid_zone(budget.clone(), 1).unwrap();
        let question = Query::query(name("host.example."), RecordType::A);
        let first = zone.view(&question);
        let second = zone.view(&question);
        let owner = LowerName::new(question.name());
        assert_eq!(
            Arc::strong_count(zone.held.lock().nodes.get(&owner).unwrap()),
            3,
            "both snapshots share the paid provider node"
        );
        assert!(matches!(first.node(&owner), Fact::Present(Node::Data(_))));
        drop(zone);
        assert!(budget.used() > 0, "snapshots still own the provider data");
        drop(first);
        assert!(budget.used() > 0);
        drop(second);
        assert_eq!(budget.used(), 0);
    }

    #[test]
    fn a_refused_provider_node_is_unknown_without_retaining_unpaid_data() {
        let measured = Budget::unlimited();
        let zone = paid_zone(measured.clone(), 1).unwrap();
        let base = measured.used();
        drop(zone);
        assert_eq!(measured.used(), 0);
        assert!(paid_zone(Budget::new(base - 1), 1).is_none());
        let budget = Budget::new(base);
        let zone = paid_zone(budget.clone(), 1).unwrap();
        let question = Query::query(name("host.example."), RecordType::A);
        let view = zone.view(&question);
        assert!(matches!(
            view.node(&LowerName::new(question.name())),
            Fact::Unknown
        ));
        assert_eq!(zone.held.lock().nodes.len(), 1);
        assert_eq!(budget.used(), base);
        drop(view);
        drop(zone);
        assert_eq!(budget.used(), 0);
    }

    #[test]
    fn a_view_pays_for_names_past_the_population_limit() {
        let budget = Budget::new(1 << 20);
        let zone = paid_zone(budget.clone(), 0).unwrap();
        let base = budget.used();
        let question = Query::query(name("host.example."), RecordType::A);
        let view = zone.view(&question);
        assert!(matches!(
            view.node(&LowerName::new(question.name())),
            Fact::Present(_)
        ));
        assert_eq!(zone.held.lock().nodes.len(), 1);
        assert!(budget.used() > base);
        drop(view);
        assert_eq!(budget.used(), base);
        drop(zone);
        assert_eq!(budget.used(), 0);
    }

    #[test]
    fn present_names_have_a_population_limit() {
        let base = builder("example.").build().unwrap();
        let view = base.view(&Query::query(name("example."), RecordType::SOA));
        let soa = match &view.soa().records_without_rrsigs().next().unwrap().data {
            RData::SOA(soa) => soa.clone(),
            _ => unreachable!(),
        };
        for capacity in [0, 4] {
            let zone = Lazy::new(
                name("example."),
                soa.clone(),
                rrset(
                    "example.",
                    vec![super::super::signed::tests::ns("ns.example.")],
                ),
                300,
                capacity,
                |owner: &LowerName| {
                    if *owner == LowerName::new(&name("branch.example.")) {
                        Fact::Absent
                    } else {
                        Fact::Present(vec![rrset(&owner.to_string(), vec![a(42)])])
                    }
                },
                fictionet::Budget::unlimited(),
            )
            .unwrap();
            let question = Query::query(name("leaf.branch.example."), RecordType::A);
            let snapshot = zone.view(&question);
            let revision = snapshot.revision();
            for i in 0..20 {
                let reply = ask(&zone, &format!("host{i}.example."), RecordType::A);
                assert!(reply.answers.iter().any(|record| record.data == a(42)));
                assert!(
                    zone.held.lock().nodes.len() <= capacity + 1,
                    "too many names were retained"
                );
            }
            assert!(zone.held.lock().nodes.contains_key(zone.apex()));
            assert!(matches!(
                snapshot.node(&LowerName::new(&name("branch.example."))),
                Fact::Present(Node::Empty)
            ));
            assert!(matches!(
                snapshot.node(&LowerName::new(question.name())),
                Fact::Present(Node::Data(_))
            ));
            assert_eq!(snapshot.revision(), revision);
            let reply = ask(&zone, "leaf.branch.example.", RecordType::A);
            assert!(reply.answers.iter().any(|record| record.data == a(42)));
        }
    }
}

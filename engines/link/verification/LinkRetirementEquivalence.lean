import LinkEngineSpec

/-!
# Link row removal before it used the shared erasure

`removeRouter`, `removeNeighbor`, `collectNeighbor` and `collectOne` now
erase rows by key with core's `Admission.eraseKey` (`admission-spec`,
`Admission/Erase.lean`). The definitions they had before are kept here,
unchanged, under `LinkEngineSpec.Before`, with a proof that each equals its
replacement on every input. Nothing else imports this file.

What stays link's own: which rows may be collected (`collectibleNeighbors`,
which protects active resolution, probes, queued packets and default-router
rows, RFC 4861 section 5.3), the order of collection (`oldestBy`), the
destination guard of `collectDestination`, and the cooldown histories, which
no removal touches and which expire on their own horizon (RFC 4861 section
7.2.2; RFC 1122 section 2.3.2.1).
-/

namespace LinkEngineSpec.Before

open LinkEngineSpec

/-- `removeRouter` as it was. -/
def removeRouter (s : State) (a : Ip6) : State :=
  { s with routers := s.routers.filter (fun r => r.address != a)
           routerTried := s.routerTried.filter (fun r => r != a)
           destinations := s.destinations.filter (fun d => d.nextHop != a) }

/-- `removeNeighbor` as it was. -/
def removeNeighbor (s : State) (a : Ip6) : State :=
  { s with neighbors := s.neighbors.filter (fun n => n.address != a)
           destinations := s.destinations.filter (fun d => d.nextHop != a) }

/-- `collectNeighbor` as it was. -/
def collectNeighbor (s : State) (a : Ip6) : State :=
  match neighbor s a with
  | some n =>
    if n.queue.isEmpty && (n.nud == .stale || n.nud == .reachable) &&
        neighborIdle s n then
      { s with neighbors := s.neighbors.filter (fun old => old.address != a) } else s
  | none => s

/-- `collectOne` as it was. -/
def collectOne (s : State) : State :=
  match oldestBy (fun n : Neighbor => n.lastUsed.map (· + 1) |>.getD 0)
      (collectibleNeighbors s) with
  | some n => { s with neighbors := s.neighbors.filter (fun old => old != n) }
  | none =>
    let quiet := s.arp.filter fun e => e.polls == 0
    let candidates := if quiet.isEmpty then s.arp else quiet
    match oldestBy (fun e : ArpEntry => e.expires) candidates with
    | some e => { s with arp := s.arp.filter (fun old => old.spa != e.spa) }
    | none =>
      let candidates := s.destinations.filter fun d =>
        !(s.neighbors.any fun n => n.queue.any fun p => p.destination == d.address)
      match oldestBy (fun d : Destination => d.lastUsed) candidates with
      | some d => { s with destinations := s.destinations.filter (fun old => old.address != d.address) }
      | none => s

end LinkEngineSpec.Before

namespace LinkEngineSpec.RetirementEquivalence

open LinkEngineSpec

theorem removeRouter_eq : Before.removeRouter = removeRouter := rfl

theorem removeNeighbor_eq : Before.removeNeighbor = removeNeighbor := rfl

theorem collectNeighbor_eq : Before.collectNeighbor = collectNeighbor := rfl

theorem collectOne_eq : Before.collectOne = collectOne := rfl

#print axioms removeRouter_eq
#print axioms removeNeighbor_eq
#print axioms collectNeighbor_eq
#print axioms collectOne_eq

end LinkEngineSpec.RetirementEquivalence

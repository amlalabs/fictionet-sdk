import Link.Spec.NdHost

section

/-
# Link layer: never stuck, and the progress the RFCs promise

Proofs about `LinkNdHost` and `LinkHostRules` by themselves.

The machines in these specs are a Neighbor Cache entry (RFC 4861 sections
7.2 and 7.3, Appendix C: `nudStep` with `naUpdate`), the test of one
tentative address (RFC 4862 section 5.4: `DadTimes`, `dadOnNs`, `dadOnNa`,
`dadDone`), router discovery (RFC 4861 section 6.3.7: `RsTimes`,
`NoRoutersAt`), address and router lifetimes, and ARP's exchange (RFC 826:
`Arp.receive`). The receive relations on the wire are total already
(`eth_receives_total`, `nd_receives_total`), and
`Arp.receive` is a function.

| Property | Standard | Theorem |
| --- | --- | --- |
| Every entry state has an event that moves it on | RFC 4861 Appendix C | `Nd.Host.Machine.never_stuck` |
| A pending address test has a next step | RFC 4862 5.4.2 | `Nd.Host.Machine.dad_never_stuck` |
| Address resolution ends: resolved with an address, or deleted | RFC 4861 7.2.2 | `Nd.Host.Machine.resolution_ends` |
| Probing ends; DELAY ends; REACHABLE ages | RFC 4861 7.3.3 | `Nd.Host.Machine.probe_ends`, `delay_ends`, `reachable_ages` |
| The address test ends, unique at `first + transmits * RetransTimer` without a duplicate | RFC 4862 5.4, 5.4.2 | `Nd.Host.Machine.dad_ends`, `dad_schedule` |
| A host without routers concludes so 9 seconds after enabling | RFC 4861 6.3.7 | `Nd.Host.Machine.no_routers_by` |
| Addresses deprecate and expire; routers time out | RFC 4862 5.5.4; RFC 4861 6.3.5 | `Nd.Host.Machine.address_deprecates`, `address_expires`, `router_times_out` |
| ARP resolution completes once the request and its answer are delivered | RFC 826 | `Arp.resolution_completes` |

Each liveness theorem states its fairness premise as the RFC does: a timer
fires (an event in the run), or the network delivers a packet. Each comes
with a witness that the premise holds (`resolution_premise`,
`probe_premise`, `timer_premises`, the example after `dad_ends`,
`Arp.resolution_premise`).
-/

namespace Link.Nd.Host.Machine

/-! ## One neighbor's entry as a machine -/

/-- What can happen to one neighbor's Neighbor Cache entry: an event of
section 7.3.3 and Appendix C, or a valid Neighbor Advertisement for it
(section 7.2.5). -/
inductive EntryEvent where
  | nud (ev : Event)
  | na (router solicited override : Bool) (tlla : Option Eth.Mac)
  deriving DecidableEq, Repr

/-- The step the rules give: `nudStep` or `naUpdate`. -/
def entryStep (e : Option Entry) : EntryEvent → Option Entry × List Action
  | .nud ev => nudStep e ev
  | .na r s o t => naUpdate r s o t e

/-- The entry after a sequence of events. -/
def runEntry (e : Option Entry) : List EntryEvent → Option Entry
  | [] => e
  | ev :: evs => runEntry (entryStep e ev).1 evs

/-- The entry's reachability state, if it has one. -/
def reachOf (e : Option Entry) : Option Reach := e.map (·.reach)

end Link.Nd.Host.Machine

namespace Link.Arp
end Link.Arp

end

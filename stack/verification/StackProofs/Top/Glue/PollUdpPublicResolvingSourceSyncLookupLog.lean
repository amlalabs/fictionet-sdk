import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupDrop
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressOutcome

/-! # What the public log gains when native code takes an entry or reports it

The old order is kept: an entry whose lookup had failed is unsent, its lookup
refused and its report handed up, each on its own. A size change has one event for
the entry it takes, which stands for its `DoesNotFit` too. A lookup the entry
still waited for then ends with no event of its own. An ordinary packet is in the
log by the pull that reports it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- The pull that hands up `report`, for the refusal `why` of `owner`. Without an
owner it is an ordinary packet's. -/
def publicSourceHandedLog (owner : Option PublicSourceOccurrence)
    (why : fictionet_interface_datagrams.SendRefusal) (report : Ab) : PublicUdpLog :=
  match owner with
  | none => publicLayerLog (pullHistoryOfReports [report])
  | some (.wildcard occ) => [.source (.wildcard (.drainUnsentRefusal occ why report))]
  | some (.named occ) => [.source (.named (.report occ why))]
  | some (.bootstrap occ) => [.source (.bootstrap (.report occ why))]

/-- The entry left its row. -/
def PublicSourceDrop.leftLog (d : PublicSourceDrop) : PublicUdpLog :=
  match d.occ, d.cause with
  | none, _ => []
  | some (.wildcard occ), .size live _ => [.source (.wildcard (.syncDropUnfit occ d.pos live))]
  | some (.named occ), .size _ _ => [.source (.named (.unfit occ d.pos))]
  | some (.bootstrap occ), .size _ _ => [.source (.bootstrap (.unfit occ d.pos))]
  | some (.wildcard occ), .lookup token => .source (.wildcard (.unsentRefusal occ .AddressUnreachable6)) ::
      token.toList.map fun hop => .lookup (.refused (.wildcard occ) hop)
  | some (.named occ), .lookup token => .source (.named (.unsent occ .AddressUnreachable6)) ::
      token.toList.map fun hop => .lookup (.refused (.named occ) hop)
  -- Never so: one from 0.0.0.0 has an IPv4 remote and waits for no lookup.
  | some (.bootstrap occ), .lookup token => .source (.bootstrap (.unsent occ .AddressUnreachable6)) ::
      token.toList.map fun hop => .lookup (.refused (.bootstrap occ) hop)

/-- The entry left its row and its report was handed up. -/
def PublicSourceDrop.log (d : PublicSourceDrop) : PublicUdpLog :=
  d.leftLog ++ match d.occ, d.cause with
    | some _, .size _ _ => []
    | owner, _ => publicSourceHandedLog owner d.why d.report

/-- The entries that stop waiting when `token` fails. -/
def publicSourceLookupFailures (entries : List PublicSourceEntry) (lookups : ColdWildcardLookups)
    (token : U64) : PublicUdpLog :=
  entries.filterMap fun e =>
    if e.pos = 0 then
      match lookups e.slot with
      | .resolving hop => if hop = token then some (.lookup (.failed e.occ hop)) else none
      | _ => none
    else none

/-- The check a native source check wrote to each entry left, with its index
before the sync and after it. -/
def publicSourceSyncRechecks (live : UdpLiveCfg) (gone : Usize → Nat) (entries : List PublicSourceEntry) :
    PublicUdpLog :=
  entries.filterMap fun e =>
    if e.pos < gone e.slot then none
    else match e with
      | .wildcard t => some (.source (.wildcard (coldWildcardRecheckEvent live t (t.pos - gone t.occ.slot))))
      | .named t => some (.source (.named (.recheck t.occ t.pos (t.pos - gone t.occ.slot) t.check
          (t.rechecked live.s4 live.s6 live.addrs).check)))
      | .late (.wildcard occ) pos =>
          some (.source (.wildcard (coldWildcardRecheckEvent live ⟨occ, pos, .syncedHeld⟩ (pos - gone occ.slot))))
      | .late (.named occ) pos => some (.source (.named (.recheck occ pos (pos - gone occ.slot) .Held
          (ExplicitUdpTracked.rechecked live.s4 live.s6 live.addrs ⟨occ, pos, .Held⟩).check)))
      | .bootstrap _ | .late (.bootstrap _) _ => none

/-- The log of one whole sync from the UDP state `u`. -/
def publicSourceSyncLog {UM U P Rows Addr : Type} (live : UdpLiveCfg) (u : Udp UM U P Rows Addr)
    (refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal))
    (pre post : List PublicSourceDrop) (entries : List PublicSourceEntry) : PublicUdpLog :=
  (match u.send_error with
    | none => []
    | some why => publicSourceHandedLog (refusal.map Prod.fst) why (udpSlotReport u why)) ++
  pre.flatMap (·.log) ++ post.flatMap (·.log) ++ publicSourceSyncRechecks live (publicSourceGone (pre ++ post)) entries

end StackGlue.Poll

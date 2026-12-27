import StackProofs.Top.Glue.PollUdpColdWildcardManySyncLog
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupDrop
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressOutcome

/-! # What the public log gains when native code takes an entry, reports it, or checks its source

Each on its own: an entry whose lookup had failed is unsent, its lookup is refused, and its
report is handed up. An ordinary packet is in the log by the pull that reports it. -/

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
  match d.occ with
  | none => []
  | some occ =>
    .source (match occ with
      | .wildcard occ => .wildcard (.unsentRefusal occ .AddressUnreachable6)
      | .named occ => .named (.unsent occ .AddressUnreachable6)
      -- Never so: one from 0.0.0.0 has an IPv4 remote and waits for no lookup.
      | .bootstrap occ => .bootstrap (.unsent occ .AddressUnreachable6)) ::
      d.token.toList.map fun hop => .lookup (.refused occ hop)

theorem PublicSourceDrop.leftLog_model (d : PublicSourceDrop) : d.leftLog.model = [] := by
  obtain ⟨_, _, _ | ⟨_ | _⟩, _ | _⟩ := d <;> rfl

/-- The entries that stop waiting when `token` fails. -/
def publicSourceLookupFailures (entries : List PublicSourceEntry) (lookups : ColdWildcardLookups)
    (token : U128) : PublicUdpLog :=
  entries.filterMap fun e =>
    if e.pos = 0 then
      match lookups e.slot with
      | .resolving hop => if hop = token then some (.lookup (.failed e.occ hop)) else none
      | _ => none
    else none

/-- The check a native source check wrote to each queued entry. Each keeps its index. -/
def publicSourceSyncRechecks (live : UdpLiveCfg) (entries : List PublicSourceEntry) : PublicUdpLog :=
  entries.filterMap fun
    | .wildcard t => some (.source (.wildcard (coldWildcardRecheckEvent live t)))
    | .named t => some (.source (.named (.recheck t.occ t.pos t.pos t.check
        (t.rechecked live.s4 live.s6 live.addrs).check)))
    | .bootstrap _ => none

theorem publicSourceSyncRechecks_model (live : UdpLiveCfg) (entries : List PublicSourceEntry) :
    (publicSourceSyncRechecks live entries).model = [] := by
  unfold publicSourceSyncRechecks
  induction entries with
  | nil => rfl
  | cons e rest ih => rcases e with _ | _ | _ <;> exact ih

/-- A source check accepts no send. -/
theorem publicSourceSyncRechecks_sends (live : UdpLiveCfg) (entries : List PublicSourceEntry) :
    (publicSourceSyncRechecks live entries).sends = [] := by
  unfold publicSourceSyncRechecks
  induction entries with
  | nil => rfl
  | cons e rest ih => rcases e with _ | _ | _ | ⟨_ | _ | _, _⟩ <;> exact ih

end StackGlue.Poll

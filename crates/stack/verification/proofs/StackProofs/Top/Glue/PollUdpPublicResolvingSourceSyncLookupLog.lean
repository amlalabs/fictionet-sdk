import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressOutcome

/-! # What the public log gains when a report is handed up, a lookup fails, or the sources are checked -/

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

/-- The entries that stop waiting when `token` fails. -/
def publicSourceLookupFailures (entries : List PublicSourceEntry) (token : U128) : PublicUdpLog :=
  (entries.filter fun e => decide (e.wait = .resolving token)).map fun e => .lookup (.failed e.occ token)

theorem publicSourceLookupFailures_quiet (entries : List PublicSourceEntry) (token : U128) :
    (publicSourceLookupFailures entries token).model = [] ∧ (publicSourceLookupFailures entries token).sends = [] := by
  unfold publicSourceLookupFailures
  constructor <;> induction entries.filter _ with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- The source check of the queued wildcard `t`. -/
def coldWildcardRecheckEvent (live : UdpLiveCfg) (t : ColdWildcardTracked) : ColdWildcardEvent :=
  if coldWildcardFallbackOk t.occ.family live.s4 live.s6 then .syncPromoteHeld t.occ t.pos live
  else match t.check with
    | .Unchecked => .syncStayUnchecked t.occ t.pos live
    | _ => .syncLoseFallback t.occ t.pos live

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

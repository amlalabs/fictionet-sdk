import StackProofs.Top.Glue.PollUdpColdWildcardManySizeDrops
import StackProofs.Top.Glue.PollUdpRetainedBundleDrain

/-! # Queued cold UDP wildcards between a source change and its check

`sync_sockets_slow` writes the host's sources, drains the owed send errors,
writes the size limits, drains again, and only then checks the sources of queued
packets. `ColdWildcardManyPendingSync` is the many-wildcard state in between,
each tracker's phase as it was stored.

Native code has one `send_error` slot. `refusal` names the tracked wildcard whose
refusal is in it, if it is one: from the IP layer, or, with `send_error_at = UNFIT`,
because the wildcard did not fit (`ColdWildcardManySizeMode.unfitWildcard`).

With nothing tracked this is the ordinary retained state
(`coldWildcardManySizeMode_nil_iff`, `coldWildcardManyPendingSync_nil_iff`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManySizeState

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- Who the native `send_error` slot belongs to while the wildcards `tracked`
are queued. A dropped entry that did not fit has left its queue; the ordinary
run still holds an ordinary one until the pull reports it. -/
inductive ColdWildcardManySizeMode (mem : memory.Memory UM U P Rows Addr)
    (c : Cfg) (u : UdpState) (q : Udp.Host.RunWithResolution) (ups : List Up')
    (n : Usize) (tagged : List (Usize × Udp.Host.PendingSend))
    (tracked : List ColdWildcardTracked) :
    Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal) → Prop where
  | normal {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
      (notUnfit : u.send_error = none ∨ u.send_error_at ≠ UNFIT)
      (body : ColdWildcardManyBody mem c u q ups n tagged tracked refusal) :
      ColdWildcardManySizeMode mem c u q ups n tagged tracked refusal
  | unfitOrdinary (st : StagedUnfit c q tagged)
      (err : u.send_error = some st.refusal)
      (atUnfit : u.send_error_at = UNFIT)
      (errsEmpty : q.udp.errors = [])
      (agrees : q.agrees)
      (queueMap : tagged.map Prod.snd = q.pending)
      (body : ColdWildcardManyBody mem c { u with send_error := none } st.poppedRun ups n
        (st.pre ++ st.post) tracked none) :
      ColdWildcardManySizeMode mem c u q ups n tagged tracked none
  | unfitWildcard (occ : ColdWildcardOccurrence) (lim : U32)
      (err : u.send_error = some (.TooLarge lim))
      (atUnfit : u.send_error_at = UNFIT)
      (body : ColdWildcardManyBody mem c { u with send_error := none } q ups n tagged tracked none) :
      ColdWildcardManySizeMode mem c u q ups n tagged tracked (some (occ, .TooLarge lim))

/-- The new sources are written and the queued packets' checks are still the old
ones: `raw4`, `raw6`, and `targetAddrs` are the new values. -/
structure ColdWildcardManyPendingSync (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (u : UdpState)
    (l : List RetainedUdpEvent) (h : List UdpPullHistoryItem)
    (q : RunWithConfig) (tagged : List (Usize × Udp.Host.PendingSend))
    (tracked : List ColdWildcardTracked)
    (refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal))
    (raw4 : U32) (raw6 : U128) (targetAddrs : UdpEffect.AddressLists) : Prop where
  run : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q
  kept : Kept (retainedUdpForm facts₀ c₀) udpPullReading l h
  pending : ∃ pend : PendingSourceCheck mem c₀ u q,
    pend.raw4 = raw4 ∧ pend.raw6 = raw6 ∧ pend.targetAddrs = targetAddrs ∧
    ColdWildcardManySizeMode mem (cfgWithLive c₀ q.live)
      { u with source4 := pend.old4, source6 := pend.old6, addresses := pend.oldAddrs }
      q.res (ups (projectUdpHistory h)) n tagged tracked refusal

/-- The native result of `set_sizes`, by the one `send_error` slot: at most one
entry goes, the first head that does not fit, and only when the slot was free. -/
inductive ColdWildcardManySizeOutcome (mem : memory.Memory UM U P Rows Addr)
    (s s' : UdpState) (z4 z6 n : Usize) (tracked : List ColdWildcardTracked)
    (refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)) :
    List ColdWildcardManyDrop → List ColdWildcardTracked →
    Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal) → Prop where
  /-- The slot still holds an earlier error: nothing is looked at. -/
  | occupied (taken : s.send_error ≠ none)
      (frame : s' = { s with size4_max := z4, size6_max := z6 }) :
      ColdWildcardManySizeOutcome mem s s' z4 z6 n tracked refusal [] tracked refusal
  /-- Every head fits. -/
  | allFit (free : s.send_error = none)
      (fit : AllFrontsFitBelow mem s.rows z4 z6 n)
      (frame : s' = { s with size4_max := z4, size6_max := z6 }) :
      ColdWildcardManySizeOutcome mem s s' z4 z6 n tracked refusal [] tracked none
  /-- One head went and its refusal fills the slot, so the pass stops there. -/
  | dropped (d : ColdWildcardManyDrop) (tracked' : List ColdWildcardTracked) (lim : U32)
      (free : s.send_error = none) (inside : d.slot.val < n.val)
      (earlierFit : AllFrontsFitBelow mem s.rows z4 z6 d.slot)
      (gone : ColdWildcardDropAt mem z4 z6 s.rows tracked d s'.rows tracked')
      (report : d.report = .Sent (.Refused .DoesNotFit))
      (frame : s' = { s with
        size4_max := z4, size6_max := z6, rows := s'.rows,
        send_error := some (.TooLarge lim), send_error_at := UNFIT }) :
      ColdWildcardManySizeOutcome mem s s' z4 z6 n tracked refusal [d] tracked'
        (d.occ.map fun occ => (occ, .TooLarge lim))

/-- The report in the `send_error` slot, with the wildcard it is for. -/
def coldWildcardOwed (u : UdpState)
    (refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)) :
    List (Ab × Option ColdWildcardOccurrence) :=
  match u.send_error with
  | none => []
  | some why =>
    [(if u.send_error_at = UNFIT then .Sent (.Refused .DoesNotFit)
      else .IpResult (some u.send_error_at) (.Refused why), refusal.map Prod.fst)]

/-- The reports that belong to ordinary packets. The ordinary history holds
these; a wildcard's refusal is not one of its events. -/
def coldWildcardOrdinaryReports (reports : List (Ab × Option ColdWildcardOccurrence)) : List Ab :=
  (reports.filter fun r => r.2.isNone).map Prod.fst

/-! ## Nothing tracked -/

theorem coldWildcardManySizeMode_nil_iff {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {u : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} :
    ColdWildcardManySizeMode mem c u q ups n tagged [] none ↔
      RetainedUdpSizeMode mem c u q ups n tagged := by
  constructor
  · intro mode
    cases mode with
    | normal notUnfit body => exact .normal notUnfit (coldWildcardManyBody_nil_iff.mp body)
    | unfitOrdinary st err atUnfit errs agrees queueMap body =>
      exact .unfit st err atUnfit errs agrees queueMap (coldWildcardManyBody_nil_iff.mp body)
  · intro mode
    cases mode with
    | normal notUnfit body => exact .normal notUnfit (coldWildcardManyBody_nil_iff.mpr body)
    | unfit st err atUnfit errs agrees queueMap body =>
      exact .unfitOrdinary st err atUnfit errs agrees queueMap (coldWildcardManyBody_nil_iff.mpr body)

/-- With nothing tracked and no wildcard refusal in the slot, this is the
ordinary retained state before its source check. -/
theorem coldWildcardManyPendingSync_nil_iff {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {raw4 : U32} {raw6 : U128} {targetAddrs : UdpEffect.AddressLists} :
    ColdWildcardManyPendingSync mem c₀ facts₀ n u l h q tagged [] none raw4 raw6 targetAddrs ↔
      RetainedUdpSyncRel mem c₀ facts₀ n u l h q tagged ∧
      HasRetainedPendingSources mem c₀ u q (ups (projectUdpHistory h)) n tagged raw4 raw6 targetAddrs := by
  constructor
  · rintro ⟨run, kept, p, h4, h6, ha, mode⟩
    have mode := coldWildcardManySizeMode_nil_iff.mp mode
    exact ⟨⟨run, kept, .pendingCheck p mode⟩, p, h4, h6, ha, mode⟩
  · rintro ⟨rel, p, h4, h6, ha, mode⟩
    exact ⟨rel.run, rel.kept, p, h4, h6, ha, coldWildcardManySizeMode_nil_iff.mpr mode⟩

end ColdWildcardManySizeState

#print axioms coldWildcardManySizeMode_nil_iff
#print axioms coldWildcardManyPendingSync_nil_iff

end StackGlue.Poll

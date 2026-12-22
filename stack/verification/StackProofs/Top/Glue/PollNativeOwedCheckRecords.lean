import StackProofs.Top.Glue.PollNativeOwedJournal
import StackProofs.Top.Glue.PollNativeIpAdmissionConfigure
import StackProofs.Top.Glue.PollNativeIpAdmissionSetAnyIp
import StackProofs.Top.Glue.PollNativeIpAdmissionMeaning
import IpLayer.Lemmas.Reroute

/-! The native check record for each retained owed-frame occurrence. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerReroute
open FictionetSpec.Ip (natBytes)
open FictionetSpec.Ip.Host (PathKey)
open StackEffect.Tx (ipMem)
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

structure NativeOwedRerouteRecord where
  view : IpAdmissionView
  key : PathKey
  gateway : U32

structure NativeOwedCheckRecord where
  id : Nat
  view : IpAdmissionView
  clock : U64
  input : StackBoundary.Frame
  reroutes : List NativeOwedRerouteRecord

noncomputable def NativeOwedCheckRecord.readBack (record : NativeOwedCheckRecord) :
    Option StackBoundary.Frame :=
  record.reroutes.foldl (fun packet stage =>
    packet.map (rerouteFrame stage.key (natBytes 4 stage.gateway.val)))
    (record.view.recheckBoth record.clock record.input)

def NativeOwedCheckRecord.Checks (record : NativeOwedCheckRecord)
    (entry : Nat × StackBoundary.Frame) : Prop :=
  record.id = entry.1 ∧ record.readBack = some entry.2

/-- The certificates follow the current physical FIFO, with one check per
pending occurrence. They retain the earlier check's time when no check runs. -/
structure NativeOwedCheckedQueue (Kind : Type) where
  journal : NativeOwedJournal Kind
  checks : List NativeOwedCheckRecord
  aligned : List.Forall₂ NativeOwedCheckRecord.Checks checks journal.pending

namespace NativeOwedCheckedQueue

variable {Kind : Type}

private def checkedSurvivors (view : IpAdmissionView) (clock : U64)
    (pending : List (Nat × StackBoundary.Frame)) : List NativeOwedCheckRecord :=
  pending.filterMap fun entry =>
    (view.recheckBoth clock entry.2).map fun _ => ⟨entry.1, view, clock, entry.2, []⟩

private theorem checkedSurvivors_aligned (view : IpAdmissionView) (clock : U64)
    (pending : List (Nat × StackBoundary.Frame)) :
    List.Forall₂ NativeOwedCheckRecord.Checks (checkedSurvivors view clock pending)
      (IpAdmissionView.survivors (view.recheckBoth clock) pending) := by
  induction pending with
  | nil => exact .nil
  | cons entry tail ih =>
    cases checked : view.recheckBoth clock entry.2 with
    | none =>
      simpa only [checkedSurvivors, IpAdmissionView.survivors, List.filterMap_cons,
        checked, Option.map_none] using ih
    | some frame =>
      have reading : NativeOwedCheckRecord.Checks ⟨entry.1, view, clock, entry.2, []⟩ (entry.1, frame) :=
        ⟨rfl, checked⟩
      simpa only [checkedSurvivors, IpAdmissionView.survivors, List.filterMap_cons,
        checked, Option.map_some] using List.Forall₂.cons reading ih

private theorem checkedSurvivors_order (view : IpAdmissionView) (clock : U64)
    (pending : List (Nat × StackBoundary.Frame)) :
    ((IpAdmissionView.survivors (view.recheckBoth clock) pending).map owedOccurrenceWire).Sublist
      (pending.map owedOccurrenceWire) := by
  induction pending with
  | nil => exact .slnil
  | cons entry tail ih =>
    cases checked : view.recheckBoth clock entry.2 with
    | none =>
      simp only [IpAdmissionView.survivors, List.filterMap_cons, checked, Option.map_none, List.map_cons]
        at ih ⊢
      exact .cons _ ih
    | some frame =>
      obtain ⟨bytes, tos⟩ := IpAdmissionView.recheckBoth_keeps checked
      simp only [IpAdmissionView.survivors, List.filterMap_cons, checked, Option.map_some, List.map_cons,
        owedOccurrenceWire, bytes, tos] at ih ⊢
      exact .cons_cons _ ih

/-- Rebuild the annotation for a full native two-family check. Its caller
supplies the literal native readback of the resulting queue. -/
def afterFullCheck (current : NativeOwedCheckedQueue Kind) (view : IpAdmissionView) (clock : U64) :
    NativeOwedCheckedQueue Kind :=
  let pending := current.journal.pending
  ⟨current.journal.withSurvivors (IpAdmissionView.survivors (view.recheckBoth clock) pending)
      (checkedSurvivors_order view clock pending),
    checkedSurvivors view clock pending, checkedSurvivors_aligned view clock pending⟩

/-- The actual accepted configure has precisely the queue annotated from its
returned reading and the clock of its native checks. -/
theorem configure (current : NativeOwedCheckedQueue Kind) {before out : Stack R MB}
    {v4 : Array Cidr4 8#usize} {n4 : Usize} {v6 : Array Cidr6 8#usize} {n6 : Usize}
    {routing : fictionet_layer_ip.given.Routing} (laws : MemLaws (ipMem R MB)) (fits6 : before.ip.host.v6_len.val ≤ 4)
    (reached : current.journal.At before.ip)
    (countBound : before.ip.host.icmp.count.val + before.ip.host.icmp.count.val ≤ Usize.max)
    (ran : Stack.configure before v4 n4 v6 n6 routing = ok (true, out)) :
    (current.afterFullCheck (ipAdmissionView out.ip.host)
      (core.cmp.impls.OrdU64.max before.last_now before.ip.host.now)).journal.At out.ip := by
  obtain ⟨_, _, _, _, _, _, _, _, _, returned⟩ :=
    stack_configure_admission laws fits6 current.journal.pending reached countBound ran
  exact returned

/-- The literal set-any-IP transition checks both families using the new flag.
The annotation has the returned reading at the actual recheck time. -/
theorem setAnyIp (current : NativeOwedCheckedQueue Kind) {before out : Stack R MB}
    {enabled : Bool} (laws : MemLaws (ipMem R MB))
    (fits4 : before.ip.host.v4_len.val ≤ 4) (fits6 : before.ip.host.v6_len.val ≤ 4)
    (reached : current.journal.At before.ip)
    (countBound : before.ip.host.icmp.count.val + before.ip.host.icmp.count.val ≤ Usize.max)
    (ran : Stack.set_any_ip before enabled = ok out) :
    (current.afterFullCheck (ipAdmissionView out.ip.host)
      (core.cmp.impls.OrdU64.max before.last_now before.ip.host.now)).journal.At out.ip := by
  exact (stack_set_any_ip_admission laws fits4 fits6 current.journal.pending reached countBound ran).2.2

private theorem appendCheck {checks : List NativeOwedCheckRecord} {pending : List (Nat × StackBoundary.Frame)}
    {record : NativeOwedCheckRecord} {entry : Nat × StackBoundary.Frame}
    (aligned : List.Forall₂ NativeOwedCheckRecord.Checks checks pending)
    (checked : record.Checks entry) :
    List.Forall₂ NativeOwedCheckRecord.Checks (checks ++ [record]) (pending ++ [entry]) := by
  induction aligned with
  | nil => exact .cons checked .nil
  | cons related _ ih => exact .cons related ih

/-- A writer that adds a packet records its own reading and native clock.
Existing checks are unchanged, including on a full-ring/no-append return. -/
theorem writer (current : NativeOwedCheckedQueue Kind) (kind : Kind)
    {before after : StackEffect.StackIp R MB} {view : IpAdmissionView} {about : StackBoundary.Frame → Prop}
    (reached : current.journal.At before)
    (countBound : before.host.icmp.count.val + before.host.icmp.count.val ≤ Usize.max)
    (ran : IpAdmissionMade (ipMem R MB) view about before.host after.host) :
    current.journal.At after ∨
      ∃ packet, ∃ next : NativeOwedCheckedQueue Kind,
        next.journal.At after ∧ about packet ∧
        next.journal.births = current.journal.births ++ [⟨kind, before.host.now, packet⟩] ∧
        next.journal.consumed = current.journal.consumed ∧
        next.journal.pending = current.journal.pending ++ [(current.journal.births.length, packet)] ∧
        next.checks = current.checks ++ [⟨current.journal.births.length, view, before.host.now, packet, []⟩] := by
  rcases current.journal.of_writer kind reached countBound ran with same |
    ⟨packet, journal, returned, witnessed, checked, births, consumed, pending⟩
  · exact Or.inl same
  · let record : NativeOwedCheckRecord := ⟨current.journal.births.length, view, before.host.now, packet, []⟩
    have aligned : List.Forall₂ NativeOwedCheckRecord.Checks (current.checks ++ [record]) journal.pending := by
      rw [pending]
      exact appendCheck current.aligned ⟨rfl, checked⟩
    exact Or.inr ⟨packet, ⟨journal, current.checks ++ [record], aligned⟩,
      returned, witnessed, births, consumed, pending, rfl⟩

/-- The checked record returned by a native head callback is the one at the
selected FIFO occurrence. The other annotations follow the unchanged tail. -/
theorem of_head (current : NativeOwedCheckedQueue Kind) (after : NativeOwedJournal Kind)
    {hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)}
    {id : Nat} {packet : StackBoundary.Frame} {rest : List (Nat × StackBoundary.Frame)}
    (selected : NativeOwedHead current.journal.pending hd id packet rest)
    (remaining : after.pending = rest) :
    ∃ record tail, current.checks = record :: tail ∧ record.Checks (id, packet) ∧
      List.Forall₂ NativeOwedCheckRecord.Checks tail after.pending := by
  have aligned := current.aligned
  rw [selected.selected] at aligned
  cases checksEq : current.checks with
  | nil =>
    rw [checksEq] at aligned
    cases aligned
  | cons record tail =>
    rw [checksEq] at aligned
    cases aligned with
    | cons checked later =>
      exact ⟨record, tail, rfl, checked, remaining.symm ▸ later⟩

end NativeOwedCheckedQueue
end StackGlue.Poll

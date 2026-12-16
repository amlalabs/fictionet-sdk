import StackProofs.Top.Glue.PollNativeOwedCheckRecordsV6

/-! The original owed identity through a literal IPv4 reroute ring pass. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerWire IpLayerQueue IpLayerReroute
open StackEffect.Tx (ipMem)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

namespace NativeOwedRerouteRecord

noncomputable def frame (decision : NativeOwedRerouteRecord) :
    StackBoundary.Frame → StackBoundary.Frame :=
  rerouteFrame decision.key (natBytes 4 decision.gateway.val)

end NativeOwedRerouteRecord

namespace NativeOwedCheckRecord

/-- Record this operation only for an occurrence the actual path pass touches.
The previous source check remains in the certificate. -/
noncomputable def afterReroute (previous : NativeOwedCheckRecord)
    (decision : NativeOwedRerouteRecord) : NativeOwedCheckRecord :=
  match previous.readBack with
  | some packet =>
    if OnPath4 packet decision.key then
      { previous with reroutes := previous.reroutes ++ [decision] }
    else previous
  | none => previous

theorem afterReroute_checks {previous : NativeOwedCheckRecord} {entry : Nat × StackBoundary.Frame}
    (checked : previous.Checks entry) (decision : NativeOwedRerouteRecord) :
    (previous.afterReroute decision).Checks (entry.1, decision.frame entry.2) := by
  obtain ⟨id, read⟩ := checked
  by_cases matched : OnPath4 entry.2 decision.key
  · unfold afterReroute
    simp only [read, ite_eq_left matched]
    refine ⟨id, ?_⟩
    unfold readBack at read ⊢
    rw [List.foldl_append, read]
    rfl
  · unfold afterReroute
    simp only [read, ite_eq_right matched]
    exact ⟨id, by rw [NativeOwedRerouteRecord.frame, rerouteFrame_of_not _ _ _ matched]; exact read⟩

end NativeOwedCheckRecord

namespace NativeOwedCheckedQueue

variable {Kind : Type}

private noncomputable def reroutesPending (decision : NativeOwedRerouteRecord)
    (pending : List (Nat × StackBoundary.Frame)) : List (Nat × StackBoundary.Frame) :=
  pending.map fun entry => (entry.1, decision.frame entry.2)

private theorem reroutesPending_wire (decision : NativeOwedRerouteRecord)
    (pending : List (Nat × StackBoundary.Frame)) :
    (reroutesPending decision pending).map owedOccurrenceWire = pending.map owedOccurrenceWire := by
  simp only [reroutesPending, List.map_map, Function.comp_def, owedOccurrenceWire,
    NativeOwedRerouteRecord.frame, rerouteFrame_bytes, rerouteFrame_tos]
  rfl

private theorem reroutes_aligned (decision : NativeOwedRerouteRecord)
    {checks : List NativeOwedCheckRecord} {pending : List (Nat × StackBoundary.Frame)}
    (aligned : List.Forall₂ NativeOwedCheckRecord.Checks checks pending) :
    List.Forall₂ NativeOwedCheckRecord.Checks (checks.map (·.afterReroute decision))
      (reroutesPending decision pending) := by
  induction aligned with
  | nil => exact .nil
  | cons checked _ ih => exact .cons (NativeOwedCheckRecord.afterReroute_checks checked decision) ih

/-- The pointwise native reroute keeps every existing ordinal and original
wire token in the same FIFO position. -/
noncomputable def afterReroute (current : NativeOwedCheckedQueue Kind) (decision : NativeOwedRerouteRecord) :
    NativeOwedCheckedQueue Kind :=
  ⟨current.journal.withSurvivors (reroutesPending decision current.journal.pending) (by
      rw [reroutesPending_wire]),
    current.checks.map (·.afterReroute decision), reroutes_aligned decision current.aligned⟩

/-- A different IPv4 path or IPv6 packet keeps precisely its latest record. -/
theorem other_record_kept (current : NativeOwedCheckedQueue Kind) (decision : NativeOwedRerouteRecord)
    {record : NativeOwedCheckRecord} {id : Nat} {packet : StackBoundary.Frame}
    (present : record ∈ current.checks) (checked : record.Checks (id, packet))
    (other : ¬ OnPath4 packet decision.key) :
    record ∈ (current.afterReroute decision).checks := by
  apply List.mem_map.mpr
  refine ⟨record, present, ?_⟩
  unfold NativeOwedCheckRecord.afterReroute
  simp only [checked.2, ite_eq_right other]

/-- A touched occurrence appends this hop decision to its own prior checks. -/
theorem path_record_updated (current : NativeOwedCheckedQueue Kind) (decision : NativeOwedRerouteRecord)
    {record : NativeOwedCheckRecord} {id : Nat} {packet : StackBoundary.Frame}
    (present : record ∈ current.checks) (checked : record.Checks (id, packet))
    (onPath : OnPath4 packet decision.key) :
    { record with reroutes := record.reroutes ++ [decision] } ∈ (current.afterReroute decision).checks := by
  apply List.mem_map.mpr
  refine ⟨record, present, ?_⟩
  unfold NativeOwedCheckRecord.afterReroute
  simp only [checked.2, ite_eq_left onPath]

/-- An actual native reroute4 call reassigns the stored hop for exactly the
matching stable IDs. The caller supplies the enclosing stage's actual host. -/
theorem reroute4 (current : NativeOwedCheckedQueue Kind)
    {before : StackEffect.StackIp R MB} {after : StackDifftest.StackHost R MB}
    (laws : MemLaws (ipMem R MB)) (src dst : U32) (tos : U8) (gateway : U32)
    (reached : current.journal.At before)
    (countBound : before.host.icmp.count.val + before.host.icmp.count.val ≤ Usize.max)
    (ran : icmp.Icmp.reroute4 (ipMem R MB) before.host.icmp src dst tos gateway = ok after.icmp) :
    let decision : NativeOwedRerouteRecord :=
      ⟨ipAdmissionView before.host, ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩, gateway⟩
    (current.afterReroute decision).journal.At { before with host := after } := by
  intro decision
  obtain ⟨ring, update⟩ :=
    reroute4_spec (ipMem R MB) laws before.host.icmp _ src dst tos gateway reached countBound
  have sameRing := Result.ok.injEq.mp (ran.symm.trans update.run)
  change Owes (ipMem R MB) after.icmp ((reroutesPending decision current.journal.pending).map Prod.snd)
  rw [sameRing]
  simpa only [reroutesPending, List.map_map, Function.comp_def, decision,
    NativeOwedRerouteRecord.frame] using update.owes

end NativeOwedCheckedQueue
end StackGlue.Poll

import StackProofs.Top.Glue.PollNativeOwedCheckRecords

/-! Preserve the last IPv4 check through the actual IPv6 address recheck. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerDropTo
open StackEffect.Tx (ipMem)
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll.NativeOwedCheckedQueue

variable {R MB : Usize} {Kind : Type}

private noncomputable def refreshed6 (view : IpAdmissionView) (clock : U64)
    (checks : List NativeOwedCheckRecord) : List NativeOwedCheckRecord :=
  checks.filterMap fun previous =>
    previous.readBack.bind fun prior =>
      if prior.nextHop.length = 4 then some previous
      else (view.recheck6 clock prior).map fun _ => ⟨previous.id, view, clock, prior, []⟩

private theorem refreshed6_aligned (view : IpAdmissionView) (clock : U64)
    {checks : List NativeOwedCheckRecord} {pending : List (Nat × StackBoundary.Frame)}
    (previous : List.Forall₂ NativeOwedCheckRecord.Checks checks pending) :
    List.Forall₂ NativeOwedCheckRecord.Checks (refreshed6 view clock checks)
      (IpAdmissionView.survivors (view.recheck .V6 clock) pending) := by
  induction previous with
  | nil => exact .nil
  | @cons old entry oldTail pendingTail recorded _ ih =>
    obtain ⟨id, checked⟩ := recorded
    by_cases ipv4 : entry.2.nextHop.length = 4
    · simpa only [refreshed6, IpAdmissionView.survivors, List.filterMap_cons, checked,
        Option.bind_some, IpAdmissionView.recheck, ipv4, ite_true, Option.map_some] using
        List.Forall₂.cons (show old.Checks entry from ⟨id, checked⟩) ih
    · cases checked6 : view.recheck6 clock entry.2 with
      | none =>
        simpa only [refreshed6, IpAdmissionView.survivors, List.filterMap_cons, checked,
          Option.bind_some, IpAdmissionView.recheck, ipv4, ite_false, checked6, Option.map_none] using ih
      | some frame =>
        have nextCheck : (NativeOwedCheckRecord.mk old.id view clock entry.2 []).Checks (entry.1, frame) := by
          exact ⟨id, by simpa only [NativeOwedCheckRecord.readBack, List.foldl_nil, IpAdmissionView.recheckBoth, ipv4, ite_false] using checked6⟩
        simpa only [refreshed6, IpAdmissionView.survivors, List.filterMap_cons, checked,
          Option.bind_some, IpAdmissionView.recheck, ipv4, ite_false, checked6, Option.map_some] using
          List.Forall₂.cons nextCheck ih

private theorem survivors6_order (view : IpAdmissionView) (clock : U64)
    (pending : List (Nat × StackBoundary.Frame)) :
    ((IpAdmissionView.survivors (view.recheck .V6 clock) pending).map owedOccurrenceWire).Sublist
      (pending.map owedOccurrenceWire) := by
  induction pending with
  | nil => exact .slnil
  | cons entry tail ih =>
    cases selected : view.recheck .V6 clock entry.2 with
    | none =>
      simp only [IpAdmissionView.survivors, List.filterMap_cons, selected, Option.map_none, List.map_cons]
        at ih ⊢
      exact .cons _ ih
    | some frame =>
      have kept : owedOccurrenceWire (entry.1, frame) = owedOccurrenceWire entry := by
        change (if entry.2.nextHop.length = 4 then some entry.2
          else view.recheck6 clock entry.2) = some frame at selected
        split at selected
        · have same := Option.some.inj selected
          rw [← same]
        · obtain ⟨_, _, _, _, _, rfl⟩ := (view.recheck6_iff clock entry.2 frame).mp selected
          rfl
      simp only [IpAdmissionView.survivors, List.filterMap_cons, selected, Option.map_some,
        List.map_cons, kept] at ih ⊢
      exact .cons_cons _ ih

/-- Only entries in the checked family receive a new certificate. -/
noncomputable def afterV6Check (current : NativeOwedCheckedQueue Kind) (view : IpAdmissionView) (clock : U64) :
    NativeOwedCheckedQueue Kind :=
  let pending := current.journal.pending
  ⟨current.journal.withSurvivors (IpAdmissionView.survivors (view.recheck .V6 clock) pending)
      (survivors6_order view clock pending), refreshed6 view clock current.checks,
    refreshed6_aligned view clock current.aligned⟩

/-- An IPv4 occurrence keeps its exact prior certificate through the V6 pass. -/
theorem v4_record_kept (current : NativeOwedCheckedQueue Kind) (view : IpAdmissionView) (clock : U64)
    {record : NativeOwedCheckRecord} {id : Nat} {frame : StackBoundary.Frame}
    (present : record ∈ current.checks) (checked : record.Checks (id, frame))
    (ipv4 : frame.nextHop.length = 4) :
    record ∈ (current.afterV6Check view clock).checks := by
  apply List.mem_filterMap.mpr
  refine ⟨record, present, ?_⟩
  rw [checked.2, Option.bind_some, ite_eq_left ipv4]

/-- The run of apply6 has an actual empty skip, or an actual recheck with a
named installed state and a view reading the exact state that was checked. -/
theorem apply6 (current : NativeOwedCheckedQueue Kind) {before after : StackEffect.StackIp R MB}
    (laws : MemLaws (ipMem R MB)) (fits4 : before.host.v4_len.val ≤ 4) (now : U64)
    (reached : current.journal.At before)
    (countBound : before.host.icmp.count.val + before.host.icmp.count.val ≤ Usize.max)
    (ran : Ip.apply6 (ipMem R MB) before now = ok after) :
    (before.host.icmp.len = 0#usize ∧ current.journal.At after) ∨
    ∃ (routed rechecked : StackDifftest.StackHost R MB),
      routed.icmp = before.host.icmp ∧ routed.icmp.len ≠ 0#usize ∧
      Host.revalidate_owed (ipMem R MB) routed now .V6 = ok rechecked ∧
      after.host.icmp = rechecked.icmp ∧
      (current.afterV6Check (ipAdmissionView routed)
        (core.cmp.impls.OrdU64.max now routed.now)).journal.At after := by
  obtain ⟨preferred, installed, prefers, installs, queue, revalidation⟩ :=
    native_apply6_owed_stages (ipMem R MB) now ran
  let routed : StackDifftest.StackHost R MB := { installed with
    config := { installed.config with
      gateway6 := if installed.six.gateway != 0#u128 then installed.six.gateway else installed.six.router }
    last6 := (0#u128, 0#u128, none), last6_until := core.num.U64.MAX }
  have routedQueue : routed.icmp = before.host.icmp := queue
  rcases revalidation with ⟨empty, same⟩ | ⟨nonempty, checked, recheck, same⟩
  · change routed.icmp.len = 0#usize at empty
    change after.host.icmp = routed.icmp at same
    rw [routedQueue] at empty
    exact Or.inl ⟨empty, by show Owes _ _ _; rw [same, routedQueue]; exact reached⟩
  · have old4 := congrArg (fun host : StackDifftest.StackHost R MB => host.v4_len)
      (native_hold6_address_frame (ipMem R MB) prefers)
    have installed4 := congrArg (fun host : StackDifftest.StackHost R MB => host.v4_len)
      (native_hold6_address_frame (ipMem R MB) installs)
    have routed4 : routed.v4_len.val ≤ 4 := by
      change installed.v4_len.val ≤ 4
      rw [show installed.v4_len = preferred.v4_len from installed4,
        show preferred.v4_len = before.host.v4_len from old4]
      exact fits4
    have routed6 : routed.v6_len.val ≤ 4 := by
      change installed.v6_len.val ≤ 4
      exact native_hold6_fits (native_hold6_fits
        (host := { before.host with v6_len := 0#usize }) (Nat.zero_le 4) prefers) installs
    have reads := ipAdmissionView_reads routed routed4 routed6
    obtain ⟨returned, checkedRun, _, _, _, _, owesAfter, _⟩ :=
      reads.recheck_run laws now .V6 current.journal.pending
        (by rw [routedQueue]; exact reached) (by rw [routedQueue]; exact countBound)
    have returnedEq : returned = checked := Library.ok_inj (checkedRun.symm.trans recheck)
    subst returned
    refine Or.inr ⟨routed, checked, routedQueue, nonempty, recheck, same, ?_⟩
    show Owes _ after.host.icmp _
    rw [same]
    exact owesAfter

end StackGlue.Poll.NativeOwedCheckedQueue

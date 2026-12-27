import IpLayer.Top.ReasmKept
import IpLayer.Top.Routed.PrepareWaits

/-! # No reassembly is due, whatever IP sends next

`ReasmLater ip clock`: every reassembly IP holds ends after `clock`. It holds after `Ip::expire` (`RoutedAt.expire_later`)
and after `prepare` (`WaitsAfter.reasm_later`). No call that IP makes to send opens a reassembly, so each keeps it. The
rules then have none that is due (`ReasmLater.none_due`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerMoves IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines (callNow)

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {clock : Nat}

/-- Every slot in use is for a reassembly that ends after `clock`. -/
def ReasmLater (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (clock : Nat) : Prop :=
  ∀ i < ip.reasm.count.val, ∀ slot, SlotAt mem ip.reasm.slots i slot → slot.phase ≠ .Free →
    clock < slot.first.val + slot.timeout_ms.val

section Kept

variable (later : ReasmLater mem ip clock)
include later

private theorem ReasmLater.fewer (fewer : SlotsFewer mem ip.reasm ip'.reasm) : ReasmLater mem ip' clock := by
  intro i inside slot read used
  obtain ⟨old, was, same, live⟩ := fewer.kept i slot read
  rw [same.first, same.timeout]
  exact later i (fewer.count ▸ inside) old was (live used)

/-- A call that leaves the reassemblies alone. -/
theorem ReasmLater.same (reasm : ip'.reasm = ip.reasm) : ReasmLater mem ip' clock :=
  later.fewer (reasm ▸ .refl _)

theorem ReasmLater.expire (laws : MemLaws mem) (ran : Ip.expire mem ip now = ok ip') : ReasmLater mem ip' clock :=
  later.fewer (ip_expire_fewer laws ran)

theorem ReasmLater.prepare (laws : MemLaws mem) {o}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem ip now = ok (o, ip')) :
    ReasmLater mem ip' clock := later.fewer (prepare_fewer laws ran)

theorem ReasmLater.lower_progress
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem ip = ok ip') :
    ReasmLater mem ip' clock := by
  rcases IpEffect.ip_lower_progress_effect mem ip with same | cleared
  · cases Library.ok_inj (ran.symm.trans same); exact later
  · cases Library.ok_inj (ran.symm.trans cleared); exact later

theorem ReasmLater.deferred_for {retry : fictionet_core.layer.Retry}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for mem ip now retry = ok ip') :
    ReasmLater mem ip' clock := by
  obtain ⟨_, _, put, -, rfl⟩ := IpEffect.ip_deferred_for_effect ran
  obtain ⟨_, set, -⟩ := IpEffect.ip_deferred_effect mem ip now
  cases Library.ok_inj (put.symm.trans set)
  exact later

end Kept

section Rules

variable {c₀ : Config} {h : Hosted} {st : IpEvolvedState}

/-- Before the first deadline of the table every reassembly ends later: between two calls no slot is held. -/
private theorem RoutedAt.reasm_later (at_ : RoutedAt mem c₀ h ip st) (first : clock < ip.reasm.earliest.val) :
    ReasmLater mem ip clock := by
  rintro i inside slot ⟨slots, read, found⟩ used
  obtain ⟨_, table⟩ := at_.inv.reasm
  obtain ⟨_, octets, slices⟩ := table.wf.memSlices
  cases Library.ok_inj (read.symm.trans slices.slots_ref)
  obtain ⟨earliest, match_, -⟩ := table.matchSlices slots octets slices.slots_ref slices.memory_ref
  obtain ⟨short, rfl⟩ := List.getElem?_eq_some_iff.mp found
  have held := (slices.held_iff i inside).not.mpr (by rw [at_.inv.holdNone]; omega)
  have active : (slots.val[i]'short).phase.isActive = true := by
    cases phase : (slots.val[i]'short).phase <;> first | rfl | exact absurd phase used | exact absurd phase held
  obtain ⟨_, -, same⟩ := match_ i inside short active
  have least := minWake_le_mem _ _ (List.mem_take_iff_getElem.mpr ⟨i, lt_min inside short, rfl⟩) active
  have deadline := same.deadlineEq
  rw [same.firstEq, ← same.timeoutEq]
  unfold slotWake at least
  split at least <;> omega

/-- After `Ip::expire`. -/
theorem RoutedAt.expire_later (at_ : RoutedAt mem c₀ h ip st) (forward : ip.host.now.val ≤ (callNow now).val)
    (early : (callNow now).val < U64.max - 1) (ran : Ip.expire mem ip now = ok ip') :
    ReasmLater mem ip' (callNow now).val := by
  obtain ⟨_, _, _, run, expired⟩ := expire_routed at_ now forward
  cases Library.ok_inj (ran.symm.trans run)
  exact expired.at_.reasm_later (expired.earliest early)

/-- Where IP waits as after `prepare`. -/
theorem WaitsAfter.reasm_later {q : Whole.State} (waits : WaitsAfter mem ip q now) (at_ : RoutedAt mem c₀ h ip st) :
    ReasmLater mem ip (callNow now).val :=
  at_.reasm_later ((Nat.le_max_left _ _).trans_lt waits.reassembly)

/-- No reassembly of the rules is due. -/
theorem ReasmLater.none_due (later : ReasmLater mem ip clock) (at_ : RoutedAt mem c₀ h ip st) :
    ∀ e ∈ st.q.reasm, clock < e.2.deadline := by
  obtain ⟨_, table⟩ := at_.inv.reasm
  refine entries_not_due table fun slots read j below inside active => ?_
  exact later j below _ ⟨slots, read, List.getElem?_eq_getElem inside⟩ fun free => by rw [free] at active; cases active

end Rules

#print axioms RoutedAt.expire_later
#print axioms WaitsAfter.reasm_later
#print axioms ReasmLater.none_due

end IpLayerTop

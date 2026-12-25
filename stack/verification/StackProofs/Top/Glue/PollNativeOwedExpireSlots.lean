import StackProofs.Lemmas.StackMemory
import StackProofs.Effect.Tx.Memory
import FictionetLayerIp.Groups.reasm_Reassembly_recount_loop
import CoreProofs.Lemmas.Loop.Admissible
import Library
import FictionetLayerIp.Groups.Ip_end_slot
import FictionetLayerIp.Groups.Ip_expire_loop
import FictionetLayerIp.Groups.reasm_Reassembly_free

/-! The exact slot scan and timeout writer calls of native IP expiration. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open StackEffect (StackIp)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- An expired slot calls its family writer only when it is gathering and
has the first fragment. The writer sees the clock `moved` that `end_slot` installed (the later
of the host's clock and the call's time `clock`), the call's time, and the same reassembly value
that was read before freeing the slot. -/
inductive NativeOwedTimeoutWriter (before after : StackIp R MB) (at_ : Usize)
    (clock moved : U64) (slot : reasm.Slot) : Prop where
  | none
      (noWriter : ¬ (slot.phase = .Gathering ∧ 0#usize < slot.head))
      (host : after.host = { before.host with now := moved })
  | v4
      (gathering : slot.phase = .Gathering)
      (head : 0#usize < slot.head) (family : slot.key.version = .V4)
      (run : v4.timed_out (ipMem R MB) { before.host with now := moved } before.reasm at_ clock =
        ok after.host)
  | v6
      (gathering : slot.phase = .Gathering)
      (head : 0#usize < slot.head) (family : slot.key.version = .V6)
      (run : v6.timed_out (ipMem R MB) { before.host with now := moved } before.reasm at_ clock =
        ok after.host)

/-- The literal end-slot call reads one slot, chooses the exact writer
branch, and frees that slot in its returned state. -/
def NativeOwedEndSlot (before after : StackIp R MB) (at_ : Usize) (now : U64) : Prop :=
  ∃ clock moved slot,
    layer.call_time now = ok clock ∧
    (if clock > before.host.now then ok clock else ok before.host.now) = ok moved ∧
    reasm.Reassembly.slot (ipMem R MB) before.reasm at_ = ok slot ∧
    NativeOwedTimeoutWriter before after at_ clock moved slot ∧
    reasm.Reassembly.free (ipMem R MB) before.reasm at_ = ok after.reasm ∧
    after = { before with host := after.host, reasm := after.reasm }

theorem native_ip_end_slot_writer {before after : StackIp R MB} {at_ : Usize} {now : U64}
    (run : Ip.end_slot (ipMem R MB) before at_ now = ok after) :
    NativeOwedEndSlot before after at_ now := by
  unfold Ip.end_slot at run
  obtain ⟨clock, time, run⟩ := Library.bind_ok_inv run
  obtain ⟨moved, pick, run⟩ := Library.bind_ok_inv run
  obtain ⟨slot, read, run⟩ := Library.bind_ok_inv run
  obtain ⟨isGathering, phase, run⟩ := Library.bind_ok_inv run
  obtain ⟨host, writer, run⟩ := Library.bind_ok_inv run
  obtain ⟨freed, free, run⟩ := Library.bind_ok_inv run
  have state := Library.ok_inj run
  subst after
  have gathering : isGathering = true ↔ slot.phase = .Gathering := by
    cases status : slot.phase <;> rw [status] at phase <;>
      rw [← Library.ok_inj phase] <;> simp
  refine ⟨clock, moved, slot, time, pick, read, ?_, free, rfl⟩
  by_cases decision : (isGathering && (slot.head > 0#usize)) = true
  · rw [ite_eq_left decision] at writer
    simp only [Bool.and_eq_true] at decision
    have hasHead : 0#usize < slot.head := of_decide_eq_true decision.2
    cases family : slot.key.version with
    | V4 =>
      rw [family] at writer
      exact .v4 (gathering.mp decision.1) hasHead family writer
    | V6 =>
      rw [family] at writer
      exact .v6 (gathering.mp decision.1) hasHead family writer
  · rw [ite_eq_right decision] at writer
    refine .none (fun ⟨hp, hh⟩ => decision ?_) (Library.ok_inj writer).symm
    simp only [Bool.and_eq_true]
    exact ⟨gathering.mpr hp, decide_eq_true hh⟩

/-- The native scan advances one index at a time, using the actual returned
state of a timeout call as the input at the next index. A live slot keeps the
entire state unchanged, including the owed queue. -/
inductive NativeOwedExpireSlots (clock : U64) : Usize → StackIp R MB → StackIp R MB → Prop where
  | done {at_ : Usize} {s : StackIp R MB}
      (finished : ¬ at_ < s.reasm.count) :
      NativeOwedExpireSlots clock at_ s s
  | live {at_ next : Usize} {before after : StackIp R MB}
      (within : at_ < before.reasm.count)
      (check : reasm.Reassembly.expired (ipMem R MB) before.reasm at_ clock = ok false)
      (advance : at_ + 1#usize = ok next)
      (rest : NativeOwedExpireSlots clock next before after) :
      NativeOwedExpireSlots clock at_ before after
  | expired {at_ next : Usize} {before middle after : StackIp R MB}
      (within : at_ < before.reasm.count)
      (check : reasm.Reassembly.expired (ipMem R MB) before.reasm at_ clock = ok true)
      (endSlot : Ip.end_slot (ipMem R MB) before at_ clock = ok middle)
      (writer : NativeOwedEndSlot before middle at_ clock)
      (advance : at_ + 1#usize = ok next)
      (rest : NativeOwedExpireSlots clock next middle after) :
      NativeOwedExpireSlots clock at_ before after

/-- The scan keeps what the end of each expired slot keeps. -/
theorem NativeOwedExpireSlots.keeps {P : StackIp R MB → Prop} {clock : U64} {at_ : Usize} {before after : StackIp R MB}
    (steps : NativeOwedExpireSlots clock at_ before after)
    (step : ∀ {ip ip' : StackIp R MB} {i : Usize}, i < ip.reasm.count →
      Ip.end_slot (ipMem R MB) ip i clock = ok ip' → P ip → P ip')
    (start : P before) : P after := by
  induction steps with
  | done _ => exact start
  | live _ _ _ _ ih => exact ih start
  | expired within _ ended _ _ _ ih => exact ih (step within ended start)

private def expireLoopResult (ip : StackIp R MB) :=
  (ip.host, ip.reasm.memory, ip.reasm.slots, ip.reasm.count, ip.reasm.data_max, ip.reasm.holding,
    ip.reasm.earliest, ip.deferred_at, ip.retry, ip.failed_v6)

/-- Recover the ordered scan from the exact native loop result. -/
private theorem native_ip_expire_loop_slots (clock : U64) :
    ∀ (before : StackIp R MB) (at_ : Usize) res,
      Ip.expire_loop (ipMem R MB) before clock at_ = ok res →
      ∃ after, res = expireLoopResult after ∧ NativeOwedExpireSlots clock at_ before after := by
  apply Ip.expire_loop.fixpoint_induct (ipMem R MB) clock
    (motive := fun f => ∀ before at_ res, f before at_ = ok res →
      ∃ after, res = expireLoopResult after ∧ NativeOwedExpireSlots clock at_ before after)
  · exact Loop.answers_admissible2 _
  · intro f ih before at_ res run
    dsimp only at run
    split at run
    · rename_i within
      obtain ⟨due, check, run⟩ := Library.bind_ok_inv run
      obtain ⟨middle, step, run⟩ := Library.bind_ok_inv run
      obtain ⟨next, advance, run⟩ := Library.bind_ok_inv run
      obtain ⟨after, result, rest⟩ := ih middle next res run
      refine ⟨after, result, ?_⟩
      cases due with
      | false =>
        cases Library.ok_inj step
        exact .live within check advance rest
      | true => exact .expired within check step (native_ip_end_slot_writer step) advance rest
    · rename_i finished
      exact ⟨before, (Library.ok_inj run).symm, .done finished⟩

/-- A literal native expiry returns the endpoint of this same ordered scan,
at the actual call-normalized time. -/
theorem native_ip_expire_slots {before after : StackIp R MB} {now : U64}
    (run : Ip.expire (ipMem R MB) before now = ok after) :
    ∃ clock, layer.call_time now = ok clock ∧ NativeOwedExpireSlots clock 0#usize before after := by
  unfold Ip.expire at run
  obtain ⟨clock, time, run⟩ := Library.bind_ok_inv run
  obtain ⟨res, scanned, run⟩ := Library.bind_ok_inv run
  obtain ⟨reached, rfl, steps⟩ := native_ip_expire_loop_slots clock before 0#usize res scanned
  cases Library.ok_inj run
  exact ⟨clock, time, steps⟩

#print axioms native_ip_end_slot_writer
#print axioms native_ip_expire_slots

end StackGlue.Poll

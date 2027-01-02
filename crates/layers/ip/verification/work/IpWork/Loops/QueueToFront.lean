import CoreProofs.Lemmas.Loop.For
import FictionetLayerIpCounted.icmp_Icmp_slot
import IpWork.Waits

/-! # Work of moving the octets owed to the front, and of the slot for one more message -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted.icmp.Icmp

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {q next : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- The most work of one round of `move_to_front`. -/
noncomputable def slideRound : Nat := 1 + icmp.Icmp.place.cost + moveWork

theorem move_to_front_loop_work (waits : Waits mem q) (end_ i : Usize) :
    Bounded (move_to_front_loop mem q end_ i) ((q.len.val - i.val) * slideRound) := by
  generalize hk : q.len.val - i.val = k
  induction k using Nat.strong_induction_on generalizing q end_ i with
  | _ k ih =>
    subst hk
    rw [move_to_front_loop]
    bound_ite
    · have more : i.val < q.len.val := by scalar_tac
      obtain ⟨after, on, value⟩ := Loop.loopIndex_next i q.len more
      have move := fun at_ => move_message.work waits at_ at_ end_
      have later {at_ mid next cost} (run : (move_message mem q at_ at_ end_).run = ok ((mid, next), cost)) :
          Bounded (move_to_front_loop mem next mid after) ((q.len.val - after.val) * slideRound) := by
        obtain ⟨same, still⟩ := move_message_keeps run
        have len : next.len = q.len := by rw [same]
        simpa only [len] using ih _ (by rw [len]; omega) (still waits) mid after rfl
      clear ih
      rw [Counted.mul_step slideRound value more]
      generalize (q.len.val - after.val) * slideRound = rest at later ⊢
      unfold slideRound
      bound_walk_split
      bound_prep
      all_goals omega
    · bound_done

private theorem move_to_front_loop_keeps {end_ i : Usize} {out} {cost : Nat}
    (run : (move_to_front_loop mem q end_ i).run = ok (out, cost)) : ∃ queue bytes last,
      out = (queue, bytes, q.count, q.most, q.kept, q.limit, q.start, q.len, last) ∧
        (Waits mem q → Waits mem { q with queue, bytes }) := by
  generalize hk : q.len.val - i.val = k
  induction k using Nat.strong_induction_on generalizing q end_ i cost with
  | _ k ih =>
    subst hk
    rw [move_to_front_loop] at run
    split at run
    · have closer {after : Usize} (on : i + 1#usize = ok after) : q.len.val - after.val < q.len.val - i.val := by
        have := Counted.uscalar_add_ok on
        scalar_tac
      run_walk run
      obtain ⟨same, still⟩ := move_message_keeps (by assumption)
      rw [same] at run still
      obtain ⟨queue, bytes, last, rfl, again⟩ := ih _ (closer (by assumption)) run rfl
      exact ⟨queue, bytes, last, rfl, again ∘ still⟩
    · exact ⟨_, _, _, (Counted.run_pure_value_ok run).1, id⟩

private theorem move_to_front_keeps {cost : Nat} (run : (move_to_front mem q).run = ok (next, cost)) :
    Kept mem q next ∧ next.len = q.len := by
  unfold move_to_front at run
  run_walk run
  obtain ⟨_, _, _, same, still⟩ := move_to_front_loop_keeps (by assumption)
  cases same
  cases (Counted.run_pure_value_ok run).1
  exact ⟨⟨rfl, fun waits => ⟨waits.law, waits.fits, (still waits).short⟩⟩, rfl⟩

private theorem slid_keeps {p : Prop} [Decidable p] {cost : Nat}
    (run : (if p then move_to_front mem q else C.pure q).run = ok (next, cost)) : Kept mem q next ∧ next.len = q.len := by
  split at run
  · exact move_to_front_keeps run
  · cases (Counted.run_pure_value_ok run).1
    exact ⟨.refl, rfl⟩

/-- The most work of a slot in a ring that owes `len` messages. -/
noncomputable def slotBound (len : Nat) : Nat := 20 + len * slideRound

theorem slotBound_mono {n m : Nat} (le : n ≤ m) : slotBound n ≤ slotBound m := Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _

theorem slot.work (waits : Waits mem q) (len : Usize) : Bounded (slot mem q len) (slotBound q.len.val) := by
  have front : Bounded (move_to_front mem q) (1 + q.len.val * slideRound) := by
    have loop := move_to_front_loop_work waits 0#usize 0#usize
    rw [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] at loop
    unfold move_to_front
    bound_done
  unfold slot slotBound
  bound_done_split

/-- A slot is as long as the message it is for; the ring keeps the messages it had. -/
theorem slot_keeps {len : Usize} {place : Option (Slice U8)} {back} {cost : Nat}
    (run : (slot mem q len).run = ok ((place, back), cost)) :
    (∀ octets, place = some octets → octets.length = len.val) ∧ ∀ octets, Kept mem q (back octets) ∧ (back octets).len = q.len := by
  unfold slot at run
  run_walk run
  · cases (Counted.run_pure_value_ok run).1
    exact ⟨nofun, fun _ => ⟨.refl, rfl⟩⟩
  all_goals
    obtain ⟨kept, len⟩ := slid_keeps (by assumption)
    cases (Counted.run_pure_value_ok run).1
  · exact ⟨nofun, fun _ => ⟨kept, len⟩⟩
  · refine ⟨fun _ same => ?_, fun _ => ⟨kept.trans (.of_queue rfl rfl le_rfl), len⟩⟩
    have view := (Counted.len_index_mut_range' (by assumption)).1
    have stop := Counted.uscalar_add_ok (by assumption)
    cases same
    dsimp only at view
    omega

end fictionet_layer_ip.Counted.icmp.Icmp

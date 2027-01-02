import CoreProofs.Lemmas.Loop.For
import FictionetLayerIpCounted.Host_emit_icmp_at
import IpWork.Waits

/-! # Work of taking one owed message out of the queue

The message at a place is copied out, and each message behind it moves up by one place. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted.icmp.Icmp

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {q next : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- The most work of moving one message up. -/
noncomputable def moveUpRound : Nat := 1 + 2 * icmp.Icmp.place.cost + moveWork

private theorem take_into_loop_work (waits : Waits mem q) (end_ i : Usize) :
    Bounded (take_into_loop mem q end_ i) ((q.len.val - i.val) * moveUpRound) := by
  generalize hk : q.len.val - i.val = k
  induction k using Nat.strong_induction_on generalizing q end_ i with
  | _ k ih =>
    subst hk
    rw [take_into_loop]
    bound_ite
    · have more : i.val < q.len.val := by scalar_tac
      obtain ⟨after, on, value⟩ := Loop.loopIndex_next i q.len more
      have move := fun source target => move_message.work waits source target end_
      have later {source target mid next cost} (run : (move_message mem q source target end_).run = ok ((mid, next), cost)) :
          Bounded (take_into_loop mem next mid after) ((q.len.val - after.val) * moveUpRound) := by
        obtain ⟨same, still⟩ := move_message_keeps run
        have len : next.len = q.len := by rw [same]
        simpa only [len] using ih _ (by rw [len]; omega) (still waits) mid after rfl
      clear ih
      rw [Counted.mul_step moveUpRound value more]
      generalize (q.len.val - after.val) * moveUpRound = rest at later ⊢
      unfold moveUpRound
      bound_walk_split
      bound_prep
      all_goals omega
    · bound_done

/-- One copy, and one move for each message owed behind it at most. -/
theorem take_into.work (waits : Waits mem q) (i : Usize) (out : Slice U8) :
    Bounded (take_into mem q i out)
      (10 + icmp.Icmp.bytes_at.cost + icmp.Icmp.offset.cost + icmp.Icmp.keep.cost + out.length + q.len.val * moveUpRound) := by
  have loop := fun end_ next => (take_into_loop_work waits end_ next).mono
    (Nat.mul_le_mul_right moveUpRound (Nat.sub_le q.len.val next.val))
  unfold take_into
  bound_walk_split
  bound_prep
  all_goals scalar_tac

private theorem take_into_loop_keeps {end_ i : Usize} {out} {cost : Nat}
    (run : (take_into_loop mem q end_ i).run = ok (out, cost)) : ∃ queue bytes last,
      out = (queue, bytes, q.count, q.most, q.kept, q.limit, q.start, q.len, q.tail, last) ∧
        (Waits mem q → Waits mem { q with queue, bytes }) := by
  generalize hk : q.len.val - i.val = k
  induction k using Nat.strong_induction_on generalizing q end_ i cost with
  | _ k ih =>
    subst hk
    rw [take_into_loop] at run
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

/-- The queue owes no more after it, and has the places it had. -/
theorem take_into_keeps {i : Usize} {bytes left : Slice U8} {cost : Nat}
    (run : (take_into mem q i bytes).run = ok ((next, left), cost)) : Kept mem q next ∧ next.len.val ≤ q.len.val := by
  unfold take_into at run
  run_walk run
  · cases (Counted.run_pure_value_ok run).1
    exact ⟨.refl, le_rfl⟩
  · obtain ⟨_, _, _, rfl, still⟩ := take_into_loop_keeps (by assumption)
    have one_less := Counted.uscalar_sub_ok (by assumption)
    run_walk run
    cases (Counted.run_pure_value_ok run).1
    have same := keep_keeps (by assumption)
    rw [same]
    dsimp only at one_less ⊢
    have fewer := (Nat.le_add_right _ _).trans one_less.ge
    exact ⟨⟨rfl, fun waits => ⟨waits.law, fewer.trans waits.fits, (still waits).short⟩⟩, fewer⟩

end fictionet_layer_ip.Counted.icmp.Icmp

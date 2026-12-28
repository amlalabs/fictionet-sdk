import FictionetLayerUdpCounted.Queue_move_up_loop
import FictionetLayerUdpCounted.Queue_move_down_loop
import FictionetLayerUdpCounted.Queue_move_entries_loop
import FictionetLayerUdpCounted.Queue_rebase_loop
import UdpLayer.Lemmas.QueueMoves
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # The work of moving a queue's octets and entries

Moving a run of octets takes at most `4` steps an octet, moving an entry `5`
and naming one anew `4`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_udp.Counted

universe u v

variable {M : Type u} {P : Type v}

theorem Queue.move_up_loop_rounds_le (mutP : core.convert.AsMut P (Slice U8)) (q : Queue M P) (from_ gap end_ : Usize)
    (some_ : 0 < gap.val) :
    Bounded (Queue.move_up_loop mutP q from_ gap end_) ((end_.val - from_.val) * 4) := by
  generalize hk : end_.val = k
  induction k using Nat.strong_induction_on generalizing q end_ with
  | _ k ih =>
  subst hk
  have IH : ∀ q (next : Usize), next.val < end_.val →
      Bounded (Queue.move_up_loop mutP q from_ gap next) ((next.val - from_.val) * 4) :=
    fun q next less => ih _ less q next rfl
  clear ih
  rw [Queue.move_up_loop]
  bound_walk_split
  bound_sat
  all_goals (clear IH; simp only [gt_iff_lt, UScalar.lt_equiv] at *; omega)

theorem Queue.move_down_loop_rounds_le (mutP : core.convert.AsMut P (Slice U8)) (q : Queue M P) (end_ gap from_ : Usize)
    (some_ : 0 < gap.val) :
    Bounded (Queue.move_down_loop mutP q end_ gap from_) ((end_.val - from_.val) * 4) := by
  generalize hk : end_.val - from_.val = k
  induction k using Nat.strong_induction_on generalizing q from_ with
  | _ k ih =>
  subst hk
  have IH : ∀ q (next : Usize), end_.val - next.val < end_.val - from_.val →
      Bounded (Queue.move_down_loop mutP q end_ gap next) ((end_.val - next.val) * 4) :=
    fun q next less => ih _ less q next rfl
  clear ih
  rw [Queue.move_down_loop]
  bound_walk_split
  bound_sat
  all_goals (clear IH; simp only [UScalar.lt_equiv] at *; omega)

theorem Queue.move_up.rounds_le (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8)) (q : Queue M P)
    (from_ end_ gap : Usize) (some_ : 0 < gap.val) :
    Bounded (Queue.move_up refM mutM refP mutP q from_ end_ gap) ((end_.val - from_.val) * 4 + 1) := by
  have rounds := Queue.move_up_loop_rounds_le mutP q from_ gap end_ some_
  unfold Queue.move_up
  bound_done

/-- With a gap, as many datagrams are queued. -/
theorem Queue.move_up.len (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8)) (q : Queue M P)
    {q' : Queue M P} {from_ end_ gap : Usize} {cost : Nat}
    (run : (Queue.move_up refM mutM refP mutP q from_ end_ gap).run = ok (q', cost)) : gap.val = 0 ∨ q'.len.val = q.len.val :=
  gap.val.eq_zero_or_pos.imp_right fun some_ => congrArg UScalar.val (UdpQueue.move_up_len mutP some_ _ _ _ q q' rfl
    ((Queue.move_up.erase refM mutM refP mutP q from_ end_ gap q').2 ⟨cost, run⟩))

theorem Queue.move_down.rounds_le (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8)) (q : Queue M P)
    (from_ end_ gap : Usize) (some_ : 0 < gap.val) :
    Bounded (Queue.move_down refM mutM refP mutP q from_ end_ gap) ((end_.val - from_.val) * 4 + 1) := by
  have rounds := Queue.move_down_loop_rounds_le mutP q end_ gap from_ some_
  unfold Queue.move_down
  bound_done

/-- With a gap, as many datagrams are queued. -/
theorem Queue.move_down.len (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8)) (q : Queue M P)
    {q' : Queue M P} {from_ end_ gap : Usize} {cost : Nat}
    (run : (Queue.move_down refM mutM refP mutP q from_ end_ gap).run = ok (q', cost)) : gap.val = 0 ∨ q'.len.val = q.len.val :=
  gap.val.eq_zero_or_pos.imp_right fun some_ => congrArg UScalar.val (UdpQueue.move_down_len mutP some_ _ _ _ q q' rfl
    ((Queue.move_down.erase refM mutM refP mutP q from_ end_ gap q').2 ⟨cost, run⟩))

theorem Queue.move_entries_loop_rounds_le (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (t : M) (i gap entries to_ : Usize) :
    Bounded (Queue.move_entries_loop refM mutM t i gap entries to_) (to_.val * 5) := by
  generalize hk : to_.val = k
  induction k using Nat.strong_induction_on generalizing t to_ with
  | _ k ih =>
  subst hk
  have IH : ∀ t (next : Usize), next.val < to_.val →
      Bounded (Queue.move_entries_loop refM mutM t i gap entries next) (next.val * 5) :=
    fun t next less => ih _ less t next rfl
  clear ih
  rw [Queue.move_entries_loop]
  bound_walk
  bound_prep
  all_goals (clear IH; scalar_tac)

theorem Queue.rebase_loop_rounds_le (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (t : M) (i len from_ to_ entries seen : Usize) :
    Bounded (Queue.rebase_loop refM mutM t i len from_ to_ entries seen) ((len.val - seen.val) * 4) := by
  generalize hk : len.val - seen.val = k
  induction k using Nat.strong_induction_on generalizing t seen with
  | _ k ih =>
  subst hk
  rw [Queue.rebase_loop]
  bound_ite
  · obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next seen len (by scalar_tac)
    have IH : ∀ t, Bounded (Queue.rebase_loop refM mutM t i len from_ to_ entries nxt) ((len.val - nxt.val) * 4) :=
      fun t => ih _ (by scalar_tac) t nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_udp.Counted

import FictionetLayerTcpCounted.seq_min64
import FictionetLayerTcpCounted.seq_max64
import CoreProofs.Lemmas.CountedBound

/-! # `seq.min64` is at most its second argument, `seq.max64` at least it

With `seq.min64_le` and `seq.max64_ge` (`FlightOversizedAdvances`), the
facts the planner's edges need: an edge cut by `min64` against SND.NXT lies
at or below SND.NXT, also when it is cut once more. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem seq.min64_le_right (a b r : Std.U64) (c : Nat) (h : (seq.min64 a b).run = ok (r, c)) :
    r.val ≤ b.val := by
  unfold seq.min64 at h
  run_walk h
  all_goals
    obtain ⟨he, -⟩ := Counted.run_pure_value_ok h
    subst he
    scalar_tac

theorem seq.max64_ge_right (a b r : Std.U64) (c : Nat) (h : (seq.max64 a b).run = ok (r, c)) :
    b.val ≤ r.val := by
  unfold seq.max64 at h
  run_walk h
  all_goals
    obtain ⟨he, -⟩ := Counted.run_pure_value_ok h
    subst he
    scalar_tac

/-- An edge cut twice by `min64`, the first time against `b`, lies at or
below `b`. The second cut comes first, so that matching it fixes the first. -/
theorem seq.min64_min64_le_right (a b d e e' : Std.U64) (c c' : Nat)
    (h2 : (seq.min64 e d).run = ok (e', c')) (h1 : (seq.min64 a b).run = ok (e, c)) :
    e'.val ≤ b.val := by
  have k1 := seq.min64_le_right a b e c h1
  unfold seq.min64 at h2
  run_walk h2
  all_goals
    obtain ⟨he, -⟩ := Counted.run_pure_value_ok h2
    subst he
    scalar_tac

end fictionet_layer_tcp.Counted

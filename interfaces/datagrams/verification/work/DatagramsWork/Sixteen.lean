import FictionetInterfaceDatagramsCounted.sixteen_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # The work of `sixteen`

`sixteen_loop` copies one octet a round, 16 rounds from index `i`;
`sixteen` checks the range, then runs the loop from 0. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_interface_datagrams.Counted

theorem sixteen_loop_rounds_le (p : Slice U8) (at_ : Usize) :
    ∀ (out : Array U8 16#usize) (i : Usize), Bounded (sixteen_loop p at_ out i) (16 - i.val) := by
  intro out i
  generalize hk : 16 - i.val = k
  induction k using Nat.strong_induction_on generalizing out i with
  | _ k ih =>
  subst hk
  rw [sixteen_loop]
  bound_ite
  · rename_i h
    obtain ⟨i3, hi3, hi3v⟩ := Loop.loopIndex_next i 16#usize (by scalar_tac)
    have IH : ∀ out', Bounded (sixteen_loop p at_ out' i3) (16 - i3.val) :=
      fun out' => ih _ (by scalar_tac) out' i3 rfl
    clear ih
    bound_done
  · bound_done

/-- One step, and the 16 rounds. -/
def sixteen.cost : Nat := 17

theorem sixteen.bounded (p : Slice U8) (at_ : Usize) : Bounded (sixteen p at_) sixteen.cost := by
  unfold sixteen sixteen.cost
  bound_done

end fictionet_interface_datagrams.Counted

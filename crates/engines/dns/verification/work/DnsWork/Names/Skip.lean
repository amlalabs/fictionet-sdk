import FictionetEngineDnsCounted.zones_skip_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # The work of `skip`

Two steps for each label that is passed. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_engine_dns.Counted

theorem zones.skip_loop_rounds_le (x : Slice U8) (n here k : Usize) : Bounded (zones.skip_loop x n here k) ((n.val - k.val) * 2) := by
  generalize left : n.val - k.val = rounds
  induction rounds using Nat.strong_induction_on generalizing here k with
  | _ rounds ih =>
  subst left
  rw [zones.skip_loop]
  bound_ite
  · have go (here next : Usize) (is : next.val = k.val + 1) : Bounded (zones.skip_loop x n here next) ((n.val - next.val) * 2) :=
      ih _ (by scalar_tac) here next rfl
    clear ih
    bound_done
  · bound_done

counted_work zones.skip

end fictionet_engine_dns.Counted

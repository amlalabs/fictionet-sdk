import FictionetLayerTcpCounted.Tcp_owed_go_first_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import TcpLayer.Effect.Tcp.OwedWithin

/-! # Rounds of `Tcp.owed_go_first_loop`

One reply a round, its ends compared. A run that answers read no place past the ring, so its rounds are at most twice
the places. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem Tcp.owed_go_first_loop_rounds_le (start len : Std.Usize) (ends : conn.Ends) (places : Slice Owed)
    (size nth : Std.Usize) (whole : size.val = places.length) :
    Bounded (Tcp.owed_go_first_loop start len ends places size nth)
      ((2 * size.val - nth.val) * (1 + place_after.cost + same_ends.cost)) := by
  generalize left : 2 * size.val - nth.val = k
  induction k using Nat.strong_induction_on generalizing places nth with
  | _ k ih =>
  subst left
  rw [Tcp.owed_go_first_loop]
  bound_ite
  · rename_i below
    unfold Counted.Bounded
    intro out cost run
    obtain ⟨_, _, _, tick, run, cost0⟩ := Counted.run_bind_inv_explicit run
    have one := Bounded.tick.run_le tick
    obtain ⟨place, _, _, placed, run, cost1⟩ := Counted.run_bind_inv_explicit run
    have found := (place_after.bounded start nth size).run_le placed
    obtain ⟨⟨owed, back⟩, _, _, lent, run, cost2⟩ := Counted.run_bind_inv_explicit run
    obtain ⟨_, read, lent'⟩ := Library.bind_ok_inv (Counted.run_lift_ok lent)
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj lent'
    have free := (Bounded.lift _).run_le lent
    have within := TcpEffect.place_after_within ((place_after.erase start nth size _).mpr ⟨_, placed⟩)
      (whole ▸ (TcpLayerScoreboard.slice_index_ok _ _ _ read).1)
    obtain ⟨next, more, nextVal⟩ := Loop.loopIndex_next nth len below
    have step := Counted.mul_step (1 + place_after.cost + same_ends.cost) nextVal within
    have IH : ∀ reply, Bounded (Tcp.owed_go_first_loop start len ends (places.set place reply) size next)
        ((2 * size.val - next.val) * (1 + place_after.cost + same_ends.cost)) :=
      fun reply => ih _ (by omega) _ next (by simpa using whole) rfl
    clear ih
    have rest : _ ≤ (2 * size.val - next.val) * (1 + place_after.cost + same_ends.cost) + same_ends.cost :=
      Bounded.run_le (by bound_done) run
    omega
  · bound_done

end fictionet_layer_tcp.Counted

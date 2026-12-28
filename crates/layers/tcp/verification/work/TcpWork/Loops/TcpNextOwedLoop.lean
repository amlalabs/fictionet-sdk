import FictionetLayerTcpCounted.Tcp_next_owed_loop
import TcpLayer.Effect.Tcp.NextOwed
import TcpWork.Calls.TcpFollowsSameHost
import TcpWork.RunInv

/-! # Rounds of `Tcp.next_owed_loop`

One reply a round, from the first that was not deferred: it is compared with those before it, and passed when one of
them goes to the same address. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem Tcp.next_owed_loop_rounds_le (self : Tcp M Bf Rn Rw Ow) {O : Nat}
    (hO : ∀ places, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref self.owed = ok places → places.length ≤ O) :
    Bounded (Tcp.next_owed_loop mem self) (1 + (2 * O - (TcpEffect.chosenOwed self).val) * (11 + 10 * O)) := by
  generalize left : 2 * O - (TcpEffect.chosenOwed self).val = k
  induction k using Nat.strong_induction_on generalizing self with
  | _ k ih =>
  subst left
  unfold Counted.Bounded
  intro found cost run
  rw [Tcp.next_owed_loop] at run
  obtain ⟨nth, _, _, chosen, run, cost0⟩ := Counted.run_bind_inv_explicit run
  have first : _ ≤ 1 := (Tcp.chosen_owed.bounded mem self).run_le chosen
  obtain rfl := Library.ok_inj ((TcpEffect.Tcp.chosen_owed_eq mem self).symm.trans
    ((Tcp.chosen_owed.erase mem self _).mpr ⟨_, chosen⟩))
  rcases Counted.run_ite_inv run with ⟨below, run⟩ | ⟨-, run⟩
  · obtain ⟨_, _, _, tick, run, cost1⟩ := Counted.run_bind_inv_explicit run
    have one := Bounded.tick.run_le tick
    obtain ⟨nth, _, _, again, run, cost2⟩ := Counted.run_bind_inv_explicit run
    have second : _ ≤ 1 := (Tcp.chosen_owed.bounded mem self).run_le again
    obtain rfl := Library.ok_inj ((TcpEffect.Tcp.chosen_owed_eq mem self).symm.trans
      ((Tcp.chosen_owed.erase mem self _).mpr ⟨_, again⟩))
    obtain ⟨follows, _, _, asked, run, cost3⟩ := Counted.run_bind_inv_explicit run
    have compared := (Tcp.follows_same_host.work mem self _ hO).run_le asked
    have native := (Tcp.follows_same_host.erase mem self _ _).mpr ⟨_, asked⟩
    have within := TcpEffect.Tcp.follows_same_host_within hO native
    have step := Counted.mul_step (11 + 10 * O) rfl within
    rcases Counted.run_ite_inv run with ⟨passed, run⟩ | ⟨-, run⟩
    · have bit := TcpEffect.owed_bit_of_chosen (TcpEffect.Tcp.follows_same_host_behind (passed ▸ native))
      have next := TcpEffect.chosenOwed_behind
        (s := ({ self with owed_behind := TcpEffect.chosenOwed self } : Tcp M Bf Rn Rw Ow)) bit
        (Nat.lt_of_lt_of_le below (by scalar_tac))
      have rest := (ih _ (by dsimp only at next ⊢; omega) _ (by exact hO) rfl).run_le run
      rw [next] at rest
      dsimp only at rest
      omega
    · have last : _ ≤ 4 := Bounded.run_le (by bound_done) run
      omega
  · have none_ := (Counted.run_pure_value_ok run).2
    omega

end fictionet_layer_tcp.Counted

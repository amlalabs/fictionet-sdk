import FictionetLayerTcpCounted.Tcp_choose_rows_cold_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `Tcp.choose_rows_cold_loop`

One row a round, `seen` counting them up to `count` (the row `at` wraps from
`count - 1` to `0` and does not end the walk): at most two `Tcp.offer`s and
one step a round. `Tcp.offer`'s work enters as a bound `R` for every state
with `P` (what the table's rows keep), which each `Tcp.offer` and a cleared
`prepared` keep. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _}
  {Clause0_Owed : Type _}

theorem Tcp.choose_rows_cold_loop_rounds_le
    (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (now : Std.U64)
    (count «at» seen : Std.Usize) (R : Nat)
    (P : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed → Prop)
    (offerWork : ∀ self «at», P self → Bounded (Tcp.offer memoryMemoryInst self «at» now) R)
    (offerKeeps : ∀ self «at» p c, P self →
      (Tcp.offer memoryMemoryInst self «at» now).run = ok (p, c) → P p.2)
    (prepKeeps : ∀ self (q : Prepared), P self → P { self with prepared := q }) (hP : P self) :
    Bounded (Tcp.choose_rows_cold_loop memoryMemoryInst self now count «at» seen)
      ((count.val - seen.val) * (1 + 2 * R)) := by
  generalize hk : count.val - seen.val = k
  induction k using Nat.strong_induction_on generalizing self «at» seen hP with
  | _ k ih =>
  subst hk
  rw [Tcp.choose_rows_cold_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next seen count (by scalar_tac)
    have hstep : (count.val - seen.val) * (1 + 2 * R) =
        (count.val - nxt.val) * (1 + 2 * R) + (1 + 2 * R) :=
      Counted.mul_step (1 + 2 * R) hnxtv (by scalar_tac)
    have IH : ∀ self «at», P self → Bounded (Tcp.choose_rows_cold_loop memoryMemoryInst self now
        count «at» nxt) ((count.val - nxt.val) * (1 + 2 * R)) :=
      fun self «at» hP' => ih _ (by scalar_tac) self «at» nxt hP' rfl
    clear ih
    have hW := fun «at» (hP' : P self) => offerWork self «at» hP'
    bound_walk_split
    bound_prep
    all_goals first
      | omega
      | exact offerKeeps _ _ _ _ hP ‹_›
      | exact prepKeeps _ _ (offerKeeps _ _ _ _ hP ‹_›)
      | exact offerKeeps _ _ _ _ (prepKeeps _ _ (offerKeeps _ _ _ _ hP ‹_›)) ‹_›
      | exact prepKeeps _ _ (offerKeeps _ _ _ _ (prepKeeps _ _ (offerKeeps _ _ _ _ hP ‹_›)) ‹_›)
  · bound_done

end fictionet_layer_tcp.Counted

import FictionetLayerTcpCounted.Tcp_choose_len_loop0
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import TcpWork.Hosts.ChooseRounds

/-! # Rounds of `Tcp.choose_len_loop1`

A ring walk over the rows from `start` back to `start` (`chooseRounds`): at
most `count` rounds, one `Tcp.offer` and one step each. `Tcp.offer`'s work
enters as a bound `R` for every state with `P` (what the table's rows keep),
which each `Tcp.offer` keeps. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _}
  {Clause0_Owed : Type _}

private theorem Tcp.choose_len_loop1_ring
    (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (now : Std.U64) (count start : Std.Usize) (R : Nat)
    (P : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed → Prop)
    (offerWork : ∀ self «at», P self → Bounded (Tcp.offer memoryMemoryInst self «at» now) R)
    (offerKeeps : ∀ self «at» p c, P self →
      (Tcp.offer memoryMemoryInst self «at» now).run = ok (p, c) → P p.2)
    (hstart : start.val < count.val) (k : Nat) :
    ∀ self «at», P self → «at».val < count.val → chooseRounds count.val start.val «at».val = k →
      Bounded (Tcp.choose_len_loop1 memoryMemoryInst now self count start «at») (k * (1 + R)) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro self «at» hP hat hk
  obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» count hat
  have hpos : 1 ≤ k := hk ▸ chooseRounds_pos hat
  have hstep : k * (1 + R) = (k - 1) * (1 + R) + (1 + R) := by
    simpa only [Nat.sub_zero] using Counted.mul_step (n := k) (a := 0) (b := 1) (1 + R) rfl
      (by omega)
  have IH0 : ∀ self, P self → nxt = count → ¬ (0#usize = start) →
      Bounded (Tcp.choose_len_loop1 memoryMemoryInst now self count start 0#usize)
        ((k - 1) * (1 + R)) := by
    intro self hP' hlast hne
    have hne' : start.val ≠ 0 := fun h0 => hne (by scalar_tac)
    have hw := chooseRounds_wrap («at» := «at».val) hstart (by scalar_tac) hne'
    exact ih (k - 1) (by omega) self 0#usize hP' (by scalar_tac) (by
      have h0 : (0#usize).val = 0 := by scalar_tac
      rw [h0]; omega)
  have IH1 : ∀ self, P self → ¬ (nxt = count) → ¬ (nxt = start) →
      Bounded (Tcp.choose_len_loop1 memoryMemoryInst now self count start nxt)
        ((k - 1) * (1 + R)) := by
    intro self hP' hlast hne
    have hn := chooseRounds_next (count := count.val) (start := start.val) (by scalar_tac)
      hat
    rw [← hnxtv] at hn
    exact ih (k - 1) (by omega) self nxt hP' (by scalar_tac) (by omega)
  clear ih
  have hW := offerWork self «at» hP
  rw [Tcp.choose_len_loop1]
  bound_walk_split
  bound_prep
  all_goals first | omega | exact offerKeeps _ _ _ _ hP ‹_›

theorem Tcp.choose_len_loop1_rounds_le
    (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (now : Std.U64) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (count start «at» : Std.Usize) (R : Nat)
    (P : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed → Prop)
    (offerWork : ∀ self «at», P self → Bounded (Tcp.offer memoryMemoryInst self «at» now) R)
    (offerKeeps : ∀ self «at» p c, P self →
      (Tcp.offer memoryMemoryInst self «at» now).run = ok (p, c) → P p.2)
    (hP : P self) (hat : «at».val < count.val) (hstart : start.val < count.val) :
    Bounded (Tcp.choose_len_loop1 memoryMemoryInst now self count start «at»)
      (count.val * (1 + R)) :=
  (Tcp.choose_len_loop1_ring memoryMemoryInst now count start R P offerWork offerKeeps hstart _ self
    «at» hP hat rfl).mono (Nat.mul_le_mul_right _ (chooseRounds_le hat hstart))

end fictionet_layer_tcp.Counted

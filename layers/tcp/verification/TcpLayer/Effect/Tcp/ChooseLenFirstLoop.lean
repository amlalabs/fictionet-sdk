import FictionetLayerTcp.Groups.Tcp_choose_len_loop0

/-! Read one iteration of `Tcp.choose_len_loop0` through its translation. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem Tcp.choose_len_loop0_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (now : Std.U64) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (count : Std.Usize) (start : Std.Usize) («at» : Std.Usize) :
    fictionet_layer_tcp.Tcp.choose_len_loop0 memoryMemoryInst now self count start «at» =
      ((do
      let (o, self1) ← Tcp.offer memoryMemoryInst self «at» now
      match o with
      | none =>
        let at1 ← «at» + 1#usize
        let at2 ← if at1 = count
                    then ok 0#usize
                    else ok at1
        if at2 = start
        then ok (none, { self1 with prepared := Prepared.Nothing })
        else Tcp.choose_len_loop0 memoryMemoryInst now self1 count start at2
      | some _ => ok (o, self1)
      ) : Result ((Option Std.Usize) × (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed))) := fictionet_layer_tcp.Tcp.choose_len_loop0.eq_def memoryMemoryInst now self count start «at»

/-- Remaining slots to visit in a circular walk over `count` rows starting at
`start`, currently at `at` (inclusive). -/
def Tcp.chooseLenRem (count start «at» : Std.Usize) : Nat :=
  if «at».val < start.val then start.val - «at».val else count.val - «at».val + start.val

/-- Number of rows already visited before `at` in a circular walk over `count`
rows starting at `start`. -/
def Tcp.chooseLenSeen (count start «at» : Std.Usize) : Nat :=
  if start.val ≤ «at».val then «at».val - start.val else count.val - start.val + «at».val

theorem Tcp.chooseLenRem_self {count start : Std.Usize} (h : start.val < count.val) :
    Tcp.chooseLenRem count start start = count.val := by
  unfold Tcp.chooseLenRem
  simp only [Nat.lt_irrefl, ↓reduceIte]
  omega

theorem Tcp.chooseLenSeen_self (count start : Std.Usize) :
    Tcp.chooseLenSeen count start start = 0 := by
  unfold Tcp.chooseLenSeen
  simp

theorem Tcp.chooseLenRem_add_seen {count start «at» : Std.Usize}
    (hs : start.val < count.val) (ha : «at».val < count.val) :
    Tcp.chooseLenRem count start «at» + Tcp.chooseLenSeen count start «at» = count.val := by
  unfold Tcp.chooseLenRem Tcp.chooseLenSeen
  split <;> split <;> omega

theorem Tcp.chooseLenRem_pos {count start «at» : Std.Usize}
    (_hs : start.val < count.val) (ha : «at».val < count.val) :
    0 < Tcp.chooseLenRem count start «at» := by
  unfold Tcp.chooseLenRem
  split <;> omega

theorem Tcp.chooseLenStep_next {count start «at» at1 at2 : Std.Usize}
    (hs : start.val < count.val) (ha : «at».val < count.val)
    (h1 : at1.val = «at».val + 1)
    (h2 : (if at1 = count then ok 0#usize else ok at1) = ok at2) :
    at2.val < count.val ∧
    at2.val = («at».val + 1) % count.val ∧
    (at2 = start ↔ Tcp.chooseLenRem count start «at» = 1) ∧
    (at2 ≠ start → Tcp.chooseLenRem count start at2 = Tcp.chooseLenRem count start «at» - 1) ∧
    (at2 ≠ start → Tcp.chooseLenSeen count start at2 = Tcp.chooseLenSeen count start «at» + 1) := by
  have hat2 : at2 = if at1 = count then 0#usize else at1 := by
    split at h2
    · rename_i heq; simp only [heq, ↓reduceIte]; simp only [ok.injEq] at h2; exact h2.symm
    · rename_i hne; simp only [hne, ↓reduceIte]; simp only [ok.injEq] at h2; exact h2.symm
  subst hat2
  by_cases heq : at1 = count
  · have hv : «at».val + 1 = count.val := by rw [← h1, heq]
    simp only [heq, ↓reduceIte]
    have h0 : (0#usize : Std.Usize).val = 0 := rfl
    refine ⟨by omega, by rw [hv, Nat.mod_self, h0], ?_, ?_, ?_⟩
    · constructor
      · intro hst
        have : start.val = 0 := by rw [← hst]; exact h0
        unfold Tcp.chooseLenRem; split <;> omega
      · intro hrem
        unfold Tcp.chooseLenRem at hrem
        split at hrem <;> [omega; exact UScalar.eq_of_val_eq (by omega)]
    · intro hne
      have hs0 : start.val ≠ 0 := fun h => hne (UScalar.eq_of_val_eq (by rw [h0, h]))
      unfold Tcp.chooseLenRem
      simp only [h0]
      split
      · split <;> omega
      · omega
    · intro hne
      have hs0 : start.val ≠ 0 := fun h => hne (UScalar.eq_of_val_eq (by rw [h0, h]))
      unfold Tcp.chooseLenSeen
      simp only [h0]
      split
      · omega
      · split <;> omega
  · have hv : «at».val + 1 < count.val := by
      have : at1.val ≠ count.val := fun h => heq (UScalar.eq_of_val_eq h)
      omega
    simp only [heq, ↓reduceIte]
    refine ⟨by omega, by rw [h1, Nat.mod_eq_of_lt hv], ?_, ?_, ?_⟩
    · constructor
      · intro hst
        have : «at».val + 1 = start.val := by rw [← h1, hst]
        unfold Tcp.chooseLenRem
        split <;> omega
      · intro hrem
        unfold Tcp.chooseLenRem at hrem
        split at hrem <;> [exact UScalar.eq_of_val_eq (by omega); omega]
    · intro hne
      have hne' : «at».val + 1 ≠ start.val := fun h => hne (UScalar.eq_of_val_eq (by rw [h1, h]))
      unfold Tcp.chooseLenRem
      rw [h1]
      split <;> split <;> omega
    · intro hne
      have hne' : «at».val + 1 ≠ start.val := fun h => hne (UScalar.eq_of_val_eq (by rw [h1, h]))
      unfold Tcp.chooseLenSeen
      rw [h1]
      split <;> split <;> omega

theorem Tcp.chooseLenStart_lt {turn count start : Std.Usize}
    (hpos : count > 0#usize)
    (hstart : (if turn < count then ok turn else ok 0#usize) = ok start) :
    start.val < count.val := by
  have hpos' : 0 < count.val := hpos
  split at hstart
  · rename_i hlt; have hlt' : turn.val < count.val := hlt; simp only [ok.injEq] at hstart; rw [← hstart]; exact hlt'
  · simp only [ok.injEq] at hstart; rw [← hstart]; exact hpos'

end TcpEffect

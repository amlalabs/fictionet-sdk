import TcpLayer.Lemmas.NoHangs.Measure

/-! # The order `prepare` keeps on `nhWork`'s parts

`WorkLe mem s' s`: `retryBurst` fell, or it did not rise and neither did
`tailHead` (the owed head not deferred, then the rows marked deferred that
owe again). `prepare` keeps it (`prepare_work_le`). `WorkLt mem s' s`: `retryBurst`
fell, or it did not rise and `tailHead` fell. A deferral and a refusal lower it
(`deferred_workLt`, `unsent_workLt`).

`retryBurst` packs its levels with bounds, so equal values have equal
levels (`L2_eq_of_retryBurst_eq`): a step that keeps `retryBurst` and the
deferral mask keeps `owedLive`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersBurst

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- The owed head not deferred, then the rows marked deferred that owe again. -/
noncomputable def tailHead (s : Tcp M Bf Rn Rw Ow) : Nat :=
  owedLive mem s * (Usize.max + 1) + coldOwes mem s

/-- `retryBurst` fell, or neither it nor `tailHead` rose. -/
def WorkLe (s' s : Tcp M Bf Rn Rw Ow) : Prop :=
  retryBurst mem s' < retryBurst mem s ∨
    (retryBurst mem s' ≤ retryBurst mem s ∧ tailHead mem s' ≤ tailHead mem s)

/-- `retryBurst` fell, or it did not rise and `tailHead` fell. -/
def WorkLt (s' s : Tcp M Bf Rn Rw Ow) : Prop :=
  retryBurst mem s' < retryBurst mem s ∨
    (retryBurst mem s' ≤ retryBurst mem s ∧ tailHead mem s' < tailHead mem s)

theorem WorkLe.refl (s : Tcp M Bf Rn Rw Ow) : WorkLe mem s s := Or.inr ⟨le_refl _, le_refl _⟩

theorem WorkLe.trans {a b c : Tcp M Bf Rn Rw Ow} (h1 : WorkLe mem a b) (h2 : WorkLe mem b c) :
    WorkLe mem a c := by
  rcases h1 with h1 | ⟨h1, t1⟩ <;> rcases h2 with h2 | ⟨h2, t2⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (lt_of_lt_of_le h1 h2)
  · exact Or.inl (lt_of_le_of_lt h1 h2)
  · exact Or.inr ⟨h1.trans h2, t1.trans t2⟩

theorem WorkLe.of_lt {s' s : Tcp M Bf Rn Rw Ow} (h : retryBurst mem s' < retryBurst mem s) :
    WorkLe mem s' s := Or.inl h

theorem WorkLe.le {s' s : Tcp M Bf Rn Rw Ow} (h : WorkLe mem s' s) :
    retryBurst mem s' ≤ retryBurst mem s := by
  rcases h with h | ⟨h, _⟩
  · exact h.le
  · exact h

theorem WorkLt.trans_le {a b c : Tcp M Bf Rn Rw Ow} (h1 : WorkLt mem a b) (h2 : WorkLe mem b c) :
    WorkLt mem a c := by
  unfold WorkLt WorkLe at *
  omega

/-! ## Packed levels -/

theorem lex2_inj {B a b c d : Nat} (hb : b < B) (hd : d < B) (h : a * B + b = c * B + d) :
    a = c ∧ b = d := by
  rcases lt_trichotomy a c with hac | rfl | hca
  · have := Nat.mul_le_mul_right B hac
    rw [Nat.succ_mul] at this
    omega
  · exact ⟨rfl, by omega⟩
  · have := Nat.mul_le_mul_right B hca
    rw [Nat.succ_mul] at this
    omega

theorem lex6_inj_2 {b1 b2 b3 b4 b5 a6 a5 a4 a3 a2 a1 c6 c5 c4 c3 c2 c1 : Nat}
    (ha1 : a1 < b1) (ha2 : a2 < b2) (ha3 : a3 < b3) (ha4 : a4 < b4) (ha5 : a5 < b5)
    (hc1 : c1 < b1) (hc2 : c2 < b2) (hc3 : c3 < b3) (hc4 : c4 < b4) (hc5 : c5 < b5)
    (h : lex6 b1 b2 b3 b4 b5 a6 a5 a4 a3 a2 a1 = lex6 b1 b2 b3 b4 b5 c6 c5 c4 c3 c2 c1) :
    a2 = c2 := by
  simp only [lex6, lex2] at h
  have ha_t2 := lex2_lt_mul ha2 ha1
  have ha_t3 := lex2_lt_mul ha3 ha_t2
  have ha_t4 := lex2_lt_mul ha4 ha_t3
  have ha_t5 := lex2_lt_mul ha5 ha_t4
  have hc_t2 := lex2_lt_mul hc2 hc1
  have hc_t3 := lex2_lt_mul hc3 hc_t2
  have hc_t4 := lex2_lt_mul hc4 hc_t3
  have hc_t5 := lex2_lt_mul hc5 hc_t4
  simp only [lex2] at ha_t2 ha_t3 ha_t4 ha_t5 hc_t2 hc_t3 hc_t4 hc_t5
  have e5 := (lex2_inj ha_t5 hc_t5 h).2
  have e4 := (lex2_inj ha_t4 hc_t4 e5).2
  have e3 := (lex2_inj ha_t3 hc_t3 e4).2
  have e2 := (lex2_inj ha_t2 hc_t2 e3).2
  exact (lex2_inj ha1 hc1 e2).1

theorem burst_eq_of_retryBurst_eq {s s' : Tcp M Bf Rn Rw Ow}
    (h : retryBurst mem s' = retryBurst mem s) : burst mem s' = burst mem s := by
  unfold retryBurst at h
  have e := (lex2_inj (repairBudget_lt mem s') (repairBudget_lt mem s) h).1
  exact (lex2_inj (mssBudget_lt mem s') (mssBudget_lt mem s) e).1

theorem L2_eq_of_retryBurst_eq {s s' : Tcp M Bf Rn Rw Ow}
    (h : retryBurst mem s' = retryBurst mem s) : L2 mem s' = L2 mem s := by
  have e := burst_eq_of_retryBurst_eq mem h
  unfold burst at e
  exact lex6_inj_2 (L1_lt mem s') (L2_lt mem s') (L3_lt mem s') (L4_lt mem s') (L5_lt s')
    (L1_lt mem s) (L2_lt mem s) (L3_lt mem s) (L4_lt mem s) (L5_lt s) e

/-- A step that does not raise `retryBurst`, keeps the deferral mask, and
raises `coldOwes` only when `retryBurst` falls keeps `WorkLe`. -/
theorem WorkLe.of_step {s' s : Tcp M Bf Rn Rw Ow}
    (le : retryBurst mem s' ≤ retryBurst mem s) (mask : s'.deferred_mask = s.deferred_mask)
    (cold : coldOwes mem s' ≤ coldOwes mem s ∨ retryBurst mem s' < retryBurst mem s) :
    WorkLe mem s' s := by
  by_cases hlt : retryBurst mem s' < retryBurst mem s
  · exact Or.inl hlt
  · have heq : retryBurst mem s' = retryBurst mem s := by omega
    have hL2 := L2_eq_of_retryBurst_eq mem heq
    have hlive : owedLive mem s' = owedLive mem s := by
      unfold owedLive
      rw [mask, hL2]
    have hc : coldOwes mem s' ≤ coldOwes mem s := cold.resolve_right hlt
    refine Or.inr ⟨le, ?_⟩
    unfold tailHead
    rw [hlive]
    omega

/-- `tail` falls when `tailHead` does: the reports owed are fewer than one
deferred row's weight, the deferred rows fewer than the head's. -/
theorem tail_lt_of_tailHead {s s' : Tcp M Bf Rn Rw Ow} (h : tailHead mem s' < tailHead mem s) :
    tail mem s' < tail mem s := by
  have a1 := owedLive_le mem s
  have a2 := owedLive_le mem s'
  have c1 := coldOwes_le mem s
  have c2 := coldOwes_le mem s'
  have r1 := reportsOwed_lt mem s'
  have hBT : B_TAIL = Usize.max * B_COLD + B_COLD := by
    unfold B_TAIL; rw [Nat.add_mul, Nat.one_mul]
  have m1 : coldOwes mem s' * B_COLD ≤ Usize.max * B_COLD := Nat.mul_le_mul_right _ c2
  unfold tailHead at h
  unfold tail
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp a1 with e1 | e1 <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp a2 with e2 | e2 <;>
    rw [e1, e2] at h ⊢ <;> simp only [Nat.zero_mul, Nat.one_mul, Nat.zero_add] at h ⊢
  · have : (coldOwes mem s' + 1) * B_COLD ≤ coldOwes mem s * B_COLD := Nat.mul_le_mul_right _ h
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  · omega
  · omega
  · have : (coldOwes mem s' + 1) * B_COLD ≤ coldOwes mem s * B_COLD := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega

/-- `nhWork` falls when `WorkLt` holds. -/
theorem WorkLt.nhWork_lt {now : U64} {s s' : Tcp M Bf Rn Rw Ow} (lt : WorkLt mem s' s) :
    nhWork mem now s' < nhWork mem now s :=
  lt.elim (nhWork_lt_of_burst mem) fun ⟨le, tail⟩ => nhWork_lt_of_tail mem le (tail_lt_of_tailHead mem tail)

end TcpLayerNoHangs

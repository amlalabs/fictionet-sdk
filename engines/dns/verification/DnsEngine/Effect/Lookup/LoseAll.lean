import FictionetEngineDns
import DnsEngine.Effect.Lookup.Lose

/-! # `lookup::lose_all`, the one place proofs read it

`loseConnection` for every outstanding lookup, in list order: each live
position whose slot is inside the table has its row taken through
`lookup::lose`. `LoseFrom` states the loop as a relation over its rounds;
the order and the count are kept. `lose_all_effect` is the only proof that
reads the loop `lookup.lose_all_loop`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace DnsEffect.Lookup

variable {L S A : Usize}

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem bind_ok_inv {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases hm : m with
  | ret x => rw [hm] at h; simp only [bind_tc_ok] at h; exact ⟨x, rfl, h⟩
  | vis e k =>
    rw [hm, bind_tc_vis] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | div =>
    rw [hm, bind_tc_div] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1

private theorem usize_succ (a b : Usize) (h : a.val < b.val) :
    ∃ c : Usize, a + 1#usize = ok c ∧ c.val = a.val + 1 := by
  obtain ⟨c, hc, hv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := 1#usize) (by scalar_tac))
  exact ⟨c, hc, by simpa using hv⟩

/-- The rounds of `lose_all` from position `at_`, and the rows they leave. -/
inductive LoseFrom (key now : U64) :
    slots.Slots (Pending S A) L → Usize → Array (Pending S A) L → Prop
  | done {s : slots.Slots (Pending S A) L} {at_ : Usize} (h : s.count.val ≤ at_.val) :
      LoseFrom key now s at_ s.rows
  | past {s : slots.Slots (Pending S A) L} {at_ at1 : Usize} {rows : Array (Pending S A) L}
      (h : at_.val < s.count.val) (outside : L.val ≤ at_.val) (inc : at_ + 1#usize = ok at1)
      (rest : LoseFrom key now s at1 rows) : LoseFrom key now s at_ rows
  | stale {s : slots.Slots (Pending S A) L} {at_ at1 : Usize} {rows : Array (Pending S A) L}
      {o : U16} (h : at_.val < s.count.val) (inside : at_.val < L.val)
      (read : Array.index_usize s.order at_ = ok o) (bad : L.val ≤ o.val)
      (inc : at_ + 1#usize = ok at1) (rest : LoseFrom key now s at1 rows) :
      LoseFrom key now s at_ rows
  | lose {s : slots.Slots (Pending S A) L} {at_ at1 : Usize} {rows : Array (Pending S A) L}
      {o : U16} {q0 q : Pending S A} (h : at_.val < s.count.val) (inside : at_.val < L.val)
      (read : Array.index_usize s.order at_ = ok o) (good : o.val < L.val)
      (row : Array.index_usize s.rows (UScalar.cast .Usize o) = ok q0)
      (lost : lookup.lose q0 key now = ok q) (inc : at_ + 1#usize = ok at1)
      (rest : LoseFrom key now { s with rows := s.rows.set (UScalar.cast .Usize o) q } at1 rows) :
      LoseFrom key now s at_ rows

private theorem loop_sound (key now : U64) (s : slots.Slots (Pending S A) L) (at_ : Usize)
    (r : Array (Pending S A) L × Array U16 L × Usize)
    (h : lookup.lose_all_loop s key now at_ = ok r) :
    ∃ rows, LoseFrom key now s at_ rows ∧ r = (rows, s.order, s.count) := by
  unfold lookup.lose_all_loop at h
  by_cases hc : at_ < s.count
  · have hcv : at_.val < s.count.val := hc
    obtain ⟨at1, hat1, hv⟩ := usize_succ at_ s.count hcv
    simp only [hc, ↓reduceIte] at h
    obtain ⟨a, ha, h⟩ := bind_ok_inv h
    obtain ⟨at1', hat1', h⟩ := bind_ok_inv h
    rw [hat1, ok.injEq] at hat1'
    subst hat1'
    split at ha
    · rename_i hL
      have hLv : at_.val < L.val := hL
      obtain ⟨o, hidx, ha⟩ := bind_ok_inv ha
      obtain ⟨sl, hsl, ha⟩ := bind_ok_inv ha
      simp only [lift, ok.injEq] at hsl
      subst hsl
      have hcast : (UScalar.cast .Usize o).val = o.val := by scalar_tac
      split at ha
      · rename_i hs
        have hsv : o.val < L.val := by
          have : (UScalar.cast .Usize o).val < L.val := hs
          omega
        obtain ⟨pb, hpb, ha⟩ := bind_ok_inv ha
        unfold Array.index_mut_usize at hpb
        obtain ⟨q0, hrow, hpb⟩ := bind_ok_inv hpb
        rw [ok.injEq] at hpb
        subst hpb
        try simp only [Aeneas.Std.uncurry_apply_pair] at ha
        obtain ⟨q, hq, ha⟩ := bind_ok_inv ha
        rw [ok.injEq] at ha
        subst ha
        obtain ⟨rows, hrel, hr⟩ := loop_sound key now _ at1 r h
        exact ⟨rows, .lose hcv hLv hidx hsv hrow hq hat1 hrel, hr⟩
      · rename_i hs
        have hsv : L.val ≤ o.val := by
          have : ¬ (UScalar.cast .Usize o).val < L.val := hs
          omega
        rw [ok.injEq] at ha
        subst ha
        obtain ⟨rows, hrel, hr⟩ := loop_sound key now s at1 r h
        exact ⟨rows, .stale hcv hLv hidx hsv hat1 hrel, hr⟩
    · rename_i hL
      have hLv : L.val ≤ at_.val := by scalar_tac
      rw [ok.injEq] at ha
      subst ha
      obtain ⟨rows, hrel, hr⟩ := loop_sound key now s at1 r h
      exact ⟨rows, .past hcv hLv hat1 hrel, hr⟩
  · have hcv : s.count.val ≤ at_.val := by scalar_tac
    simp only [hc, ↓reduceIte, ok.injEq] at h
    exact ⟨s.rows, .done hcv, h.symm⟩
termination_by s.count.val - at_.val
decreasing_by all_goals (first | omega | (simp only; omega))

private theorem loop_complete (key now : U64) {s : slots.Slots (Pending S A) L} {at_ : Usize}
    {rows : Array (Pending S A) L} (h : LoseFrom key now s at_ rows) :
    lookup.lose_all_loop s key now at_ = ok (rows, s.order, s.count) := by
  induction h with
  | @done s at_ h =>
    unfold lookup.lose_all_loop
    simp only [show ¬ (at_ < s.count) from Nat.not_lt.mpr h, ↓reduceIte]
  | @past s at_ at1 rows h outside inc _ ih =>
    unfold lookup.lose_all_loop
    simp only [show at_ < s.count from h, show ¬ (at_ < L) from Nat.not_lt.mpr outside,
      ↓reduceIte, bind_ok, inc]
    exact ih
  | @stale s at_ at1 rows o h inside read bad inc _ ih =>
    unfold lookup.lose_all_loop
    have hcast : (UScalar.cast .Usize o).val = o.val := by scalar_tac
    have hs : ¬ (UScalar.cast .Usize o < L) := fun h2 => by
      have : (UScalar.cast .Usize o).val < L.val := h2
      omega
    simp only [show at_ < s.count from h, show at_ < L from inside, ↓reduceIte, read,
      lift, bind_ok, hs, inc]
    exact ih
  | @lose s at_ at1 rows o q0 q h inside read good row lost inc _ ih =>
    unfold lookup.lose_all_loop
    have hcast : (UScalar.cast .Usize o).val = o.val := by scalar_tac
    have hs : UScalar.cast .Usize o < L := by
      show (UScalar.cast .Usize o).val < L.val
      omega
    simp only [show at_ < s.count from h, show at_ < L from inside, ↓reduceIte, read,
      lift, bind_ok, bind_tc_ok, hs, Array.index_mut_usize, row, Aeneas.Std.uncurry_apply_pair, lost, inc]
    exact ih

/-- The effect of `lookup::lose_all`: the rounds from position `0`; the order
and count are kept. -/
theorem lose_all_effect (s s' : slots.Slots (Pending S A) L) (key now : U64) :
    lookup.lose_all s key now = ok s' ↔
      ∃ rows, LoseFrom key now s 0#usize rows ∧ s' = { s with rows := rows } := by
  unfold lookup.lose_all
  constructor
  · intro h
    obtain ⟨r, hloop, h⟩ := bind_ok_inv h
    obtain ⟨rows, hrel, rfl⟩ := loop_sound key now s 0#usize r hloop
    change (ok { s with rows := rows } : Result _) = ok s' at h
    rw [ok.injEq] at h
    exact ⟨rows, hrel, h.symm⟩
  · rintro ⟨rows, hrel, rfl⟩
    rw [loop_complete key now hrel, bind_ok]
    rfl

end DnsEffect.Lookup

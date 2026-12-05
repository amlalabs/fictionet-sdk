import FictionetEngineDns
import DnsEngine.Effect.Lookup.RoundPlace
import DnsEngine.Effect.Slots.ShiftUp

/-! # `lookup::leave_round`, the one place proofs read it

`removeServer`'s `tried`: the round without server `server`. When the
server has a place in the round, the later entries move up one position
(`dropped`) and the round's length drops by one; otherwise nothing changes.
`leave_round_effect` is the only proof that reads the loop
`lookup.leave_round_loop`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lookup

variable {S A : Usize}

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

private theorem usize_pred (a : Usize) (h : 0 < a.val) :
    ∃ c : Usize, a - 1#usize = ok c ∧ c.val = a.val - 1 := by
  obtain ⟨c, hc, hv⟩ := ok_of_spec (UScalar.sub_spec (x := a) (y := 1#usize) (by scalar_tac))
  exact ⟨c, hc, by simp at hv; omega⟩

private theorem index_lt {α : Type} {n : Usize} {v : Array α n} {i : Usize} {x : α}
    (h : Array.index_usize v i = ok x) : i.val < v.val.length := by
  unfold Array.index_usize at h
  rw [Array.getElem?_Usize_eq] at h
  by_contra hn
  rw [List.getElem?_eq_none_iff.mpr (by omega)] at h
  have h1 : (ok x : Result α) ⦃ fun _ => True ⦄ := by simp
  rw [← h] at h1; simp at h1

/-- The round with its entry at `place` taken out, the later ones up one. -/
def dropped (p : Pending S A) (place : Nat) : Array U8 S :=
  Array.from (DnsEffect.Slots.shiftUp p.round.val (place + 1) p.round_count.val)
    (by rw [DnsEffect.Slots.shiftUp_length, p.round.property])

theorem dropped_val (p : Pending S A) (place : Nat) :
    (dropped p place).val = DnsEffect.Slots.shiftUp p.round.val (place + 1) p.round_count.val := by
  simp only [dropped, Array.from_val]

/-- What `leave_round` does. -/
inductive LeaveRound (p : Pending S A) (server : Usize) : Pending S A → Prop
  | absent {place : Usize} (find : lookup.round_place p server = ok place)
      (out : p.round_count.val ≤ place.val) : LeaveRound p server p
  | present {place c : Usize} (find : lookup.round_place p server = ok place)
      (inside : place.val < p.round_count.val) (fits : p.round_count.val ≤ S.val)
      (dec : p.round_count - 1#usize = ok c) :
      LeaveRound p server { p with round := dropped p place.val, round_count := c }

private theorem loop_eq (o cur : Array U8 S) (count place at_ : Usize) (fits : count.val ≤ S.val)
    (hpa : place.val ≤ at_.val) (hac : at_.val + 1 ≤ count.val)
    (hcur : cur.val = DnsEffect.Slots.shiftUp o.val (place.val + 1) (at_.val + 1)) :
    lookup.leave_round_loop cur count at_ =
      ok (Array.from (DnsEffect.Slots.shiftUp o.val (place.val + 1) count.val)
        (by rw [DnsEffect.Slots.shiftUp_length, o.property])) := by
  unfold lookup.leave_round_loop
  have hol : o.val.length = S.val := o.property
  have hcl : cur.val.length = S.val := cur.property
  obtain ⟨i, hi, hiv⟩ := usize_succ at_ count (by omega)
  simp only [hi, bind_ok]
  by_cases hc : i < count
  · have hcv : i.val < count.val := hc
    have hl : i.val < cur.val.length := by omega
    have hio : i.val < o.val.length := by omega
    have hread : cur.val[i.val]'hl = o.val[i.val]'hio := by
      have h1 := DnsEffect.Slots.shiftUp_getElem? o.val (place.val + 1) (at_.val + 1) i.val
      rw [← hcur] at h1
      simp only [show ¬ (place.val + 1 ≤ i.val + 1 ∧ i.val + 1 < at_.val + 1 ∧
          i.val + 1 < o.val.length) by omega, ↓reduceIte, List.getElem?_eq_getElem hl,
        List.getElem?_eq_getElem hio, Option.some.injEq] at h1
      exact h1
    have hidx : Array.index_usize cur i = ok (cur.val[i.val]'hl) := by
      simp [Array.index_usize, List.getElem?_eq_getElem hl]
    obtain ⟨cur1, hu, hcur1⟩ := ok_of_spec (Array.update_spec cur at_ (cur.val[i.val]'hl)
      (by scalar_tac))
    rw [hread] at hcur1
    simp only [hc, ↓reduceIte, hidx, bind_ok, hu]
    apply loop_eq o cur1 count place i fits (by omega) (by omega)
    rw [hcur1, Array.set_val_eq]
    apply List.ext_getElem?; intro j
    rw [List.getElem?_set, hcur, DnsEffect.Slots.shiftUp_getElem?,
      DnsEffect.Slots.shiftUp_getElem?]
    by_cases hj : at_.val = j
    · simp only [hj, ↓reduceIte, DnsEffect.Slots.shiftUp_length,
        show j < o.val.length by omega,
        show place.val + 1 ≤ j + 1 ∧ j + 1 < i.val + 1 ∧ j + 1 < o.val.length by omega, and_self]
      simp [List.getElem?_eq_getElem hio, show j + 1 = i.val by omega]
    · simp only [hj, ↓reduceIte]
      by_cases hcnd : place.val + 1 ≤ j + 1 ∧ j + 1 < at_.val + 1 ∧ j + 1 < o.val.length
      · simp only [hcnd, and_self, ↓reduceIte,
          show place.val + 1 ≤ j + 1 ∧ j + 1 < i.val + 1 ∧ j + 1 < o.val.length by omega]
      · simp only [hcnd, ↓reduceIte,
          show ¬ (place.val + 1 ≤ j + 1 ∧ j + 1 < i.val + 1 ∧ j + 1 < o.val.length) by omega]
  · simp only [hc, ↓reduceIte]
    congr 1
    rw [Array.eq_iff, hcur, Array.from_val, show at_.val + 1 = count.val by scalar_tac]
termination_by count.val - at_.val
decreasing_by all_goals omega

private theorem loop_fits (cur r : Array U8 S) (count at_ : Usize)
    (h : lookup.leave_round_loop cur count at_ = ok r) (hlt : at_.val + 1 < count.val) :
    count.val ≤ S.val := by
  unfold lookup.leave_round_loop at h
  obtain ⟨i, hi, hiv⟩ := usize_succ at_ count (by omega)
  simp only [hi, bind_ok, show i < count from (by scalar_tac : i.val < count.val), ↓reduceIte] at h
  obtain ⟨x, hx, h⟩ := bind_ok_inv h
  obtain ⟨cur1, hu, h⟩ := bind_ok_inv h
  have hil : i.val < S.val := by have := index_lt hx; rw [cur.property] at this; exact this
  by_cases hnext : i.val + 1 < count.val
  · exact loop_fits cur1 r count i h hnext
  · omega
termination_by count.val - at_.val
decreasing_by all_goals omega

/-- The effect of `lookup::leave_round`. -/
theorem leave_round_effect (p p' : Pending S A) (server : Usize) :
    lookup.leave_round p server = ok p' ↔ LeaveRound p server p' := by
  unfold lookup.leave_round
  obtain ⟨place, hplace, hpv⟩ := round_place_spec p server
  rw [hplace, bind_ok]
  by_cases hin : place < p.round_count
  · have hinv : place.val < p.round_count.val := hin
    have hS : place.val < S.val := by
      have := roundHit_place p server.val (by rw [← hpv]; exact hinv)
      unfold roundHit at this; rw [← hpv] at this; simp at this; exact this.1
    simp only [hin, ↓reduceIte]
    constructor
    · intro h
      obtain ⟨a, ha, h⟩ := bind_ok_inv h
      obtain ⟨c, hc, h⟩ := bind_ok_inv h
      rw [ok.injEq] at h
      subst h
      have fits : p.round_count.val ≤ S.val := by
        by_cases hn : place.val + 1 < p.round_count.val
        · exact loop_fits p.round a p.round_count place ha hn
        · omega
      have hloop := loop_eq p.round p.round p.round_count place place fits (le_refl _) (by omega)
        (DnsEffect.Slots.shiftUp_of_le _ _ _ (le_refl _)).symm
      rw [hloop, ok.injEq] at ha
      subst ha
      exact .present hplace hinv fits hc
    · intro h
      cases h with
      | absent find out => rw [hplace, ok.injEq] at find; subst find; omega
      | present find _ fits dec =>
        rw [hplace, ok.injEq] at find; subst find
        have hloop := loop_eq p.round p.round p.round_count place place fits (le_refl _)
          (by omega) (DnsEffect.Slots.shiftUp_of_le _ _ _ (le_refl _)).symm
        rw [hloop, bind_ok, dec, bind_ok]
        rfl
  · have hinv : p.round_count.val ≤ place.val := by scalar_tac
    simp only [hin, ↓reduceIte, ok.injEq]
    constructor
    · rintro rfl; exact .absent hplace hinv
    · intro h
      cases h with
      | absent _ _ => rfl
      | present find inside _ _ => rw [hplace, ok.injEq] at find; subst find; omega

end DnsEffect.Lookup

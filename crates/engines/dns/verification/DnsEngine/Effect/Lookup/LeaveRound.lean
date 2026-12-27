import FictionetEngineDns
import DnsEngine.Effect.Lookup.RoundPlace
import DnsEngine.Effect.Slots.ShiftUp
import CoreProofs.Lemmas.Loop.For
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Lib.Scalar

/-! # `lookup::leave_round`, the one place proofs read it

`removeServer`'s `tried`: the round without server `server`. When the
server has a place in the round, the later entries move up one position
(`dropped`) and the round's length drops by one; otherwise nothing changes.

`leave_round_effect` states what it does; this file is the only one that unfolds
`lookup.leave_round`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib
open Loop

set_option autoImplicit false

namespace DnsEffect.Lookup

variable {S A : Usize}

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
  obtain ⟨i, hi, hiv⟩ := loopIndex_next at_ count (by omega)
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
  obtain ⟨i, hi, hiv⟩ := loopIndex_next at_ count (by omega)
  simp only [hi, bind_ok, show i < count from (by scalar_tac : i.val < count.val), ↓reduceIte] at h
  obtain ⟨x, hx, h⟩ := bind_ok_inv h
  obtain ⟨cur1, hu, h⟩ := bind_ok_inv h
  have hil : i.val < S.val := loopIndex_lt hx
  by_cases hnext : i.val + 1 < count.val
  · exact loop_fits cur1 r count i h hnext
  · omega
termination_by count.val - at_.val
decreasing_by all_goals omega

/-- The effect of `lookup::leave_round`. -/
theorem leave_round_effect (p p' : Pending S A) (server : Usize) :
    lookup.leave_round p server = ok p' ↔ LeaveRound p server p' := by
  unfold lookup.leave_round
  obtain ⟨place, hpv⟩ := usize_of_le (roundPlace_le p server.val)
  have hplace := (round_place_effect p server place).mpr hpv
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

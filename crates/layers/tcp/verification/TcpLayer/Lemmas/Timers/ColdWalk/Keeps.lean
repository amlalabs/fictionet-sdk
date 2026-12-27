import FictionetLayerTcp
import TcpLayer.Effect.Tcp.ChooseRowsColdLoop
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult

/-! # What the cold walk keeps

`Tcp.choose_rows_cold_loop` offers the rows one after another while the
head owed reset is deferred. Each round is one `Tcp.offer` at the row
`at`, or two: when the first offer moved the row's abort reset onto the
owed ring (`prepared = Reset`), the walk clears `prepared` and offers the
row once more for its own segment. Every round raises `seen`, so the walk
ends within `count - seen` rounds.

Whatever every `Tcp.offer` keeps, and clearing `prepared` keeps, the walk
keeps. When the walk answers a row's segment `some (row, len)`, the state
it ends in is the one an offer answered (`some len`) from a state that
had the property, and that offer prepared `Row row`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerColdWalk

open TcpLayerArrive (bind_ok_inv ok_inj add_ok)

section
variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- The walk's answer `o`, ending in `s'`: a row's segment comes from an
offer at a row inside the walk (`at0 < count` when `Bound`), made from a
state with `P`, that prepared that row. -/
def Answered (P : Tcp M Bf Rn Rw Ow → Prop) (now : U64) (count : Usize) (Bound : Prop)
    (o : Option (Usize × Usize)) (s' : Tcp M Bf Rn Rw Ow) : Prop :=
  ∀ row len, o = some (row, len) → s'.prepared = Prepared.Row row ∧
    ∃ s0 at0, (Bound → at0.val < count.val) ∧ P s0 ∧
      Tcp.offer mem s0 at0 now = ok (some len, s')

/-- One round of the walk at `at'` from a state with `P`, where every
offer at a place satisfying `A` keeps `P`: the general step both forms
below share. -/
private theorem round
    (P : Tcp M Bf Rn Rw Ow → Prop) (now : U64) (count : Usize) (Bound : Prop)
    (hnothing : ∀ s, P s → P { s with prepared := Prepared.Nothing })
    (s s' : Tcp M Bf Rn Rw Ow) (at' seen : Usize) (o : Option (Usize × Usize))
    (hat : Bound → at'.val < count.val)
    (hoff : ∀ s o s', P s → Tcp.offer mem s at' now = ok (o, s') → P s')
    (hP : P s)
    (move : ∀ t, P t → ∀ seen1 at1 : Usize, seen + 1#usize = ok seen1 → at' + 1#usize = ok at1 →
      (if at1 = count then Tcp.choose_rows_cold_loop mem t now count 0#usize seen1
        else Tcp.choose_rows_cold_loop mem t now count at1 seen1) = ok (o, s') →
      P s' ∧ Answered mem P now count Bound o s')
    (hlt : seen.val < count.val)
    (h : Tcp.choose_rows_cold_loop mem s now count at' seen = ok (o, s')) :
    P s' ∧ Answered mem P now count Bound o s' := by
  rw [TcpEffect.Tcp.choose_rows_cold_loop_eq] at h
  have hlt' : seen < count := hlt
  simp only [hlt', ↓reduceIte] at h
  obtain ⟨⟨o1, s1⟩, h1, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have P1 := hoff s o1 s1 hP h1
  cases o1 with
  | none =>
    obtain ⟨seen1, hs1, h⟩ := bind_ok_inv h
    obtain ⟨at1, ha1, h⟩ := bind_ok_inv h
    exact move s1 P1 seen1 at1 hs1 ha1 h
  | some len =>
    cases hp : s1.prepared with
    | Nothing =>
      simp only [hp] at h
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
      subst e1 e2
      exact ⟨P1, fun _ _ hc => by cases hc⟩
    | Row row =>
      simp only [hp] at h
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
      subst e1 e2
      exact ⟨P1, fun r l hc => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hc)
        exact ⟨hp, s, at', hat, hP, h1⟩⟩
    | Reset =>
      simp only [hp] at h
      obtain ⟨⟨o2, s2⟩, h2, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      have P0 := hnothing s1 P1
      have P2 := hoff _ o2 s2 P0 h2
      cases o2 with
      | none =>
        obtain ⟨seen1, hs1, h⟩ := bind_ok_inv h
        obtain ⟨at1, ha1, h⟩ := bind_ok_inv h
        exact move s2 P2 seen1 at1 hs1 ha1 h
      | some len1 =>
        cases hp2 : s2.prepared with
        | Nothing =>
          simp only [hp2] at h
          obtain ⟨seen1, hs1, h⟩ := bind_ok_inv h
          obtain ⟨at1, ha1, h⟩ := bind_ok_inv h
          exact move s2 P2 seen1 at1 hs1 ha1 h
        | Reset =>
          simp only [hp2] at h
          obtain ⟨seen1, hs1, h⟩ := bind_ok_inv h
          obtain ⟨at1, ha1, h⟩ := bind_ok_inv h
          exact move _ (hnothing s2 P2) seen1 at1 hs1 ha1 h
        | Row row =>
          simp only [hp2] at h
          obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
          subst e1 e2
          exact ⟨P2, fun r l hc => by
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hc)
            exact ⟨hp2, _, at', hat, P0, h2⟩⟩

/-- If every `Tcp.offer` keeps `P` and clearing `prepared` keeps `P`, the
cold walk keeps `P`, and a row's segment it answers comes from an offer
made from a state with `P` that prepared that row. -/
theorem keeps
    (P : Tcp M Bf Rn Rw Ow → Prop) (now : U64) (count : Usize)
    (hoff : ∀ s at' o s', P s → Tcp.offer mem s at' now = ok (o, s') → P s')
    (hnothing : ∀ s, P s → P { s with prepared := Prepared.Nothing }) :
    ∀ (fuel : Nat) (s s' : Tcp M Bf Rn Rw Ow) (at' seen : Usize) (o : Option (Usize × Usize)),
      count.val - seen.val ≤ fuel → P s →
      Tcp.choose_rows_cold_loop mem s now count at' seen = ok (o, s') →
      P s' ∧ Answered mem P now count False o s' := by
  intro fuel
  induction fuel with
  | zero =>
    intro s s' at' seen o hfuel hP h
    rw [TcpEffect.Tcp.choose_rows_cold_loop_eq] at h
    have hge : ¬ (seen < count) := fun hlt => by have : seen.val < count.val := hlt; omega
    simp only [hge, ↓reduceIte] at h
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
    subst e1 e2
    exact ⟨hP, fun _ _ hc => by cases hc⟩
  | succ fuel ih =>
    intro s s' at' seen o hfuel hP h
    by_cases hlt : seen.val < count.val
    · refine round mem P now count False hnothing s s' at' seen o (fun hf => hf.elim)
        (fun s o s' => hoff s at' o s') hP ?_ hlt h
      intro t ht seen1 at1 hs1 _ h
      have hs1v : seen1.val = seen.val + 1 := add_ok _ _ _ hs1
      split at h
      · exact ih t s' 0#usize seen1 o (by omega) ht h
      · exact ih t s' at1 seen1 o (by omega) ht h
    · rw [TcpEffect.Tcp.choose_rows_cold_loop_eq] at h
      have hge : ¬ (seen < count) := hlt
      simp only [hge, ↓reduceIte] at h
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
      subst e1 e2
      exact ⟨hP, fun _ _ hc => by cases hc⟩

/-- `keeps` for a `P` that offers keep only at a row inside the walk
(`at' < count`): the walk starts inside it whenever it has a round to
make, and the answer's offer was made at a row inside it. -/
theorem keeps_lt
    (P : Tcp M Bf Rn Rw Ow → Prop) (now : U64) (count : Usize)
    (hoff : ∀ s at' o s', at'.val < count.val → P s →
      Tcp.offer mem s at' now = ok (o, s') → P s')
    (hnothing : ∀ s, P s → P { s with prepared := Prepared.Nothing }) :
    ∀ (fuel : Nat) (s s' : Tcp M Bf Rn Rw Ow) (at' seen : Usize) (o : Option (Usize × Usize)),
      count.val - seen.val ≤ fuel → (seen.val < count.val → at'.val < count.val) → P s →
      Tcp.choose_rows_cold_loop mem s now count at' seen = ok (o, s') →
      P s' ∧ Answered mem P now count True o s' := by
  intro fuel
  induction fuel with
  | zero =>
    intro s s' at' seen o hfuel _ hP h
    rw [TcpEffect.Tcp.choose_rows_cold_loop_eq] at h
    have hge : ¬ (seen < count) := fun hlt => by have : seen.val < count.val := hlt; omega
    simp only [hge, ↓reduceIte] at h
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
    subst e1 e2
    exact ⟨hP, fun _ _ hc => by cases hc⟩
  | succ fuel ih =>
    intro s s' at' seen o hfuel hat hP h
    by_cases hlt : seen.val < count.val
    · have hat' := hat hlt
      refine round mem P now count True hnothing s s' at' seen o (fun _ => hat')
        (fun s o s' => hoff s at' o s' hat') hP ?_ hlt h
      intro t ht seen1 at1 hs1 ha1 h
      have hs1v : seen1.val = seen.val + 1 := add_ok _ _ _ hs1
      have ha1v : at1.val = at'.val + 1 := add_ok _ _ _ ha1
      split at h
      · have h0 : (0#usize).val = 0 := by simp
        exact ih t s' 0#usize seen1 o (by omega) (fun _ => by omega) ht h
      · rename_i hne
        have hne' : at1.val ≠ count.val := fun he => hne (UScalar.eq_of_val_eq he)
        exact ih t s' at1 seen1 o (by omega) (fun _ => by omega) ht h
    · rw [TcpEffect.Tcp.choose_rows_cold_loop_eq] at h
      have hge : ¬ (seen < count) := hlt
      simp only [hge, ↓reduceIte] at h
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
      subst e1 e2
      exact ⟨hP, fun _ _ hc => by cases hc⟩

end
end TcpLayerColdWalk

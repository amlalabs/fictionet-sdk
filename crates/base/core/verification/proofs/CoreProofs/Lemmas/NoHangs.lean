module

public import LayerNoHangs

@[expose] public section

/-! # Proving `NoHangs` from a measure

The kit a layer's `<layer>_no_hangs` is built from (`docs/writing-proofs.md` 9.6).

* `keepsStep_of_meetsRfc`, `keepsRest_of_meetsRfc`: the moves keep the
  states `MeetsRfc` relates, `fun s => ∃ l h, Rel s l h`. Proved once here
  from `MeetsRfc.pull` and `MeetsRfc.prepare`.
* `step_lowers`: a measure every kind of `Step` lowers (`taken`, `up`,
  `emit`, `unsent`, `deferred`), one premise per kind, is lowered by every
  `Step`. A layer proves one `<call>_lowers` per kind and hands them here.
* `rest_rank_le`: a rank that `prepare` answering `none` and `pull`
  answering `Nothing` do not raise (`MeetsRfc.progress`' second and third
  clauses) is not raised by a `Rest`.
* `Silent.length_le`: `n` silent moves in a row lower a measure `n` times,
  so `n` is at most the measure at the start.
* `NoHangs.of_measure`: from moves that keep `P`, a measure of work at
  `now` that is at most `ticks` on `P`-states and that every `Step` and
  every `Rest` after which the wake has come lowers, and a rank of the form
  `NoHangs.wakes` asks, the layer meets `NoHangs m P ticks`.
* `NoHangs.of_meetsRfc`: the same with `P` the states `MeetsRfc` relates,
  the moves kept by the two lemmas above. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

section NoHangsKit

variable {S Bl Ab Rq Rd Rf Ur N K E B U W D Q A : Type}
  {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {api : Api S Q A} {r : Rfc E B U W D}
  {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
  {bound : Nat} {back : Rf → Bl → Prop} {backUp : Ur → Ab → Prop}
  {Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
  {sized : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop} {fills : Option (Rq → Nat)} {allow : Bool}
  {arrivalEvidence : Option (Bl → Prop)}

/-- Every `Step` keeps the states `MeetsRfc` relates. -/
theorem keepsStep_of_meetsRfc
    (hm : MeetsRfc m api r rd bound back backUp Rel sized sizedDown allow arrivalEvidence fills)
    {now : U64} {s s' : S} {sent : Bool} (p : ∃ l h, Rel s l h)
    (st : Step m now s sent s') : ∃ l h, Rel s' l h := by
  obtain ⟨l, h, rel⟩ := p
  cases st with
  | taken e =>
    obtain ⟨_, _, es, e', rel', _⟩ := hm.pull now rel
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact ⟨_, _, rel'⟩
  | up e =>
    obtain ⟨_, _, es, e', rel', _⟩ := hm.pull now rel
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact ⟨_, _, rel'⟩
  | emit e len w =>
    obtain ⟨o, s₁, es, e', _, _, some', _⟩ := hm.prepare now rel
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    obtain ⟨_, _, _, emits, _, _⟩ := some' _ rfl
    obtain ⟨_, _, _, w', _, rel', _⟩ := emits _ len
    rw [w] at w'
    simp only [ok.injEq, Prod.mk.injEq] at w'
    obtain ⟨rfl, rfl⟩ := w'
    exact ⟨_, _, rel'⟩
  | unsent e u =>
    obtain ⟨o, s₁, es, e', _, _, some', _⟩ := hm.prepare now rel
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    obtain ⟨_, _, _, _, unsents, _⟩ := some' _ rfl
    obtain ⟨_, _, u', rel', _⟩ := unsents _
    rw [u] at u'
    simp only [ok.injEq] at u'
    subst u'
    exact ⟨_, _, rel'⟩
  | deferred e d =>
    obtain ⟨o, s₁, es, e', _, _, some', _⟩ := hm.prepare now rel
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    obtain ⟨_, _, _, _, _, ⟨_, _, d', rel', _⟩⟩ := some' _ rfl
    rw [d] at d'
    simp only [ok.injEq] at d'
    subst d'
    exact ⟨_, _, rel'.1⟩

/-- Every `Rest` keeps the states `MeetsRfc` relates. -/
theorem keepsRest_of_meetsRfc
    (hm : MeetsRfc m api r rd bound back backUp Rel sized sizedDown allow arrivalEvidence fills)
    {now : U64} {s s' : S} (p : ∃ l h, Rel s l h)
    (rest : Rest m now s s') : ∃ l h, Rel s' l h := by
  obtain ⟨l, h, rel⟩ := p
  obtain ⟨s₁, e, pl⟩ := rest
  obtain ⟨o, s₁', es, e', rel₁, _⟩ := hm.prepare now rel
  rw [e] at e'
  simp only [ok.injEq, Prod.mk.injEq] at e'
  obtain ⟨rfl, rfl⟩ := e'
  obtain ⟨_, _, _, pl', rel', _⟩ := hm.pull now rel₁
  rw [pl] at pl'
  simp only [ok.injEq, Prod.mk.injEq] at pl'
  obtain ⟨rfl, rfl⟩ := pl'
  exact ⟨_, _, rel'⟩

/-- A measure lowered by each kind of `Step` is lowered by every `Step`. -/
theorem step_lowers {now : U64} (P : S → Prop) (work : S → Nat)
    (taken : ∀ {s s'}, P s → m.pull s now = ok (.Taken, s') → work s' < work s)
    (up : ∀ {s s' x}, P s → m.pull s now = ok (.Up x, s') → work s' < work s)
    (emit : ∀ {s s₁ s' hd} {out out' : Slice U8},
      P s → m.LayerInst.prepare s now = ok (some hd, s₁) → out.length = hd.len.val →
      m.LayerInst.emit s₁ now out = ok (s', out') → work s' < work s)
    (unsent : ∀ {s s₁ s' hd} {f : N},
      P s → m.LayerInst.prepare s now = ok (some hd, s₁) →
      m.LayerInst.unsent s₁ now f = ok s' → work s' < work s)
    (deferred : ∀ {s s₁ s' hd},
      P s → m.LayerInst.prepare s now = ok (some hd, s₁) →
      m.LayerInst.deferred s₁ now = ok s' → work s' < work s)
    {s s' : S} {sent : Bool} (p : P s) (st : Step m now s sent s') : work s' < work s := by
  cases st with
  | taken e => exact taken p e
  | up e => exact up p e
  | emit e len w => exact emit p e len w
  | unsent e u => exact unsent p e u
  | deferred e d => exact deferred p e d

/-- A rank that a quiet `prepare` and a `pull` answering `Nothing` do not
raise is not raised by a `Rest`. The premises are the second and third
clauses of `MeetsRfc.progress`. -/
theorem rest_rank_le
    (hm : MeetsRfc m api r rd bound back backUp Rel sized sizedDown allow arrivalEvidence fills) (rank : S → Nat)
    (pullNothing : ∀ {s l h} (now : U64) s', Rel s l h → m.pull s now = ok (.Nothing, s') →
      rank s' ≤ rank s)
    (prepareNone : ∀ {s l h} (now : U64) s', Rel s l h →
      m.LayerInst.prepare s now = ok (none, s') → rank s' ≤ rank s)
    {now : U64} {s s' : S} (p : ∃ l h, Rel s l h) (rest : Rest m now s s') :
    rank s' ≤ rank s := by
  obtain ⟨l, h, rel⟩ := p
  obtain ⟨s₁, e, pl⟩ := rest
  obtain ⟨o, s₁', es, e', rel₁, _⟩ := hm.prepare now rel
  rw [e] at e'
  simp only [ok.injEq, Prod.mk.injEq] at e'
  obtain ⟨rfl, rfl⟩ := e'
  exact Nat.le_trans (pullNothing now _ rel₁ pl) (prepareNone now _ rel e)

/-- `n` silent moves in a row from a `P`-state, each lowering `work now`,
number at most `work now` at the start. -/
theorem Silent.length_le {P : S → Prop} {now : U64} (work : S → Nat)
    (keepsStep : ∀ {s s' : S} {sent : Bool}, P s → Step m now s sent s' → P s')
    (keepsRest : ∀ {s s' : S}, P s → Rest m now s s' → P s')
    (stepLowers : ∀ {s s' : S} {sent : Bool}, P s → Step m now s sent s' → work s' < work s)
    (restLowers : ∀ {s s' : S} {w : U64}, P s → Rest m now s s' →
      m.LayerInst.wake s' = ok w → w.val ≤ now.val → w.val ≠ U64.max → work s' < work s)
    {s s' : S} {n : Nat} (p : P s) (run : Silent m now s n s') : n + work s' ≤ work s := by
  induction run with
  | nil => omega
  | step st _ ih =>
    have := stepLowers p st
    have := ih (keepsStep p st)
    omega
  | rest re ew le ne _ ih =>
    have := restLowers p re ew le ne
    have := ih (keepsRest p re)
    omega

/-- **`NoHangs` from a measure.** Moves that keep `P`; a measure of the
work left at `now`, at most `ticks` on `P`-states, that every `Step` and
every `Rest` after which the wake has come lowers; and a rank of the form
`NoHangs.wakes` asks. -/
theorem NoHangs.of_measure {P : S → Prop} {ticks : Nat}
    (keepsStep : ∀ {now : U64} {s s' : S} {sent : Bool}, P s → Step m now s sent s' → P s')
    (keepsRest : ∀ {now : U64} {s s' : S}, P s → Rest m now s s' → P s')
    (work : U64 → S → Nat)
    (bounded : ∀ {now : U64} {s : S}, now.val < U64.max / 2 → P s → work now s ≤ ticks)
    (stepLowers : ∀ {now : U64} {s s' : S} {sent : Bool}, now.val < U64.max / 2 → P s →
      Step m now s sent s' → work now s' < work now s)
    (restLowers : ∀ {now : U64} {s s' : S} {w : U64}, now.val < U64.max / 2 → P s →
      Rest m now s s' → m.LayerInst.wake s' = ok w → w.val ≤ now.val → w.val ≠ U64.max →
      work now s' < work now s)
    (rank : S → Nat)
    (rankStep : ∀ {now : U64} {s s' : S} {w : U64}, now.val < U64.max / 2 → P s →
      m.LayerInst.wake s = ok w → w.val ≤ now.val → Step m now s false s' → rank s' ≤ rank s)
    (rankRest : ∀ {now : U64} {s s' : S} {w : U64}, now.val < U64.max / 2 → P s →
      m.LayerInst.wake s = ok w → w.val ≤ now.val → Rest m now s s' → rank s' ≤ rank s)
    (rankWake : ∀ {now : U64} {s s₁ s' : S} {n : Nat} {w w' : U64}, now.val < U64.max / 2 →
      P s → m.LayerInst.wake s = ok w → w.val ≤ now.val →
      Quiet m now s n s₁ → Rest m now s₁ s' →
      m.LayerInst.wake s' = ok w' → now.val < w'.val →
      w'.val = U64.max ∨ rank s' < rank s) :
    NoHangs m P ticks where
  keepsStep := keepsStep
  keepsRest := keepsRest
  silent := by
    intro now s s' early p run
    have := Silent.length_le (work now) keepsStep keepsRest (stepLowers early)
      (restLowers early) p run
    have := bounded early p
    omega
  ends := ⟨work, stepLowers, restLowers⟩
  wakes := ⟨rank, rankStep, rankRest, rankWake⟩

/-- **`NoHangs` of a layer that meets its RFC spec**, on the states its
relation relates: the moves are kept by `MeetsRfc`, and the rest is
`NoHangs.of_measure`'s. -/
theorem NoHangs.of_meetsRfc {ticks : Nat}
    (hm : MeetsRfc m api r rd bound back backUp Rel sized sizedDown allow arrivalEvidence fills)
    (work : U64 → S → Nat)
    (bounded : ∀ {now : U64} {s : S}, now.val < U64.max / 2 → (∃ l h, Rel s l h) →
      work now s ≤ ticks)
    (stepLowers : ∀ {now : U64} {s s' : S} {sent : Bool}, now.val < U64.max / 2 →
      (∃ l h, Rel s l h) → Step m now s sent s' → work now s' < work now s)
    (restLowers : ∀ {now : U64} {s s' : S} {w : U64}, now.val < U64.max / 2 →
      (∃ l h, Rel s l h) → Rest m now s s' → m.LayerInst.wake s' = ok w → w.val ≤ now.val →
      w.val ≠ U64.max → work now s' < work now s)
    (rank : S → Nat)
    (rankStep : ∀ {now : U64} {s s' : S} {w : U64}, now.val < U64.max / 2 →
      (∃ l h, Rel s l h) → m.LayerInst.wake s = ok w → w.val ≤ now.val →
      Step m now s false s' → rank s' ≤ rank s)
    (rankRest : ∀ {now : U64} {s s' : S} {w : U64}, now.val < U64.max / 2 →
      (∃ l h, Rel s l h) → m.LayerInst.wake s = ok w → w.val ≤ now.val →
      Rest m now s s' → rank s' ≤ rank s)
    (rankWake : ∀ {now : U64} {s s₁ s' : S} {n : Nat} {w w' : U64}, now.val < U64.max / 2 →
      (∃ l h, Rel s l h) → m.LayerInst.wake s = ok w → w.val ≤ now.val →
      Quiet m now s n s₁ → Rest m now s₁ s' →
      m.LayerInst.wake s' = ok w' → now.val < w'.val →
      w'.val = U64.max ∨ rank s' < rank s) :
    NoHangs m (fun s => ∃ l h, Rel s l h) ticks :=
  NoHangs.of_measure (keepsStep_of_meetsRfc hm) (keepsRest_of_meetsRfc hm) work bounded
    stepLowers restLowers rank rankStep rankRest rankWake

end NoHangsKit

/-! ## The kit on `LayerNoHangs.lean`'s quiet layer -/

section Example

variable {S Bl Ab Rq Rd Rf Ur N : Type}

/-- `nothing_quiet` again, through `NoHangs.of_measure` with a zero
measure and a zero rank. -/
example (wake : U64) (never : wake.val = U64.max) :
    NoHangs (nothing S Bl Ab Rf Ur Rq Rd N wake) (fun _ => True) 0 := by
  have noStep : ∀ {now : U64} {s s' : S} {sent : Bool},
      ¬ Step (nothing S Bl Ab Rf Ur Rq Rd N wake) now s sent s' := by
    intro now s s' sent st
    cases st with
    | taken e => simp [nothing] at e
    | up e => simp [nothing] at e
    | emit e _ _ => simp [nothing] at e
    | unsent e _ => simp [nothing] at e
    | deferred e _ => simp [nothing] at e
  have wakeIs : ∀ {s : S} {w : U64},
      (nothing S Bl Ab Rf Ur Rq Rd N wake).LayerInst.wake s = ok w → w.val = U64.max := by
    intro s w e
    simp only [nothing, ok.injEq] at e
    subst e
    exact never
  exact NoHangs.of_measure (fun _ st => (noStep st).elim) (fun _ _ => trivial)
    (fun _ _ => 0) (fun _ _ => Nat.le_refl _) (fun _ _ st => (noStep st).elim)
    (fun _ _ _ ew _ ne => (ne (wakeIs ew)).elim)
    (fun _ => 0) (fun _ _ _ _ st => (noStep st).elim) (fun _ _ _ _ _ => Nat.le_refl _)
    (fun _ _ _ _ _ _ ew' _ => Or.inl (wakeIs ew'))

end Example

#print axioms keepsStep_of_meetsRfc
#print axioms keepsRest_of_meetsRfc
#print axioms step_lowers
#print axioms rest_rank_le
#print axioms Silent.length_le
#print axioms NoHangs.of_measure
#print axioms NoHangs.of_meetsRfc

end Calls
end Machines

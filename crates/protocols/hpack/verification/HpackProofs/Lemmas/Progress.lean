module

public import HpackProofs.Lemmas.Interleave
public import HpackProofs.Lemmas.Fields

@[expose] public section

set_option autoImplicit false

/-! # A block part way through

`Progress L budget c₀ bs first started met c rest done`: decoding the block
`bs` from context `c₀` has read and applied representations up to the
octets `rest`, giving the fields `done` and the context `c`. The rest of the
block decides the result (`interleave` of the whole is `interleave` of the
rest after `done`), the fields so far fit the budget, and an expansion past
the budget in the rest is one in the whole (`Exceeds`). This file imports no
translation. -/

namespace HpackRefines

open Hpack Hpack.Reference

/-- The representations of `bytes`, read and applied in order from `ctx`,
reach a field that does not fit the budget left after the fields before it:
where the decoder stops for room. The octets after that field are not read.
Each field is charged its entry size (RFC 7541 Section 4.1), an indexed one
too. -/
inductive Exceeds (L : Limits) : Nat → Ctx → Bytes → Prop where
  | field {budget ctx bytes rest rep out next} :
      RepWire L.policy rep bytes → step ctx rep = some (some out, next) →
      budget < entrySize out.field → Exceeds L budget ctx (bytes ++ rest)
  | next {budget ctx bytes rest rep out next} :
      RepWire L.policy rep bytes → step ctx rep = some (out, next) →
      out.elim 0 (entrySize ∘ Decoded.field) ≤ budget →
      Exceeds L (budget - out.elim 0 (entrySize ∘ Decoded.field)) next rest →
      Exceeds L budget ctx (bytes ++ rest)

/-- The state of decoding a block part way through. -/
structure Progress (L : Limits) (budget : Nat) (c₀ : Ctx) (bs : Bytes) (first started met : Bool)
    (c : Ctx) (rest : Bytes) (done : List Decoded) : Prop where
  run : interleave L bs.length true false c₀.pendingMin.isNone c₀ bs =
    (interleave L rest.length first started met c rest).map fun q => (done ++ q.1, q.2)
  fits : charge done ≤ budget
  exceeds : Exceeds L (budget - charge done) c rest → Exceeds L budget c₀ bs

theorem Progress.start (L : Limits) (budget : Nat) (c₀ : Ctx) (bs : Bytes) :
    Progress L budget c₀ bs true false c₀.pendingMin.isNone c₀ bs [] := by
  refine ⟨?_, Nat.zero_le _, fun h => by rw [charge_nil, Nat.sub_zero] at h; exact h⟩
  cases e : interleave L bs.length true false c₀.pendingMin.isNone c₀ bs <;> simp

/-- One representation read and applied, its field within the budget. -/
theorem Progress.next {L : Limits} {budget : Nat} {c₀ : Ctx} {bs : Bytes} {first started met : Bool}
    {c : Ctx} {rest : Bytes} {done : List Decoded}
    (p : Progress L budget c₀ bs first started met c rest done) {r : Rep} {rest' : Bytes}
    {o : Option Decoded} {c' : Ctx} (hr : readRep L started rest = some (r, rest'))
    (hs : step c r = some (o, c')) (hfit : charge (done ++ o.toList) ≤ budget) :
    Progress L budget c₀ bs false (started || !r.isSizeUpdate) (metAfter first r c.pendingMin met)
      c' rest' (done ++ o.toList) := by
  obtain ⟨a, hsplit, hwire, -⟩ := readRep_sound L started rest rest' r hr
  have hlt := readRep_shorter L started hr
  have hca : charge (done ++ o.toList) = charge done + o.elim 0 (entrySize ∘ Decoded.field) := by
    rw [charge_append]; cases o <;> simp [charge_singleton, charge_nil]
  refine ⟨?_, hfit, ?_⟩
  · rw [p.run]
    cases rest with
    | nil => simp at hlt
    | cons b tl =>
      rw [show (b :: tl).length = tl.length + 1 from rfl, interleave_cons, hr]
      simp only [hs]
      rw [interleave_fuel L tl.length _ _ _ _ rest' (by simp at hlt; omega)]
      cases interleave L rest'.length false (started || !r.isSizeUpdate)
        (metAfter first r c.pendingMin met) c' rest' <;> simp [List.append_assoc]
  · intro h
    apply p.exceeds
    rw [hsplit]
    refine Exceeds.next hwire hs (by rw [hca] at hfit; omega) ?_
    have : budget - charge done - o.elim 0 (entrySize ∘ Decoded.field) =
        budget - charge (done ++ o.toList) := by rw [hca]; omega
    rw [this]; exact h

/-- The rest of the block does not decode: neither does the whole. -/
theorem Progress.dead {L : Limits} {budget : Nat} {c₀ : Ctx} {bs : Bytes} {first started met : Bool}
    {c : Ctx} {rest : Bytes} {done : List Decoded}
    (p : Progress L budget c₀ bs first started met c rest done)
    (h : interleave L rest.length first started met c rest = none) :
    interleave L bs.length true false c₀.pendingMin.isNone c₀ bs = none := by
  rw [p.run, h]; rfl

/-- The next representation does not read, or does not apply: the rest does
not decode. -/
theorem interleave_rep_none (L : Limits) (first started met : Bool) (c : Ctx) (rest : Bytes)
    (hne : rest ≠ [])
    (h : readRep L started rest = none ∨ ∃ r rest', readRep L started rest = some (r, rest') ∧
      step c r = none) :
    interleave L rest.length first started met c rest = none := by
  cases rest with
  | nil =>
    exact absurd rfl hne
  | cons b tl =>
    rw [show (b :: tl).length = tl.length + 1 from rfl, interleave_cons]
    rcases h with h | ⟨r, rest', h, hs⟩
    · rw [h]
    · rw [h]; simp only [hs]

/-- The next representation's field exceeds what is left of the budget. -/
theorem Progress.field {L : Limits} {budget : Nat} {c₀ : Ctx} {bs : Bytes} {first started met : Bool}
    {c : Ctx} {rest : Bytes} {done : List Decoded}
    (p : Progress L budget c₀ bs first started met c rest done) {r : Rep} {rest' : Bytes}
    {o : Decoded} {c' : Ctx} (hr : readRep L started rest = some (r, rest'))
    (hs : step c r = some (some o, c')) (big : budget - charge done < entrySize o.field) :
    Exceeds L budget c₀ bs := by
  obtain ⟨a, hsplit, hwire, -⟩ := readRep_sound L started rest rest' r hr
  apply p.exceeds
  rw [hsplit]
  exact Exceeds.field hwire hs big

/-- At the end of the block. -/
theorem Progress.finish {L : Limits} {budget : Nat} {c₀ : Ctx} {bs : Bytes} {first started met : Bool}
    {c : Ctx} {done : List Decoded}
    (p : Progress L budget c₀ bs first started met c [] done) :
    interleave L bs.length true false c₀.pendingMin.isNone c₀ bs =
      if met then some (done, c.endBlock) else none := by
  rw [p.run, interleave_nil]
  cases met <;> simp

end HpackRefines

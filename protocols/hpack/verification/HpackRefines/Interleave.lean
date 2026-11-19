module

public import HpackReference

@[expose] public section

set_option autoImplicit false

/-! # Reading and applying one representation at a time

`Hpack.Reference.decode` reads the whole block, checks the pending
reduction against the first representation, then runs the
representations. The Rust decoder reads one representation, applies it,
and goes on; it notes whether the pending reduction is met when the first
representation is a size update, and checks that note at the end.
`interleave` is that order, at the level of the spec, and
`interleave_eq_decode` shows it gives what `decode` gives. This file
imports no translation. -/

namespace HpackRefines

open Hpack Hpack.Reference

/-- Whether a first size update of `v` meets the pending reduction (the Rust `meets`). -/
def meetsSpec (p : Option Nat) (v : Nat) : Bool :=
  match p with
  | none => true
  | some m => decide (v ≤ m)

/-- The note the first representation leaves on whether the pending reduction is met. -/
def metAfter (first : Bool) (r : Rep) (pending : Option Nat) (met : Bool) : Bool :=
  match first, r with
  | true, .sizeUpdate v => meetsSpec pending v
  | _, _ => met

/-- The block read and applied one representation at a time, as `Decoder::decode` does: `first` is
whether no representation came yet, `met` whether the pending reduction is met so far. -/
def interleave (L : Limits) : Nat → Bool → Bool → Bool → Ctx → Bytes → Option (List Decoded × Ctx)
  | _, _, _, met, c, [] => if met then some ([], c.endBlock) else none
  | 0, _, _, _, _, _ :: _ => none
  | f + 1, first, started, met, c, b :: bs =>
    match readRep L started (b :: bs) with
    | none => none
    | some (r, rest) =>
      match step c r with
      | none => none
      | some (o, c') =>
        (interleave L f false (started || !r.isSizeUpdate) (metAfter first r c.pendingMin met)
          c' rest).map fun p => (o.toList ++ p.1, p.2)

theorem interleave_nil (L : Limits) (f : Nat) (first started met : Bool) (c : Ctx) :
    interleave L f first started met c [] = if met then some ([], c.endBlock) else none := by
  cases f <;> rfl

theorem interleave_cons (L : Limits) (f : Nat) (first started met : Bool) (c : Ctx) (b : UInt8)
    (bs : Bytes) :
    interleave L (f + 1) first started met c (b :: bs) =
      match readRep L started (b :: bs) with
      | none => none
      | some (r, rest) =>
        match step c r with
        | none => none
        | some (o, c') =>
          (interleave L f false (started || !r.isSizeUpdate) (metAfter first r c.pendingMin met)
            c' rest).map fun p => (o.toList ++ p.1, p.2) := rfl

/-- A representation read takes at least one octet. -/
theorem readRep_shorter (L : Limits) (started : Bool) {bs rest : Bytes} {r : Rep}
    (h : readRep L started bs = some (r, rest)) : rest.length < bs.length := by
  obtain ⟨a, rfl, wire, _⟩ := readRep_sound L started _ _ _ h
  have ne := repWire_ne_nil wire
  have : 0 < a.length := List.length_pos_iff.mpr ne
  simp only [List.length_append]
  omega

/-- Any fuel at least the block's length gives the same result. -/
theorem interleave_fuel_eq (L : Limits) :
    ∀ (f g : Nat) (first started met : Bool) (c : Ctx) (bs : Bytes),
      bs.length ≤ f → bs.length ≤ g →
      interleave L f first started met c bs = interleave L g first started met c bs := by
  intro f
  induction f with
  | zero =>
    intro g first started met c bs hf _
    cases bs with
    | nil => rw [interleave_nil, interleave_nil]
    | cons b bs => simp at hf
  | succ f ih =>
    intro g first started met c bs hf hg
    cases bs with
    | nil => rw [interleave_nil, interleave_nil]
    | cons b bs =>
      cases g with
      | zero => simp at hg
      | succ g =>
        rw [interleave_cons, interleave_cons]
        cases read : readRep L started (b :: bs) with
        | none => rfl
        | some p =>
          obtain ⟨r, rest⟩ := p
          have short := readRep_shorter L started read
          simp only [List.length_cons] at short hf hg
          simp only
          cases step c r with
          | none => rfl
          | some q =>
            obtain ⟨o, c'⟩ := q
            simp only
            rw [ih g _ _ _ _ rest (by omega) (by omega)]

theorem interleave_fuel (L : Limits) (f : Nat) (first started met : Bool) (c : Ctx) (bs : Bytes)
    (h : bs.length ≤ f) :
    interleave L f first started met c bs = interleave L bs.length first started met c bs :=
  interleave_fuel_eq L f bs.length first started met c bs h (Nat.le_refl _)

/-- After the first representation, `interleave` is reading the rest of the block, then running it. -/
theorem interleave_later (L : Limits) :
    ∀ (f : Nat) (started met : Bool) (c : Ctx) (bs : Bytes),
      interleave L f false started met c bs =
        (readBlock L f started bs).bind fun rs =>
          if met then (run c rs).map (fun p => (p.1, p.2.endBlock)) else none := by
  intro f
  induction f with
  | zero =>
    intro started met c bs
    cases bs with
    | nil =>
      rw [interleave_nil]
      cases met <;> rfl
    | cons b bs => rfl
  | succ f ih =>
    intro started met c bs
    cases bs with
    | nil =>
      rw [interleave_nil]
      cases met <;> rfl
    | cons b bs =>
      rw [interleave_cons, readBlock_cons]
      cases read : readRep L started (b :: bs) with
      | none => rfl
      | some p =>
        obtain ⟨r, rest⟩ := p
        simp only
        have hm : metAfter false r c.pendingMin met = met := by cases r <;> rfl
        rw [hm]
        cases stepped : step c r with
        | none =>
          simp only
          cases readBlock L f (started || !r.isSizeUpdate) rest with
          | none => rfl
          | some rs =>
            cases met <;> simp [run, stepped]
        | some q =>
          obtain ⟨o, c'⟩ := q
          simp only
          rw [ih]
          cases readBlock L f (started || !r.isSizeUpdate) rest with
          | none => rfl
          | some rs =>
            cases met with
            | false => rfl
            | true =>
              simp only [Option.bind_some, Option.map_some, ↓reduceIte]
              cases ran : run c' rs with
              | none => simp [run, stepped, ran]
              | some s => simp [run, stepped, ran]

/-- The pending check of `decode`, from the first representation alone. -/
theorem pendingOk_cons (c : Ctx) (r : Rep) (rs : List Rep) :
    pendingOk c (r :: rs) = metAfter true r c.pendingMin c.pendingMin.isNone := by
  unfold pendingOk metAfter meetsSpec
  cases c.pendingMin <;> cases r <;> rfl

theorem interleave_eq_decode (L : Limits) (c : Ctx) (bs : Bytes) :
    interleave L bs.length true false c.pendingMin.isNone c bs = decode L c bs := by
  rw [decode_eq]
  cases bs with
  | nil =>
    rw [interleave_nil]
    unfold pendingOk
    cases c.pendingMin <;> rfl
  | cons b bs =>
    simp only [List.length_cons]
    rw [interleave_cons, readBlock_cons]
    cases read : readRep L false (b :: bs) with
    | none => rfl
    | some p =>
      obtain ⟨r, rest⟩ := p
      simp only
      cases stepped : step c r with
      | none =>
        simp only
        cases readBlock L bs.length (false || !r.isSizeUpdate) rest with
        | none => rfl
        | some rs =>
          simp only [Option.map_some]
          split <;> simp [run, stepped]
      | some q =>
        obtain ⟨o, c'⟩ := q
        simp only
        rw [interleave_later]
        cases readBlock L bs.length (false || !r.isSizeUpdate) rest with
        | none => rfl
        | some rs =>
          simp only [Option.bind_some, Option.map_some]
          rw [pendingOk_cons]
          cases metAfter true r c.pendingMin c.pendingMin.isNone with
          | false => rfl
          | true =>
            simp only [↓reduceIte]
            cases ran : run c' rs with
            | none => simp [run, stepped, ran]
            | some s => simp [run, stepped, ran]

/-- `interleave` succeeds exactly with what `Decodes` (strict) allows. -/
theorem interleave_iff (L : Limits) (one : 1 ≤ L.maxOctets .nameIndex) (c : Ctx) (bs : Bytes)
    (hs : List Decoded) (c' : Ctx) :
    interleave L bs.length true false c.pendingMin.isNone c bs = some (hs, c') ↔
      Decodes L true c bs hs c' := by
  rw [interleave_eq_decode]
  exact decode_iff L one c bs hs c'

/-- `interleave` fails exactly when the block is a decoding error. -/
theorem interleave_none_iff (L : Limits) (one : 1 ≤ L.maxOctets .nameIndex) (c : Ctx) (bs : Bytes) :
    interleave L bs.length true false c.pendingMin.isNone c bs = none ↔
      DecoderAllowed L c bs .decodingError := by
  rw [interleave_eq_decode]
  exact decode_none_iff L one c bs

end HpackRefines

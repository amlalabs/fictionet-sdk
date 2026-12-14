module

public import Qpack.Spec.DecodeState
public import Qpack.Spec.DecodeState.DecoderRules
public import Qpack.Spec.DecodeState.Encoder
public import Qpack.Spec.DecodeState.Histories
public import Qpack.Facts.DecodeTable

@[expose] public section

set_option autoImplicit false

/-! # The decoded size of a field section

RFC 9114 section 4.2.2 measures a field section by its lines' octets plus 32
each, the size SETTINGS_MAX_FIELD_SECTION_SIZE limits, and the decoder
decodes into an arena with a budget of that size. `Exceeds lim t ric base
budget bytes` says the representations of `bytes` overrun `budget`: some
representation parses and resolves to a line that does not fit what the
lines before it left. A decoder may stop there; the octets after it have no
obligation. `exceeds_size` and `fits_not_exceeds` show it is exactly the
bound: a section whose decoded lines fit is never refused, and a refused
section that decodes is larger than the budget. -/

namespace QpackRefines

open Qpack

/-- RFC 9114 section 4.2.2: a field line's size. -/
def lineSize (l : FieldLine) : Nat := l.name.length + l.value.length + 32

def linesSize (ls : List FieldLine) : Nat := (ls.map lineSize).sum

inductive Exceeds (lim : Limits) (t : DynTable) (ric base : Nat) : Nat → Bytes → Prop where
  | here {budget : Nat} {bytes rest : Bytes} {rep : Rep} {line : FieldLine} {a : Option Nat} :
      parseRep lim bytes = .ok (rep, rest) → resolveRep t ric base rep = .ok (line, a) →
      budget < lineSize line → Exceeds lim t ric base budget bytes
  | next {budget : Nat} {bytes rest : Bytes} {rep : Rep} {line : FieldLine} {a : Option Nat} :
      parseRep lim bytes = .ok (rep, rest) → resolveRep t ric base rep = .ok (line, a) →
      lineSize line ≤ budget → Exceeds lim t ric base (budget - lineSize line) rest →
      Exceeds lim t ric base budget bytes

/-- A representation takes at least one octet. -/
theorem parseRep_shorter {lim : Limits} {bytes rest : Bytes} {rep : Rep}
    (h : parseRep lim bytes = .ok (rep, rest)) : rest.length < bytes.length := by
  cases bytes with
  | nil => simp [parseRep] at h
  | cons b bs =>
    have readInt_le : ∀ {u n b0 r v} {r' : Bytes}, readInt lim u n b0 r = .ok (v, r') →
        r'.length ≤ r.length := by
      intro u n b0 r v r' h
      simp only [readInt, readIntCont] at h
      split at h
      · cases h; exact Nat.le_refl _
      · split at h
        · rename_i hr
          cases h
          obtain ⟨cs, rfl, _⟩ := PrefixInt.readCont_value _ _ _ _ _ _ _ hr
          simp
        · cases h
        · cases h
    have readStr_le : ∀ {N b0 r s} {r' : Bytes}, readStr lim N b0 r = .ok (s, r') →
        r'.length ≤ r.length := by
      intro N b0 r s r' h
      simp only [readStr] at h
      split at h
      · cases h
      · rename_i len r1 hi
        have h1 := readInt_le hi
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · split at h
              · cases h; simp; omega
              · cases h
            · cases h; simp; omega
    have readStr8_le : ∀ {r s} {r' : Bytes}, readStr8 lim r = .ok (s, r') → r'.length ≤ r.length := by
      intro r s r' h
      cases r with
      | nil => cases h
      | cons c cs =>
        have := readStr_le h
        simp; omega
    simp only [parseRep] at h
    split at h
    · split at h
      · cases h
      · rename_i v r hi; cases h; have := readInt_le hi; simp; omega
    · split at h
      · split at h
        · cases h
        · rename_i v r hi
          split at h
          · cases h
          · rename_i s r2 hs; cases h
            have := readInt_le hi; have := readStr8_le hs; simp; omega
      · split at h
        · split at h
          · cases h
          · rename_i s r hs
            split at h
            · cases h
            · rename_i s2 r2 hs2; cases h
              have := readStr_le hs; have := readStr8_le hs2; simp; omega
        · split at h
          · split at h
            · cases h
            · rename_i v r hi; cases h; have := readInt_le hi; simp; omega
          · split at h
            · cases h
            · rename_i v r hi
              split at h
              · cases h
              · rename_i s r2 hs; cases h
                have := readInt_le hi; have := readStr8_le hs; simp; omega

/-- One more than a dynamic absolute index, or 0. -/
def needOf : Option Nat → Nat
  | some a => a + 1
  | none => 0

/-- `decodeLines.go` with fuel past the octets, stepping over one
representation. -/
theorem go_cons (lim : Limits) (t : DynTable) (ric base : Nat) (req : Bool) (fuel : Nat)
    (acc : List FieldLine) (need : Nat) (bytes rest : Bytes) (rep : Rep) (line : FieldLine)
    (a : Option Nat) (hb : bytes ≠ []) (hp : parseRep lim bytes = .ok (rep, rest))
    (hr : resolveRep t ric base rep = .ok (line, a)) :
    decodeLines.go lim t ric base req (fuel + 1) acc need bytes =
      decodeLines.go lim t ric base req fuel (line :: acc)
        (max need (needOf a)) rest := by
  have he : bytes.isEmpty = false := by cases bytes <;> simp_all
  rw [decodeLines.go]
  simp only [he, Bool.false_eq_true, ↓reduceIte, hp, hr]
  cases a <;> simp [needOf]


theorem linesSize_cons (l : FieldLine) (ls : List FieldLine) :
    linesSize (l :: ls) = lineSize l + linesSize ls := by simp [linesSize]

/-- `decodeLines.go` only adds lines to its accumulator. -/
theorem go_grows (lim : Limits) (t : DynTable) (ric base : Nat) (req : Bool) :
    ∀ (fuel : Nat) (acc : List FieldLine) (need : Nat) (bytes : Bytes) (lines : List FieldLine)
      (n : Nat), decodeLines.go lim t ric base req fuel acc need bytes = .ok (lines, n) →
      linesSize acc ≤ linesSize lines
  | 0, acc, need, bytes, lines, n, h => by
    simp only [decodeLines.go, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [linesSize, List.map_reverse, List.sum_reverse]
  | f + 1, acc, need, bytes, lines, n, h => by
    rw [decodeLines.go] at h
    by_cases he : bytes.isEmpty = true
    · simp only [he, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [linesSize, List.map_reverse, List.sum_reverse]
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
      cases hp : parseRep lim bytes with
      | error e => simp [hp] at h
      | ok p =>
        obtain ⟨rep, rest⟩ := p
        simp only [hp] at h
        cases hr : resolveRep t ric base rep with
        | error e => simp [hr] at h
        | ok q =>
          obtain ⟨line, a⟩ := q
          simp only [hr] at h
          have := go_grows lim t ric base req f (line :: acc) _ rest lines n h
          rw [linesSize_cons] at this
          omega

/-- A section whose representations overrun the budget decodes, if at all,
to lines larger than the budget. -/
theorem exceeds_go (lim : Limits) (t : DynTable) (ric base : Nat) (req : Bool)
    {budget : Nat} {bytes : Bytes} (hx : Exceeds lim t ric base budget bytes) :
    ∀ (fuel : Nat) (acc : List FieldLine) (need : Nat) (lines : List FieldLine) (n : Nat),
      bytes.length < fuel →
      decodeLines.go lim t ric base req fuel acc need bytes = .ok (lines, n) →
      budget + linesSize acc < linesSize lines := by
  induction hx with
  | here hp hr hb =>
    intro fuel acc need lines n hf h
    rename_i budget bytes rest rep line a
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hne : bytes ≠ [] := by rintro rfl; simp [parseRep] at hp
    rw [go_cons lim t ric base req f acc need bytes rest rep line a hne hp hr] at h
    have := go_grows lim t ric base req f _ _ _ _ _ h
    rw [linesSize_cons] at this
    omega
  | next hp hr hb _ ih =>
    intro fuel acc need lines n hf h
    rename_i budget bytes rest rep line a _
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hne : bytes ≠ [] := by rintro rfl; simp [parseRep] at hp
    rw [go_cons lim t ric base req f acc need bytes rest rep line a hne hp hr] at h
    have hs := parseRep_shorter hp
    have := ih f (line :: acc) _ lines n (by omega) h
    rw [linesSize_cons] at this
    omega

/-- Section 4.5 with RFC 9114 section 4.2.2: an overrun section that decodes
is larger than the budget, so a section whose lines fit is never refused. -/
theorem exceeds_size {lim : Limits} {t : DynTable} {ric base budget : Nat} {bytes : Bytes}
    {req : Bool} {lines : List FieldLine} {n : Nat}
    (hd : decodeLines lim t ric base bytes req = .ok (lines, n))
    (hx : Exceeds lim t ric base budget bytes) : budget < linesSize lines := by
  have := exceeds_go lim t ric base req hx (bytes.length + 1) [] 0 lines n (by omega) hd
  simpa [linesSize] using this

theorem fits_not_exceeds {lim : Limits} {t : DynTable} {ric base budget : Nat} {bytes : Bytes}
    {req : Bool} {lines : List FieldLine} {n : Nat}
    (hd : decodeLines lim t ric base bytes req = .ok (lines, n))
    (fits : linesSize lines ≤ budget) : ¬ Exceeds lim t ric base budget bytes := fun hx => by
  have := exceeds_size hd hx
  omega


/-- `bytes` starts with representations that parse and resolve to `ls`, in
order, and `rest` follows them. -/
inductive Trail (lim : Limits) (t : DynTable) (ric base : Nat) :
    Bytes → List FieldLine → Bytes → Prop where
  | nil {bytes : Bytes} : Trail lim t ric base bytes [] bytes
  | step {bytes mid rest : Bytes} {rep : Rep} {line : FieldLine} {a : Option Nat}
      {ls : List FieldLine} :
      parseRep lim bytes = .ok (rep, mid) → resolveRep t ric base rep = .ok (line, a) →
      Trail lim t ric base mid ls rest → Trail lim t ric base bytes (line :: ls) rest

theorem Trail.snoc {lim : Limits} {t : DynTable} {ric base : Nat} {bytes rest rest2 : Bytes}
    {ls : List FieldLine} {rep : Rep} {line : FieldLine} {a : Option Nat}
    (h : Trail lim t ric base bytes ls rest) (hp : parseRep lim rest = .ok (rep, rest2))
    (hr : resolveRep t ric base rep = .ok (line, a)) :
    Trail lim t ric base bytes (ls ++ [line]) rest2 := by
  induction h with
  | nil => exact .step hp hr .nil
  | step hp1 hr1 _ ih => exact .step hp1 hr1 (ih hp)

/-- An overrun after a trail of lines that fit is an overrun of the whole. -/
theorem Trail.exceeds {lim : Limits} {t : DynTable} {ric base : Nat} {bytes rest : Bytes}
    {ls : List FieldLine} (h : Trail lim t ric base bytes ls rest) :
    ∀ budget, linesSize ls ≤ budget → Exceeds lim t ric base (budget - linesSize ls) rest →
      Exceeds lim t ric base budget bytes := by
  induction h with
  | nil => intro budget _ hx; simpa [linesSize] using hx
  | step hp hr _ ih =>
    intro budget hle hx
    rename_i line _ ls _
    rw [linesSize_cons] at hle hx
    refine .next hp hr (by omega) (ih _ (by omega) ?_)
    have : budget - lineSize line - linesSize ls = budget - (lineSize line + linesSize ls) := by
      omega
    rw [this]; exact hx

end QpackRefines

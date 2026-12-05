module

public import JsonProofs.Lemmas.Interface
import all JsonProofs.Lemmas.Interface
public import FictionetProtoJson.Groups.lex_NameOrder

@[expose] public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result
open fictionet_proto_json

/-- The scalar decoder reads each character of a quoted name and reaches its
closing quote. Positions start after the opening quote. -/
inductive NameScalars (input : Slice U8) : Usize → List Char → Prop where
  | close (quote : lex.byte input position = ok (.Ok 34#u8)) :
      NameScalars input position []
  | more (current : lex.byte input position = ok (.Ok byte)) (unquoted : byte ≠ 34#u8)
      (decoded : lex.decode_scalar input position = ok (.Ok (next, scalar)))
      (code : scalar.val = c.toNat) (tail : NameScalars input next chars) :
      NameScalars input position (c :: chars)

/-- A quoted name body at a known offset has exactly one decoded sequence
whenever its scalar decoder returns successfully up to the ending quote. -/
theorem NameScalars.unique (left : NameScalars input position chars)
    (right : NameScalars input position other) : chars = other := by
  induction left generalizing other with
  | close quote =>
    cases right
    · rfl
    · simp_all
  | more head unquoted read code _ ih =>
    cases right with
    | close _ => simp_all
    | more _ _ otherRead otherCode rest =>
      have pair := core.result.Result.Ok.inj (Result.ok_injective (read.symm.trans otherRead))
      have samePosition := congrArg Prod.fst pair
      have sameScalar := congrArg Prod.snd pair
      subst_vars
      have sameHead := Char.toNat_inj.mp (code.symm.trans otherCode)
      rw [sameHead, ih rest]

def scalarNameOrder : List Char → List Char → lex.NameOrder
  | [], [] => .Equal
  | [], _ :: _ => .Before
  | _ :: _, [] => .After
  | a :: left, b :: right =>
    if a.toNat < b.toNat then .Before
    else if b.toNat < a.toNat then .After
    else scalarNameOrder left right

/-- Count one comparison round for each inspected pair, including the
round that finds a different scalar or at least one closing quote. -/
def nameComparisonRounds : List Char → List Char → Nat
  | a :: left, b :: right =>
    if a = b then 1 + nameComparisonRounds left right else 1
  | _, _ => 1

theorem nameComparisonRounds_bound (left right : List Char) :
    nameComparisonRounds left right ≤ right.length + 1 := by
  induction right generalizing left with
  | nil => cases left <;> simp [nameComparisonRounds]
  | cons first tail ih =>
    cases left with
    | nil => simp [nameComparisonRounds]
    | cons scalar rest =>
      simp only [nameComparisonRounds, List.length_cons]
      split
      · have smaller := ih rest
        omega
      · omega

theorem scalarNameOrder_equal (left right : List Char) :
    scalarNameOrder left right = .Equal ↔ left = right := by
  induction left generalizing right with
  | nil => cases right <;> simp [scalarNameOrder]
  | cons a tail ih =>
    cases right with
    | nil => simp [scalarNameOrder]
    | cons b rest =>
      by_cases h : a = b
      · subst b
        simpa [scalarNameOrder] using ih rest
      · have different : a.toNat ≠ b.toNat := by
          intro same
          exact h (Char.toNat_inj.mp same)
        rcases Nat.lt_or_gt_of_ne different with low | high
        · simp [scalarNameOrder, low, h]
        · simp [scalarNameOrder, high, Nat.not_lt_of_ge (Nat.le_of_lt high), h]

theorem scalarNameOrder_before (left right : List Char) :
    scalarNameOrder left right = .Before ↔ NameBefore left right := by
  induction left generalizing right with
  | nil => cases right <;> simp [scalarNameOrder, NameBefore]
  | cons a tail ih =>
    cases right with
    | nil => simp [scalarNameOrder, NameBefore]
    | cons b rest =>
      rw [NameBefore, List.cons_lex_cons_iff]
      by_cases h : a = b
      · subst b
        simpa [scalarNameOrder, NameBefore] using ih rest
      · have different : a.toNat ≠ b.toNat := by
          intro same
          exact h (Char.toNat_inj.mp same)
        rcases Nat.lt_or_gt_of_ne different with low | high
        · simp [scalarNameOrder, low]
        · simp [scalarNameOrder, high, Nat.not_lt_of_ge (Nat.le_of_lt high), h]

theorem compareNames (left : NameScalars input leftPosition leftChars)
    (right : NameScalars input rightPosition rightChars) :
    lex.compare_strings_loop input leftPosition rightPosition =
      ok (.Ok (scalarNameOrder leftChars rightChars)) := by
  induction left generalizing rightPosition rightChars with
  | close quote =>
    cases right with
    | close otherQuote =>
      rw [lex.compare_strings_loop]
      simp [quote, otherQuote, core.result.Result.Insts.CoreOpsTry.branch, scalarNameOrder]
    | more otherHead otherUnquoted _ _ _ =>
      rw [lex.compare_strings_loop]
      simp [quote, otherHead, otherUnquoted, core.result.Result.Insts.CoreOpsTry.branch,
        scalarNameOrder]
  | more head unquoted decoded code _ ih =>
    cases right with
    | close quote =>
      rw [lex.compare_strings_loop]
      simp [quote, head, unquoted, core.result.Result.Insts.CoreOpsTry.branch, scalarNameOrder]
    | more otherHead otherUnquoted otherDecoded otherCode otherTail =>
      rw [lex.compare_strings_loop]
      simp [head, otherHead, unquoted, otherUnquoted, decoded, otherDecoded,
        core.result.Result.Insts.CoreOpsTry.branch, scalarNameOrder, UScalar.lt_equiv,
        code, otherCode, ih otherTail]
      split
      · rfl
      · split <;> simp_all

/-- The translated comparator reports equality exactly for identical decoded
scalar sequences, including sequences with different wire escapes. -/
theorem translated_names_equal (left : NameScalars input leftPosition leftChars)
    (right : NameScalars input rightPosition rightChars) :
    lex.compare_strings_loop input leftPosition rightPosition = ok (.Ok .Equal) ↔
      leftChars = rightChars := by
  rw [compareNames left right]
  simpa using scalarNameOrder_equal leftChars rightChars

/-- Strict comparison by the translated loop agrees with the canonical
profile's lexicographic Unicode scalar order. -/
theorem translated_names_before (left : NameScalars input leftPosition leftChars)
    (right : NameScalars input rightPosition rightChars) :
    lex.compare_strings_loop input leftPosition rightPosition = ok (.Ok .Before) ↔
      NameBefore leftChars rightChars := by
  rw [compareNames left right]
  simpa using scalarNameOrder_before leftChars rightChars

/-- The wrapper advances past the opening quotes and then compares names by
their decoded contents. -/
theorem translated_quoted_names
    (leftStart rightStart leftPosition rightPosition : Usize)
    (leftAdvance : leftStart + 1#usize = ok leftPosition)
    (rightAdvance : rightStart + 1#usize = ok rightPosition)
    (left : NameScalars input leftPosition leftChars)
    (right : NameScalars input rightPosition rightChars) :
    (lex.compare_strings input leftStart rightStart = ok (.Ok .Equal) ↔ leftChars = rightChars) ∧
    (lex.compare_strings input leftStart rightStart = ok (.Ok .Before) ↔
      NameBefore leftChars rightChars) := by
  simp only [lex.compare_strings, leftAdvance, rightAdvance, bind_ok]
  exact ⟨translated_names_equal left right, translated_names_before left right⟩

end JsonProtoSpec

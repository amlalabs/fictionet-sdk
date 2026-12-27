module

public import HttpsigProofs.Lemmas.SignatureLowercase
import all FictionetProtoHttpsig.Groups.signature_equal_loop
import all FictionetProtoHttpsig.Groups.signature_value_equal_ci_loop

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

private def equalityStep (transform : U8 → Result U8) (left right : Slice U8)
    (loop : Usize → Result Bool) (pos : Usize) : Result Bool := do
  if pos < Slice.len left then
    let a ← Slice.index_usize left pos
    let a ← transform a
    let b ← Slice.index_usize right pos
    if a != b then .ok false
    else
      let next ← pos + 1#usize
      loop next
  else .ok true

private theorem equality_loop_refines (transform : U8 → Result U8) (mapped : U8 → U8)
    (agrees : ∀ byte, transform byte = .ok (mapped byte))
    (left right : Slice U8) (sameLength : left.val.length = right.val.length)
    (loop : Usize → Result Bool)
    (unroll : ∀ pos, loop pos = equalityStep transform left right loop pos)
    (work : Nat) (pos : Usize) (remaining : left.val.length - pos.val = work) :
    loop pos = .ok (decide (((left.val.drop pos.val).map mapped) = right.val.drop pos.val)) := by
  induction work generalizing pos with
  | zero =>
    have ended : left.val.length ≤ pos.val := by omega
    rw [unroll pos]
    simp [equalityStep, show ¬ pos < Slice.len left by simpa using Nat.not_lt_of_ge ended,
      List.drop_eq_nil_of_le ended, List.drop_eq_nil_of_le (by omega : right.val.length ≤ pos.val)]
  | succ work ih =>
    have lbound : pos.val < left.val.length := by omega
    have rbound : pos.val < right.val.length := by omega
    obtain ⟨a, readLeft, foundLeft⟩ := returns (Slice.index_usize_spec left pos lbound)
    obtain ⟨b, readRight, foundRight⟩ := returns (Slice.index_usize_spec right pos rbound)
    have max := Slice.length_ineq left
    obtain ⟨next, advance, forward⟩ :=
      returns (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
    have nextPos : next.val = pos.val + 1 := forward
    have leftTail : left.val.drop pos.val = a :: left.val.drop next.val := by
      rw [nextPos, List.drop_eq_getElem_cons lbound, foundLeft]
    have rightTail : right.val.drop pos.val = b :: right.val.drop next.val := by
      rw [nextPos, List.drop_eq_getElem_cons rbound, foundRight]
    have inside : pos < Slice.len left := by simpa using lbound
    rw [unroll pos, leftTail, rightTail, List.map_cons]
    by_cases same : mapped a = b
    · simpa [equalityStep, inside, readLeft, agrees, readRight, same, advance] using ih next (by omega)
    · have different : (mapped a).val ≠ b.val := fun eq => same (by apply UScalar.eq_imp; exact eq)
      simp [equalityStep, inside, readLeft, agrees, readRight, same, different]

private theorem unequal_mapping (mapped : U8 → U8) (left right : Slice U8)
    (different : left.val.length ≠ right.val.length) : left.val.map mapped ≠ right.val := by
  intro equal
  apply different
  simpa only [List.length_map] using congrArg List.length equal

/-- The translated comparison for field names and schemes normalizes ASCII
    on the wire side and compares it to the already normalized identifier. -/
theorem equal_ci_refines (left right : Slice U8) :
    signature.value.equal_ci left right = .ok (decide (left.val.map lowercaseOctet = right.val)) := by
  by_cases length : left.val.length = right.val.length
  · have run := equality_loop_refines signature.value.lower lowercaseOctet lower_octet_refines
      left right length (signature.value.equal_ci_loop left right)
      (fun pos => by rw [signature.value.equal_ci_loop.eq_1]; rfl) left.val.length 0#usize (by simp)
    simpa [signature.value.equal_ci, length] using run
  · simp [signature.value.equal_ci, length, unequal_mapping lowercaseOctet left right length]

/-- The translated comparison checks the exact original octets. -/
theorem signature_equal_refines (left right : Slice U8) :
    signature.equal left right = .ok (decide (left.val = right.val)) := by
  by_cases length : left.val.length = right.val.length
  · have run := equality_loop_refines Result.ok id (fun _ => rfl)
      left right length (signature.equal_loop left right)
      (fun pos => by rw [signature.equal_loop.eq_1]; simp [equalityStep]) left.val.length 0#usize (by simp)
    simpa [signature.equal, length] using run
  · have different : left.val ≠ right.val := fun eq => length (congrArg List.length eq)
    simp [signature.equal, length, different]

end HttpsigInterface

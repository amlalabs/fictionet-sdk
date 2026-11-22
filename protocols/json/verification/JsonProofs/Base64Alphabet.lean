module

public import JsonProtoSpec.Base64
public import FictionetProtoJson.Groups.base64_ALPHABET
public import FictionetProtoJson.Groups.base64_decode_alphabet_loop
import all JsonProtoSpec.Base64
import all FictionetProtoJson.Groups.base64_ALPHABET

public section

open Aeneas Aeneas.Std Result fictionet_proto_json

namespace JsonProtoSpec.Base64

/-- The translated encoder's alphabet has the RFC 4648 §5 order. -/
theorem alphabet_refines :
    base64.ALPHABET.val.map (fun byte => byte.val) = (List.range 64).map symbol := by
  rw [base64.ALPHABET]
  decide +kernel

private theorem alphabet_symbol (index : Usize) (within : index.val < base64.ALPHABET.val.length) :
    (base64.ALPHABET.val[index.val]'within).val = symbol index.val := by
  have atIndex := congrArg (fun table : List Nat => table[index.val]?) alphabet_refines
  have indexBound : index.val < 64 := by simpa using within
  simpa only [List.getElem?_map, List.getElem?_eq_getElem within, Option.map_some,
    List.getElem?_range, indexBound, ↓reduceIte, Option.some.injEq] using atIndex

private def prefixDigit (count byte : Nat) : Nat :=
  match digit byte with
  | none => 255
  | some value => if value < count then value else 255

private def TablePrefix (count : Nat) (table : Aeneas.Std.Array U8 256#usize) : Prop :=
  ∀ i (inside : i < table.val.length), (table.val[i]'inside).val = prefixDigit count i

private theorem table_insert (table : Aeneas.Std.Array U8 256#usize) (index : Usize) (value : U8)
    {count : Nat} (invariant : TablePrefix count table) (countBound : count < 64)
    (indexVal : index.val = symbol count) (valueVal : value.val = count) :
    TablePrefix (count + 1) (table.set index value) := by
  intro byte inside
  by_cases replaced : index.val = byte
  · subst byte
    change ((table.set index value)[index.val]'inside).val = _
    rw [Aeneas.Std.Array.getElem_Nat_set_eq table index index.val value inside rfl, valueVal]
    simp [prefixDigit, indexVal, digit_symbol countBound]
  · have before : byte < table.val.length := by simpa using inside
    change ((table.set index value)[byte]'inside).val = _
    rw [Aeneas.Std.Array.getElem_Nat_set_ne table index byte value inside replaced]
    change (table.val[byte]'before).val = _
    rw [invariant byte before]
    cases parsed : digit byte with
    | none => simp [prefixDigit, parsed]
    | some d =>
      have different : d ≠ count := by
        intro same
        apply replaced
        exact indexVal.trans (same ▸ (symbol_of_digit parsed).2)
      have sameCut : (d < count) = (d < count + 1) := propext (by omega)
      simp [prefixDigit, parsed, sameCut]

/-- The translated compile-time builder populates one reverse alphabet entry
per iteration, beginning with the invalid-character sentinel in every slot. -/
private theorem decode_alphabet_loop_refines (table : Aeneas.Std.Array U8 256#usize) (index : Usize)
    (atMost : index.val ≤ 64) (invariant : TablePrefix index.val table) :
    WP.spec (base64.decode_alphabet_loop table index) (TablePrefix 64) := by
  rw [base64.decode_alphabet_loop]
  have alphabetLength : Slice.len (Aeneas.Std.Array.to_slice base64.ALPHABET) = 64#usize := by
    apply UScalar.eq_of_val_eq
    simp
  simp only [lift, bind_ok, alphabetLength, UScalar.lt_equiv]
  change WP.spec (if index.val < 64 then _ else _) (TablePrefix 64)
  split
  · rename_i more
    have inAlphabet : index.val < base64.ALPHABET.val.length := by simpa using more
    apply WP.spec_bind (Aeneas.Std.Array.index_usize_spec base64.ALPHABET index inAlphabet)
    intro letter letterRead
    have letterVal : letter.val = symbol index.val := by rw [letterRead, alphabet_symbol index inAlphabet]
    let reverseIndex := UScalar.cast .Usize letter
    let stored := UScalar.cast .U8 index
    have reverseVal : reverseIndex.val = letter.val := (WP.spec_ok reverseIndex).mp
      (UScalar.cast_inBounds_spec .Usize letter (by scalar_tac))
    have storedVal : stored.val = index.val := (WP.spec_ok stored).mp
      (UScalar.cast_inBounds_spec .U8 index (by scalar_tac))
    have inTable : reverseIndex.val < table.val.length := by scalar_tac
    apply WP.spec_bind (Aeneas.Std.Array.update_spec table reverseIndex stored inTable)
    intro updated updatedTable
    apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
    intro next nextSpec
    have nextVal : next.val = index.val + 1 := nextSpec
    have inserted := table_insert table reverseIndex stored invariant more (reverseVal.trans letterVal) storedVal
    have nextInvariant : TablePrefix next.val updated := by simpa only [nextVal, updatedTable] using inserted
    exact decode_alphabet_loop_refines updated next (by omega) nextInvariant
  · rename_i done
    have last : index.val = 64 := by omega
    simpa only [WP.spec_ok, last] using invariant
termination_by 64 - index.val
decreasing_by omega

/-- The reverse alphabet produced by the translated constant has the exact
RFC digit at every valid octet and the sentinel at every other octet. -/
theorem decode_alphabet_refines : WP.spec base64.DECODE_ALPHABET (fun table =>
    ∀ (i : Nat) (inside : i < table.val.length), (table.val[i]'inside).val = (digit i).getD 255) := by
  have empty : TablePrefix 0 (Aeneas.Std.Array.repeat 256#usize base64.INVALID_SEXTET) := by
    intro byte inside
    have read := List.getElem?_eq_getElem inside
    have before : byte < (256#usize).val := by
      rw [← Aeneas.Std.Array.property (Aeneas.Std.Array.repeat 256#usize base64.INVALID_SEXTET)]
      exact inside
    have stored : (Aeneas.Std.Array.repeat 256#usize base64.INVALID_SEXTET).val[byte]? =
        some base64.INVALID_SEXTET := by
      simp only [Aeneas.Std.Array.repeat_val, List.getElem?_replicate, before, ↓reduceIte]
    rw [stored] at read
    rw [← Option.some.inj read, base64.INVALID_SEXTET]
    cases parsed : digit byte <;> simp [prefixDigit, parsed]
  unfold base64.DECODE_ALPHABET base64.decode_alphabet
  apply WP.spec_mono (decode_alphabet_loop_refines _ 0#usize (by decide) empty)
  intro table allDigits i inside
  rw [allDigits i inside]
  cases parsed : digit i with
  | none => simp [prefixDigit, parsed]
  | some d => simp [prefixDigit, parsed, (symbol_of_digit parsed).1]

end JsonProtoSpec.Base64

module

public import JsonProofs.Lemmas.GrammarNames
public import JsonProofs.Lemmas.CanonicalScalarRoot
public import JsonProofs.Lemmas.Render
import all JsonProofs.Lemmas.CanonicalScalarRoot
import all JsonProofs.Lemmas.Render

public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

private theorem literal_ready {input text : Slice U8} (wire : input.val = text.val) :
    parse.literal input 0#usize text = ok (.Ok (Slice.len input)) := by
  have size := congrArg List.length wire
  have matched : LiteralAt input text 0 := by
    constructor
    · simp [Slice.length, size]
    · intro k _ _
      simp [wire]
  obtain ⟨result, accepted, exactRead⟩ := ok_value (literal_spec input text 0#usize (by simp))
  cases result with
  | Err _ => exact (exactRead.2 matched).elim
  | Ok ending =>
    have endingEq : ending = Slice.len input := by
      apply UScalar.eq_of_val_eq
      simpa [Slice.length, size] using exactRead.1
    simpa [endingEq] using accepted

private theorem canonical_literal_node {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {capacity : Usize} {kind : Kind} {byte : U8} {value : Value}
    (inputRoom : input.length ≤ limits.input_bytes_max.val) (nodeRoom : 0 < capacity.val)
    (first : input.val[0]? = some byte)
    (nonspace : jsonWhitespace byte = false)
    (dispatch : ∀ (node : Node), parse.byte input 0#usize = ok byte →
      parse.value_end input 0#usize kind 0#usize limits .Canonical = ok (.Ok (Slice.len input)) →
      node = {Node.EMPTY with kind := kind, span := ⟨0#usize, Slice.len input⟩} →
      parse.value input 0#usize 0#usize limits .Canonical = ok (.Ok node))
    (ending : parse.value_end input 0#usize kind 0#usize limits .Canonical = ok (.Ok (Slice.len input)))
    (meaning : ∀ node : Node, node.kind = kind → ScalarMeaning input node value) :
    ∃ document : fictionet_proto_json.Document capacity,
      decode_canonical capacity input limits = ok (.Ok document) ∧
      document.index.len.val = 1 ∧ IndexedValue input document.index 0#usize value := by
  obtain ⟨actual, led, found⟩ := ok_value (parser_byte_spec input 0#usize)
  have same : actual = byte := by simpa [first] using found
  rw [same] at led
  let node : Node := {Node.EMPTY with kind := kind, span := ⟨0#usize, Slice.len input⟩}
  exact decode_scalar_root inputRoom nodeRoom (skip_canonical_at_token first nonspace)
    (dispatch node led ending rfl) (skip_canonical_eof input) (meaning node rfl)

private theorem u8_utf8Octet_injective :
    Function.Injective (fun (byte : U8) => UInt8.ofNat byte.val) := by
  intro a b same
  apply UScalar.eq_of_val_eq
  have equal := congrArg UInt8.toNat same
  have aBound : a.val < 256 := by scalar_tac
  have bBound : b.val < 256 := by scalar_tac
  simpa [UInt8.toNat_ofNat, Nat.mod_eq_of_lt aBound, Nat.mod_eq_of_lt bBound] using equal

/-- A complete canonical null or Boolean spelling decodes to its exact
scalar value and occupies one index row. -/
theorem decode_canonical_literal_root {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {value : Value}
    (inputRoom : input.length ≤ limits.input_bytes_max.val) (nodeRoom : 0 < capacity.val)
    (literal : value = .null ∨ ∃ b, value = .boolean b)
    (wire : input.val.map (fun byte => UInt8.ofNat byte.val) =
      (renderValue value).flatMap String.utf8EncodeChar) :
    ∃ document : fictionet_proto_json.Document capacity,
      decode_canonical capacity input limits = ok (.Ok document) ∧
      document.index.len.val = 1 ∧ IndexedValue input document.index 0#usize value := by
  rcases literal with rfl | ⟨b, rfl⟩
  · let text := Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 4#usize
      [110#u8, 117#u8, 108#u8, 108#u8])
    have matched : input.val = text.val := List.map_injective_iff.mpr u8_utf8Octet_injective (by rw [wire, renderValue]; rfl)
    refine canonical_literal_node inputRoom nodeRoom (kind := .Null) (byte := 110#u8)
      (by rw [matched]; rfl) (by decide) ?_ ?_ (fun _ => .null)
    · intro node first ending rfl
      rw [parse.value, parse.value_parts, first, bind_ok]
      split <;> first | contradiction | simp [ending, core.result.Result.Insts.CoreOpsTry.branch]
    · simpa [parse.value_end, lift, text] using literal_ready matched
  · cases b
    · let text := Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 5#usize
        [102#u8, 97#u8, 108#u8, 115#u8, 101#u8])
      have matched : input.val = text.val := List.map_injective_iff.mpr u8_utf8Octet_injective (by rw [wire, renderValue]; rfl)
      refine canonical_literal_node inputRoom nodeRoom (kind := .False) (byte := 102#u8)
        (by rw [matched]; rfl) (by decide) ?_ ?_ (fun _ => .false)
      · intro node first ending rfl
        rw [parse.value, parse.value_parts, first, bind_ok]
        split <;> first | contradiction | simp [ending, core.result.Result.Insts.CoreOpsTry.branch]
      · simpa [parse.value_end, lift, text] using literal_ready matched
    · let text := Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 4#usize
        [116#u8, 114#u8, 117#u8, 101#u8])
      have matched : input.val = text.val := List.map_injective_iff.mpr u8_utf8Octet_injective (by rw [wire, renderValue]; rfl)
      refine canonical_literal_node inputRoom nodeRoom (kind := .True) (byte := 116#u8)
        (by rw [matched]; rfl) (by decide) ?_ ?_ (fun _ => .true)
      · intro node first ending rfl
        rw [parse.value, parse.value_parts, first, bind_ok]
        split <;> first | contradiction | simp [ending, core.result.Result.Insts.CoreOpsTry.branch]
      · simpa [parse.value_end, lift, text] using literal_ready matched

end JsonProtoSpec.Runtime

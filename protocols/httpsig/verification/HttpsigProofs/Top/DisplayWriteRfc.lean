module

public import HttpsigProofs.Lemmas.DisplayWrite
public import HttpsigProofs.Top.FieldRfc
public import FictionetProtoHttpsig.Groups.sf_payload_write_display_loop
import all HttpsigProofs.Lemmas.DisplayWrite
import all HttpsigProofs.Lemmas.DisplayString
import all HttpsigProofs.Lemmas.DisplayDecode
import all HttpsigProofs.Lemmas.ByteSequenceDecode
import all FictionetProtoHttpsig.Groups.sf_payload_Utf8
import all FictionetProtoHttpsig.Groups.sf_payload_Utf8_new
import all FictionetProtoHttpsig.Groups.sf_payload_write_display_loop

@[expose] public section

/-! # The public Display String writer against RFC 9651 §4.1.11

`sf::payload::write_display` serializes UTF-8 octets as a Display String:
the RFC's `serializeBare (.display s)` for the string `s` they encode, and
`Syntax` when they are not UTF-8 (RFC 9651 §4.1.11 step 1). -/

namespace HttpsigInterface

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

private theorem display_branch_ok {α : Type} (x : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := sf.Error) (.Ok x) = .ok (.Continue x) := by
  obtain ⟨_, run, rfl⟩ := returns (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := sf.Error) x)
  exact run

private theorem display_branch_syntax {α : Type} :
    core.result.Result.Insts.CoreOpsTry.branch (T := α) (.Err sf.Error.Syntax) =
      .ok (.Break (.Err sf.Error.Syntax)) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry.branch_Err.spec (T := α) sf.Error.Syntax)
  exact run

private theorem display_residual :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Usize (core.convert.FromSame sf.Error) (.Err .Syntax) = .ok (.Err .Syntax) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
      Usize (core.convert.FromSame sf.Error) .Syntax .Syntax rfl)
  exact run

private theorem finish_total (state : sf.payload.Utf8) :
    sf.payload.Utf8.finish state = .ok (.Ok ()) ∨ sf.payload.Utf8.finish state = .ok (.Err .Syntax) := by
  unfold sf.payload.Utf8.finish
  split
  · exact .inl rfl
  · exact .inr rfl

private theorem valid_cons (state : sf.payload.Utf8) (c : U8) (rest : List UInt8) :
    DisplayUtf8Valid state (toByte c :: rest) ↔
      ∃ next, sf.payload.Utf8.advance state c = .ok (.Ok (), next) ∧ DisplayUtf8Valid next rest := by
  have same : displayOctet ⟨(toByte c).toNat, (toByte c).toNat_lt⟩ = c := octet_roundTrip c
  simp only [DisplayUtf8Valid, same]

private theorem display_wire_short (c : U8) : (displayWire (toByte c)).length ≤ 3 := by
  rw [display_wire_cases]
  split <;> simp

private theorem display_loop_writes (value : Slice U8) (n : Nat) :
    ∀ (out : Slice U8) (writer : sf.payload.Writer) (state : sf.payload.Utf8) (start : Usize),
      value.val.length - start.val = n → start.val ≤ value.val.length →
      DisplayUtf8Valid state ((value.val.drop start.val).map toByte) →
      writer.at.val + (((value.val.drop start.val).map toByte).flatMap displayWire ++ [34]).length ≤
        out.val.length →
      ∃ written final, sf.payload.write_display_loop value out writer state start =
          .ok (.Ok written, final) ∧
        written.val = writer.at.val +
          (((value.val.drop start.val).map toByte).flatMap displayWire ++ [34]).length ∧
        final.val.length = out.val.length ∧
        final.val.map toByte = writeOctets (((value.val.drop start.val).map toByte).flatMap displayWire ++ [34])
          writer.at.val (out.val.map toByte) := by
  induction n with
  | zero =>
    intro out writer state start remaining bound valid room
    have atEnd : start.val = value.val.length := by omega
    have stop : start = Slice.len value := by
      apply UScalar.eq_imp
      simp [atEnd]
    have dropped : value.val.drop start.val = [] := by simp [atEnd]
    rw [dropped] at valid room ⊢
    have done : sf.payload.Utf8.finish state = .ok (.Ok ()) := valid
    simp only [List.map_nil, List.flatMap_nil, List.nil_append, List.length_singleton] at room ⊢
    obtain ⟨next, after, push, count, len, content⟩ := push_display writer out 34#u8 (by omega)
    refine ⟨next.at, after, ?_, by simpa using count, len, content⟩
    rw [sf.payload.write_display_loop]
    simp [stop, done, display_branch_ok, push]
  | succ n ih =>
    intro out writer state start remaining bound valid room
    have inside : start.val < value.val.length := by omega
    have notEnd : start ≠ Slice.len value := by
      intro h
      have := congrArg UScalar.val h
      simp at this
      omega
    obtain ⟨c, read, cEq⟩ := returns (Slice.index_usize_spec value start inside)
    have split : value.val.drop start.val = c :: value.val.drop (start.val + 1) := by
      rw [List.drop_eq_getElem_cons inside, cEq]
    obtain ⟨next, increment, nextEq⟩ := returns
      (Usize.add_spec (x := start) (y := 1#usize) (by scalar_tac))
    have nextVal : next.val = start.val + 1 := nextEq
    rw [split] at valid room ⊢
    simp only [List.map_cons, List.flatMap_cons] at valid room ⊢
    obtain ⟨state', advances, rest⟩ := (valid_cons state c _).mp valid
    simp only [List.length_append, List.length_singleton] at room
    obtain ⟨afterByte, byteOut, wrote, offset, byteLen, byteEq⟩ :=
      display_wire_stores writer out c (by omega)
    obtain ⟨written, final, run, count, finalLen, content⟩ :=
      ih byteOut afterByte state' next (by omega) (by omega) (by rw [nextVal]; exact rest)
        (by rw [nextVal, byteLen, offset]; simp only [List.length_append, List.length_singleton]; omega)
    rw [nextVal] at count content
    refine ⟨written, final, ?_, ?_, finalLen.trans byteLen, ?_⟩
    · rw [sf.payload.write_display_loop]
      simp [notEnd, read, advances, display_branch_ok, wrote, increment, run]
    · rw [count, offset]
      simp only [List.length_append, List.length_singleton]
      omega
    · rw [List.append_assoc, writeOctets_append, ← byteEq, ← offset]
      exact content

private theorem display_loop_refuses (value : Slice U8) (n : Nat) :
    ∀ (out : Slice U8) (writer : sf.payload.Writer) (state : sf.payload.Utf8) (start : Usize),
      value.val.length - start.val = n → start.val ≤ value.val.length →
      ¬ DisplayUtf8Valid state ((value.val.drop start.val).map toByte) →
      writer.at.val + 3 * (value.val.length - start.val) + 1 ≤ out.val.length →
      ∃ after, sf.payload.write_display_loop value out writer state start = .ok (.Err .Syntax, after) := by
  induction n with
  | zero =>
    intro out writer state start remaining bound refused _
    have atEnd : start.val = value.val.length := by omega
    have stop : start = Slice.len value := by
      apply UScalar.eq_imp
      simp [atEnd]
    have dropped : value.val.drop start.val = [] := by simp [atEnd]
    rw [dropped] at refused
    have unfinished : sf.payload.Utf8.finish state = .ok (.Err .Syntax) := by
      rcases finish_total state with done | failed
      · exact absurd done refused
      · exact failed
    refine ⟨out, ?_⟩
    rw [sf.payload.write_display_loop]
    simp [stop, unfinished, display_branch_syntax, display_residual]
  | succ n ih =>
    intro out writer state start remaining bound refused room
    have inside : start.val < value.val.length := by omega
    have notEnd : start ≠ Slice.len value := by
      intro h
      have := congrArg UScalar.val h
      simp at this
      omega
    obtain ⟨c, read, cEq⟩ := returns (Slice.index_usize_spec value start inside)
    have split : value.val.drop start.val = c :: value.val.drop (start.val + 1) := by
      rw [List.drop_eq_getElem_cons inside, cEq]
    obtain ⟨next, increment, nextEq⟩ := returns
      (Usize.add_spec (x := start) (y := 1#usize) (by scalar_tac))
    have nextVal : next.val = start.val + 1 := nextEq
    rw [split, List.map_cons, valid_cons] at refused
    rcases utf8_advance_total state c with ⟨state', advances⟩ | rejected
    · have restRefused : ¬ DisplayUtf8Valid state' ((value.val.drop next.val).map toByte) := by
        rw [nextVal]
        exact fun valid => refused ⟨state', advances, valid⟩
      have short := display_wire_short c
      obtain ⟨afterByte, byteOut, wrote, offset, byteLen, _⟩ :=
        display_wire_stores writer out c (by omega)
      obtain ⟨after, run⟩ := ih byteOut afterByte state' next (by omega) (by omega) restRefused
        (by rw [byteLen, offset, nextVal]; omega)
      refine ⟨after, ?_⟩
      rw [sf.payload.write_display_loop]
      simp [notEnd, read, advances, display_branch_ok, wrote, increment, run]
    · refine ⟨out, ?_⟩
      rw [sf.payload.write_display_loop]
      simp [notEnd, read, rejected, display_branch_syntax, display_residual]

private theorem display_octets_chars (value : List UInt8) :
    (((37 :: 34 :: value.flatMap displayWire ++ [34]).map fromByte).map charOf) =
      '%' :: '"' :: value.flatMap StructuredFields.displayEscape ++ ['"'] := by
  have ascii : ('%' :: '"' :: value.flatMap StructuredFields.displayEscape ++ ['"']).all
      (fun c => c.toNat < 128) = true := by
    simp only [List.all_cons, List.all_append, StructuredFields.displayBody_ascii]
    decide
  have octets : (37 :: 34 :: value.flatMap displayWire ++ [34] : List UInt8) =
      ('%' :: '"' :: value.flatMap StructuredFields.displayEscape ++ ['"']).map
        (fun ch => UInt8.ofNat ch.toNat) := by
    simp only [List.map_cons, List.map_append, display_wire_rfc]
    rfl
  rw [octets]
  simpa only [List.map_map, Function.comp_def, fromByte_char] using
    StructuredFields.ascii_octet_roundTrip _ ascii

/-- The public Display String writer emits the RFC 9651 §4.1.11
    serialization of the string its octets encode as UTF-8, and leaves the
    rest of the output as it was; given room for three output octets per
    input octet and three more, it refuses with `Syntax` exactly the octets
    that are not UTF-8. -/
theorem display_write_rfc (value out : Slice U8) :
    (String.fromUTF8? (value.val.map fun b => UInt8.ofNat b.val).toByteArray = none →
      3 * value.val.length + 3 ≤ out.val.length →
      ∃ after, sf.payload.write_display value out = .ok (.Err .Syntax, after)) ∧
    (∀ (s : String) (wire : List Char),
      String.fromUTF8? (value.val.map fun b => UInt8.ofNat b.val).toByteArray = some s →
      StructuredFields.serializeBare (.display s) = some wire → wire.length ≤ out.val.length →
      ∃ written encoded, sf.payload.write_display value out = .ok (.Ok written, encoded) ∧
        encoded.val.length = out.val.length ∧
        (encoded.val.take written.val).map (fun b => Char.ofNat b.val) = wire ∧
        encoded.val.drop written.val = out.val.drop written.val) := by
  have bytes : (value.val.map fun b => UInt8.ofNat b.val) = value.val.map toByte := rfl
  rw [bytes]
  have opening : (Array.to_slice (Array.make 2#usize [37#u8, 34#u8] (by simp))).val = [37#u8, 34#u8] := by
    decide
  have startCopy (room : 2 ≤ out.val.length) :
      ∃ next result, sf.payload.Writer.copy ⟨0#usize⟩ out
          (Array.to_slice (Array.make 2#usize [37#u8, 34#u8] (by simp))) = .ok (.Ok (), next, result) ∧
        next.at.val = 2 ∧ OutputAt out result 0 [37#u8, 34#u8] := by
    have copied := copy_capacity ⟨0#usize⟩ out
      (Array.to_slice (Array.make 2#usize [37#u8, 34#u8] (by simp))) (by simp)
    rw [ite_eq_left (by rw [opening]; simpa using room)] at copied
    obtain ⟨next, result, run, cursor, _, len, slots⟩ := copied
    refine ⟨next, result, run, by rw [cursor, opening]; rfl, len, ?_⟩
    intro pos
    rw [slots pos, opening]
    rfl
  have idle : sf.payload.Utf8.new = .ok ⟨0#u8, 128#u8, 191#u8⟩ := rfl
  refine ⟨fun refused room => ?_, fun s wire utf8 serialized room => ?_⟩
  · have invalid : ¬ DisplayUtf8Valid ⟨0#u8, 128#u8, 191#u8⟩ ((value.val.drop (0#usize).val).map toByte) := by
      rw [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, displayUtf8Valid_iff_fromUTF8, refused]
      simp
    obtain ⟨next, result, run, cursor, layout⟩ := startCopy (by omega)
    obtain ⟨after, loop⟩ := display_loop_refuses value value.val.length result next _ 0#usize
      (by simp) (by simp) invalid (by rw [cursor, layout.1]; simp; omega)
    refine ⟨after, ?_⟩
    simp [sf.payload.write_display, lift, run, display_branch_ok, idle, loop]
  · have toBytes : s.toUTF8 = (value.val.map toByte).toByteArray := by
      unfold String.fromUTF8? at utf8
      split at utf8
      · cases Option.some.inj utf8
        rfl
      · contradiction
    have valueBytes : s.toUTF8.data.toList = value.val.map toByte := by
      rw [toBytes]
      simp
    have wireEq : wire = '%' :: '"' :: (value.val.map toByte).flatMap StructuredFields.displayEscape ++ ['"'] := by
      simp only [StructuredFields.serializeBare, valueBytes, Option.some.injEq] at serialized
      exact serialized.symm
    have valid : DisplayUtf8Valid ⟨0#u8, 128#u8, 191#u8⟩ (value.val.map toByte) :=
      (displayUtf8Valid_iff_fromUTF8 _).mpr (by rw [utf8]; rfl)
    have escapes : ((value.val.map toByte).flatMap displayWire).length =
        ((value.val.map toByte).flatMap StructuredFields.displayEscape).length := by
      rw [display_wire_rfc, List.length_map]
    rw [wireEq] at room
    simp only [List.length_cons, List.length_append] at room
    obtain ⟨next, result, run, cursor, layout⟩ := startCopy (by omega)
    obtain ⟨written, final, loop, count, finalLen, content⟩ :=
      display_loop_writes value value.val.length result next _ 0#usize (by simp) (by simp)
        (by rw [show (0#usize : Usize).val = 0 from rfl, List.drop_zero]; exact valid)
        (by
          rw [cursor, layout.1, show (0#usize : Usize).val = 0 from rfl, List.drop_zero]
          simp only [List.length_append, List.length_singleton]
          omega)
    rw [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, cursor] at count content
    have tail := display_output_at result final 2 _ finalLen content (by
      rw [layout.1]
      simp only [List.length_append, List.length_singleton]
      omega)
    have whole := outputAt_append layout (by
      have start : (0 : Nat) + [37#u8, 34#u8].length = 2 := rfl
      rw [start]
      exact tail)
    have flat := outputAt_zero out final _ whole
    have size : written.val =
        ([37#u8, 34#u8] ++ (((value.val.map toByte).flatMap displayWire ++ [34]).map fromByte)).length := by
      rw [count]
      simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
    have head : ([37#u8, 34#u8] ++ (((value.val.map toByte).flatMap displayWire ++ [34]).map fromByte)) =
        ((37 :: 34 :: (value.val.map toByte).flatMap displayWire ++ [34]) : List UInt8).map fromByte := by
      rfl
    refine ⟨written, final, ?_, whole.1, ?_, ?_⟩
    · simp [sf.payload.write_display, lift, run, display_branch_ok, idle, loop]
    · rw [flat, size, List.take_left, head, show (fun b : U8 => Char.ofNat b.val) = charOf from rfl,
        display_octets_chars, wireEq]
    · rw [flat, size, List.drop_left]

end HttpsigInterface

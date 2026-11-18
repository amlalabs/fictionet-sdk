module

public import HttpsigInterface.SignatureBuffer
public import FictionetProtoHttpsig.Groups.signature_value_ByteMode

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

def fieldOws (byte : U8) : Bool := byte.val == 32 || byte.val == 9

def trimmedFieldValue (value : List U8) : List U8 :=
  ((value.dropWhile fieldOws).reverse.dropWhile fieldOws).reverse

private theorem field_ows_refines (byte : U8) : signature.value.ows byte = .ok (fieldOws byte) := by
  unfold signature.value.ows
  split
  · rfl
  · rfl
  · rename_i _ differentSpace differentTab
    have noSpace : byte.val ≠ 32 := fun eq => differentSpace (by apply UScalar.eq_imp; exact eq)
    have noTab : byte.val ≠ 9 := fun eq => differentTab (by apply UScalar.eq_imp; exact eq)
    simp [fieldOws, noSpace, noTab]

private theorem trim_left_refines (value : Slice U8) (work : Nat) :
    ∀ left : Usize, left.val ≤ value.val.length → value.val.length - left.val = work →
      ∃ start, signature.value.trim_loop0 value left (Slice.len value) = .ok start ∧
        start.val ≤ value.val.length ∧
        value.val.drop start.val = (value.val.drop left.val).dropWhile fieldOws := by
  induction work with
  | zero =>
    intro left inside remaining
    have ended : value.val.length ≤ left.val := by omega
    have outside : ¬ left < Slice.len value := by simpa using Nat.not_lt_of_ge ended
    refine ⟨left, ?_, inside, by simp [List.drop_eq_nil_of_le ended]⟩
    rw [signature.value.trim_loop0.eq_1]
    simp [outside]
  | succ work ih =>
    intro left inside remaining
    have bound : left.val < value.val.length := by omega
    have ahead : left < Slice.len value := by simpa using bound
    obtain ⟨byte, read, source⟩ := returns (Slice.index_usize_spec value left bound)
    have suffix : value.val.drop left.val = byte :: value.val.drop (left.val + 1) := by
      rw [List.drop_eq_getElem_cons bound, source]
    cases ws : fieldOws byte
    · refine ⟨left, ?_, inside, by rw [suffix]; simp [ws]⟩
      rw [signature.value.trim_loop0.eq_1]
      simp [ahead, read, field_ows_refines byte, ws]
    · have max := Slice.length_ineq value
      obtain ⟨next, increment, advance⟩ := returns
        (Usize.add_spec (x := left) (y := 1#usize) (by scalar_tac))
      have nextPos : next.val = left.val + 1 := advance
      obtain ⟨start, finish, used, trim⟩ := ih next (by omega) (by omega)
      refine ⟨start, ?_, used, by rw [suffix]; simpa [ws, nextPos] using trim⟩
      rw [signature.value.trim_loop0.eq_1]
      simp [ahead, read, field_ows_refines byte, ws, increment, finish]

private theorem slice_last (value : List U8) (left right : Nat)
    (nonempty : left < right) (valid : right ≤ value.length) :
    value.slice left right =
      value.slice left (right - 1) ++ [value[right - 1]'(by omega)] := by
  have prior : right - 1 - left < (value.drop left).length := by simp; omega
  have count : right - left = (right - 1 - left) + 1 := by omega
  have org : left + (right - 1 - left) = right - 1 := by omega
  simp only [List.slice]
  rw [count, List.take_succ_eq_append_getElem prior]
  congr 2
  simp [org]

private theorem trim_right_refines (value : Slice U8) (left : Usize) (work : Nat) :
    ∀ right : Usize, left.val ≤ right.val → right.val ≤ value.val.length → right.val - left.val = work →
      ∃ stop, signature.value.trim_loop1 value left right = .ok stop ∧
        left.val ≤ stop.val ∧ stop.val ≤ right.val ∧
        value.val.slice left.val stop.val =
          ((value.val.slice left.val right.val).reverse.dropWhile fieldOws).reverse := by
  induction work with
  | zero =>
    intro right lower upper remaining
    have noMore : ¬ left < right := by simp; omega
    refine ⟨right, ?_, lower, by rfl, by simp [List.slice, show right.val - left.val = 0 by omega]⟩
    rw [signature.value.trim_loop1.eq_1]
    simp [noMore]
  | succ work ih =>
    intro right lower upper remaining
    have more : left < right := by simp; omega
    obtain ⟨lastIndex, decrement, reduced⟩ := returns
      (Usize.sub_spec (x := right) (y := 1#usize) (by simp; omega))
    have atLast : lastIndex.val = right.val - 1 := reduced.1
    have inside : lastIndex.val < value.val.length := by omega
    obtain ⟨byte, read, source⟩ := returns (Slice.index_usize_spec value lastIndex inside)
    have lastEq : value.val.slice left.val right.val =
        value.val.slice left.val lastIndex.val ++ [byte] := by
      rw [source]
      simpa only [atLast] using slice_last value.val left.val right.val (by omega) upper
    have reversed : (value.val.slice left.val right.val).reverse =
        byte :: (value.val.slice left.val lastIndex.val).reverse := by simp [lastEq]
    cases ws : fieldOws byte
    · refine ⟨right, ?_, lower, by rfl, ?_⟩
      · rw [signature.value.trim_loop1.eq_1]
        simp [more, decrement, read, field_ows_refines byte, ws]
      · simpa [reversed, ws] using lastEq
    · obtain ⟨stop, finish, startBound, endBound, trimmed⟩ := ih lastIndex (by omega) (by omega) (by omega)
      refine ⟨stop, ?_, startBound, by omega, by simpa [reversed, ws] using trimmed⟩
      rw [signature.value.trim_loop1.eq_1]
      simp [more, decrement, read, field_ows_refines byte, ws, finish]

/-- The translated HTTP field normalizer strips exactly leading and trailing
    SP and HTAB, with an empty result for whitespace-only lines. -/
theorem trim_field_refines (value : Slice U8) :
    ∃ trimmed, signature.value.trim value = .ok trimmed ∧ trimmed.val = trimmedFieldValue value.val := by
  obtain ⟨left, leading, leftBound, suffix⟩ :=
    trim_left_refines value value.val.length 0#usize (by simp) (by simp)
  obtain ⟨right, trailing, ordered, lastBound, contents⟩ :=
    trim_right_refines value left (value.val.length - left.val) (Slice.len value)
      (by simpa) (by simp) (by simp)
  obtain ⟨trimmed, run, expected, _⟩ := returns
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨left, right⟩ value (by simpa) (by simpa))
  have all : value.val.slice left.val value.val.length = value.val.dropWhile fieldOws := by
    rw [List.slice, List.take_of_length_le (by simp)]
    simpa using suffix
  have actual : trimmed.val = value.val.slice left.val right.val := expected
  refine ⟨trimmed, by simp [signature.value.trim, leading, trailing, run], ?_⟩
  rw [actual, contents, Slice.len_val, all]
  rfl

def AllowedUnfoldedOctet (mode : signature.value.ByteMode) (byte : U8) : Prop :=
  byte.val = 9 ∨ (32 ≤ byte.val ∧ byte.val ≤ 126) ∨
    (match mode with | .Ascii => False | .Binary => 128 ≤ byte.val)

private theorem allowed_octet_not_cr (allowed : AllowedUnfoldedOctet mode byte) :
    byte ≠ 13#u8 := by
  intro cr
  subst byte
  cases mode <;> simp [AllowedUnfoldedOctet] at allowed

private theorem allowed_field_byte (mode : signature.value.ByteMode) (byte : U8)
    (allowed : AllowedUnfoldedOctet mode byte) : signature.value.field_byte byte mode = .ok true := by
  unfold signature.value.field_byte
  split
  · rfl
  · rename_i _ notTab
    have notNine : byte.val ≠ 9 := fun eq => notTab (by apply UScalar.eq_imp; exact eq)
    unfold AllowedUnfoldedOctet at allowed
    rcases allowed with tab | visible | obsText
    · contradiction
    · simp [visible.1, visible.2]
    · cases mode with
      | Ascii => contradiction
      | Binary =>
        have upper : byte.val ≤ 255 := by scalar_tac
        have lower : 32 ≤ byte.val := by omega
        have notVisible : ¬ byte.val ≤ 126 := by omega
        simp [lower, notVisible, obsText, upper]

private theorem try_ok {α ε : Type} (value : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := ε) (.Ok value) = .ok (.Continue value) := by
  obtain ⟨_, run, rfl⟩ := returns (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := ε) value)
  exact run

private theorem scan_unfolded (mode : signature.value.ByteMode) (value out : Slice U8)
    (allowed : ∀ byte ∈ value.val, AllowedUnfoldedOctet mode byte) (work : Nat) :
    ∀ index : Usize, index.val ≤ value.val.length → value.val.length - index.val = work →
      signature.value.write_normalized_loop mode out value 0#usize index 0#usize =
        signature.value.write_normalized_loop mode out value 0#usize (Slice.len value) 0#usize := by
  induction work with
  | zero =>
    intro index inside remaining
    have atEnd : index = Slice.len value := by
      apply UScalar.eq_imp
      simpa using (show index.val = value.val.length by omega)
    rw [atEnd]
  | succ work ih =>
    intro index inside remaining
    have bound : index.val < value.val.length := by omega
    have earlier : index ≠ Slice.len value := by
      intro equal
      rw [equal] at bound
      simp at bound
    obtain ⟨byte, read, member⟩ := returns (Slice.index_usize_spec value index bound)
    have eligible : AllowedUnfoldedOctet mode byte := allowed byte (member ▸ List.getElem_mem bound)
    have notFold := allowed_octet_not_cr eligible
    have passes := allowed_field_byte mode byte eligible
    have max := Slice.length_ineq value
    obtain ⟨next, add, advance⟩ :=
      returns (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
    have step : next.val = index.val + 1 := advance
    conv_lhs => rw [signature.value.write_normalized_loop.eq_1]
    simp [earlier, read, notFold, passes, add, ih next (by omega) (by omega)]

/-- An unfolded HTTP field value is trimmed and copied exactly. The plain
    and binary modes share trimming and permit their respective RFC octets. -/
theorem write_unfolded_field_refines (value out : Slice U8) (mode : signature.value.ByteMode)
    (allowed : ∀ byte ∈ trimmedFieldValue value.val, AllowedUnfoldedOctet mode byte)
    (room : (trimmedFieldValue value.val).length ≤ out.val.length) :
    ∃ written encoded, signature.value.write_normalized value mode out = .ok (.Ok written, encoded) ∧
      written.val = (trimmedFieldValue value.val).length ∧
      OutputAt out encoded 0 (trimmedFieldValue value.val) := by
  obtain ⟨trimmed, trim, contents⟩ := trim_field_refines value
  have scanned := scan_unfolded mode trimmed out (by rwa [contents]) trimmed.val.length 0#usize (by simp) (by simp)
  obtain ⟨source, slice, octets, _⟩ := returns
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨0#usize⟩ trimmed (by simp))
  have sameSource : source.val = trimmedFieldValue value.val := by
    simpa using octets.trans (by simpa using contents)
  obtain ⟨encoded, written, append, count, layout⟩ :=
    signature_append_refines out source 0#usize (by simp [sameSource, room])
  refine ⟨written, encoded, ?_, by simpa [sameSource] using count, by simpa [sameSource] using layout⟩
  rw [signature.value.write_normalized, trim, bind_ok, scanned, signature.value.write_normalized_loop.eq_1]
  simp [slice, append, try_ok]


end HttpsigInterface

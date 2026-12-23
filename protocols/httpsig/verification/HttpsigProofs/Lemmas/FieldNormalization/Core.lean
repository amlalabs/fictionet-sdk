module

public import HttpsigProofs.Lemmas.SignatureBuffer
public import SignatureBase.Unfolding
public import FictionetProtoHttpsig.Groups.signature_value_ByteMode
public import FictionetProtoHttpsig.Groups.signature_value_write_normalized_loop
import all FictionetProtoHttpsig.Groups.signature_value_ByteMode
import all FictionetProtoHttpsig.Groups.signature_value_obs_fold_end_loop
import all FictionetProtoHttpsig.Groups.signature_value_ows
import all FictionetProtoHttpsig.Groups.signature_value_ows_start_loop
import all FictionetProtoHttpsig.Groups.signature_value_trim_loop
import all FictionetProtoHttpsig.Groups.signature_value_write_normalized_loop

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

def fieldOws (byte : U8) : Bool := byte.val == 32 || byte.val == 9

def trimmedFieldValue (value : List U8) : List U8 :=
  ((value.dropWhile fieldOws).reverse.dropWhile fieldOws).reverse


namespace FieldNormalizationInternal
theorem field_ows_refines (byte : U8) : signature.value.ows byte = .ok (fieldOws byte) := by
  unfold signature.value.ows
  split
  · rfl
  · rfl
  · rename_i _ differentSpace differentTab
    have noSpace : byte.val ≠ 32 := fun eq => differentSpace (by apply UScalar.eq_imp; exact eq)
    have noTab : byte.val ≠ 9 := fun eq => differentTab (by apply UScalar.eq_imp; exact eq)
    simp [fieldOws, noSpace, noTab]


end FieldNormalizationInternal
open FieldNormalizationInternal
private theorem trim_left_refines (value : Slice U8) (work : Nat) :
    ∀ left : Usize, left.val ≤ value.val.length → value.val.length - left.val = work →
      ∃ start, signature.value.trim_loop value left (Slice.len value) = .ok start ∧
        start.val ≤ value.val.length ∧
        value.val.drop start.val = (value.val.drop left.val).dropWhile fieldOws := by
  induction work with
  | zero =>
    intro left inside remaining
    have ended : value.val.length ≤ left.val := by omega
    have outside : ¬ left < Slice.len value := by simpa using Nat.not_lt_of_ge ended
    refine ⟨left, ?_, inside, by simp [List.drop_eq_nil_of_le ended]⟩
    rw [signature.value.trim_loop.eq_1]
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
      rw [signature.value.trim_loop.eq_1]
      simp [ahead, read, field_ows_refines byte, ws]
    · have max := Slice.length_ineq value
      obtain ⟨next, increment, advance⟩ := returns
        (Usize.add_spec (x := left) (y := 1#usize) (by scalar_tac))
      have nextPos : next.val = left.val + 1 := advance
      obtain ⟨start, finish, used, trim⟩ := ih next (by omega) (by omega)
      refine ⟨start, ?_, used, by rw [suffix]; simpa [ws, nextPos] using trim⟩
      rw [signature.value.trim_loop.eq_1]
      simp [ahead, read, field_ows_refines byte, ws, increment, finish]


namespace FieldNormalizationInternal
theorem slice_last (value : List U8) (left right : Nat)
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


end FieldNormalizationInternal
/-- The octets before the run of SP and HTAB that ends `value`. -/
def withoutTrailingOws (value : List U8) : List U8 :=
  (value.reverse.dropWhile fieldOws).reverse

theorem withoutTrailingOws_length_le (value : List U8) :
    (withoutTrailingOws value).length ≤ value.length := by
  simp only [withoutTrailingOws, List.length_reverse]
  exact (List.dropWhile_sublist (l := value.reverse) fieldOws).length_le.trans (by simp)


namespace FieldNormalizationInternal
theorem ows_start_refines (value : Slice U8) (left : Usize) (work : Nat) :
    ∀ right : Usize, left.val ≤ right.val → right.val ≤ value.val.length → right.val - left.val = work →
      ∃ stop, signature.value.ows_start_loop value left right = .ok stop ∧
        left.val ≤ stop.val ∧ stop.val ≤ right.val ∧
        value.val.slice left.val stop.val =
          withoutTrailingOws (value.val.slice left.val right.val) := by
  unfold withoutTrailingOws
  induction work with
  | zero =>
    intro right lower upper remaining
    have noMore : ¬ left < right := by simp; omega
    refine ⟨right, ?_, lower, by rfl, by simp [List.slice, show right.val - left.val = 0 by omega]⟩
    rw [signature.value.ows_start_loop.eq_1]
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
      · rw [signature.value.ows_start_loop.eq_1]
        simp [more, decrement, read, field_ows_refines byte, ws]
      · simpa [reversed, ws] using lastEq
    · obtain ⟨stop, finish, startBound, endBound, trimmed⟩ := ih lastIndex (by omega) (by omega) (by omega)
      refine ⟨stop, ?_, startBound, by omega, by simpa [reversed, ws] using trimmed⟩
      rw [signature.value.ows_start_loop.eq_1]
      simp [more, decrement, read, field_ows_refines byte, ws, finish]


end FieldNormalizationInternal
/-- The translated HTTP field normalizer strips exactly leading and trailing
    SP and HTAB, with an empty result for whitespace-only lines. -/
theorem trim_field_refines (value : Slice U8) :
    ∃ trimmed, signature.value.trim value = .ok trimmed ∧ trimmed.val = trimmedFieldValue value.val := by
  obtain ⟨left, leading, leftBound, suffix⟩ :=
    trim_left_refines value value.val.length 0#usize (by simp) (by simp)
  obtain ⟨right, trailing, ordered, lastBound, contents⟩ :=
    ows_start_refines value left (value.val.length - left.val) (Slice.len value)
      (by simpa) (by simp) (by simp)
  obtain ⟨trimmed, run, expected, _⟩ := returns
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨left, right⟩ value (by simpa) (by simpa))
  have all : value.val.slice left.val value.val.length = value.val.dropWhile fieldOws := by
    rw [List.slice, List.take_of_length_le (by simp)]
    simpa using suffix
  have actual : trimmed.val = value.val.slice left.val right.val := expected
  refine ⟨trimmed, by simp [signature.value.trim, signature.value.ows_start, leading, trailing, run], ?_⟩
  rw [actual, contents, Slice.len_val, all]
  rfl

def AllowedUnfoldedOctet (mode : signature.value.ByteMode) (byte : U8) : Prop :=
  byte.val = 9 ∨ (32 ≤ byte.val ∧ byte.val ≤ 126) ∨
    (match mode with | .Ascii => False | .Binary => 128 ≤ byte.val)


namespace FieldNormalizationInternal
theorem allowed_octet_not_cr (allowed : AllowedUnfoldedOctet mode byte) :
    byte ≠ 13#u8 := by
  intro cr
  subst byte
  cases mode <;> simp [AllowedUnfoldedOctet] at allowed


end FieldNormalizationInternal

namespace FieldNormalizationInternal
theorem allowed_field_byte (mode : signature.value.ByteMode) (byte : U8)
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


end FieldNormalizationInternal

namespace FieldNormalizationInternal
theorem try_ok {α ε : Type} (value : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := ε) (.Ok value) = .ok (.Continue value) := by
  obtain ⟨_, run, rfl⟩ := returns (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := ε) value)
  exact run


end FieldNormalizationInternal
/-- One scan of a trimmed field value for RFC 9421 §§2.1 and 2.1.3. `run`
    holds the octets read since the last fold, `value` the octets still to
    read, and `bytes` everything the scan emits from here, `run` included.
    An obsolete fold is `OWS CRLF RWS` (RFC 9112 §5.2): it takes the SP and
    HTAB that end `run`, the CRLF and the maximal nonempty run of SP and HTAB
    after it, and one SP stands for all of them. A CR that starts no complete
    fold has no scan. -/
inductive FieldRun (mode : signature.value.ByteMode) :
    List U8 → List U8 → List U8 → Prop where
  | empty {run : List U8} : FieldRun mode run [] run
  | octet {byte : U8} {run rest bytes : List U8} :
      AllowedUnfoldedOctet mode byte → FieldRun mode (run ++ [byte]) rest bytes →
      FieldRun mode run (byte :: rest) bytes
  | fold {first : U8} {run rest bytes : List U8} : fieldOws first = true →
      FieldRun mode [] (rest.dropWhile fieldOws) bytes →
      FieldRun mode run (13#u8 :: 10#u8 :: first :: rest)
        (withoutTrailingOws run ++ 32#u8 :: bytes)

/-- The unfolding of a whole trimmed field value: `bytes` is `value` with
    every obsolete fold replaced by one SP. -/
abbrev FieldUnfolding (mode : signature.value.ByteMode) (value bytes : List U8) : Prop :=
  FieldRun mode [] value bytes

theorem FieldRun.length_le (scan : FieldRun mode run value bytes) :
    bytes.length ≤ run.length + value.length := by
  induction scan with
  | empty => simp
  | octet _ _ ih =>
    simp only [List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega
  | @fold first run rest bytes _ _ ih =>
    have kept := withoutTrailingOws_length_le run
    have skipped := (List.dropWhile_sublist (l := rest) fieldOws).length_le
    simp only [List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

theorem FieldUnfolding.length_le (unfolding : FieldUnfolding mode value bytes) :
    bytes.length ≤ value.length := by
  simpa using FieldRun.length_le unfolding

private theorem obs_fold_whitespace_refines (value : Slice U8) (work : Nat) :
    ∀ pos : Usize, pos.val ≤ value.val.length → value.val.length - pos.val = work →
      ∃ stop, signature.value.obs_fold_end_loop value pos = .ok stop ∧
        pos.val ≤ stop.val ∧ stop.val ≤ value.val.length ∧
        value.val.drop stop.val = (value.val.drop pos.val).dropWhile fieldOws := by
  induction work with
  | zero =>
    intro pos inside remaining
    have ended : value.val.length ≤ pos.val := by omega
    have outside : ¬ pos < Slice.len value := by simpa using Nat.not_lt_of_ge ended
    refine ⟨pos, ?_, Nat.le_refl _, inside, by simp [List.drop_eq_nil_of_le ended]⟩
    rw [signature.value.obs_fold_end_loop.eq_1]
    simp [outside]
  | succ work ih =>
    intro pos inside remaining
    have bound : pos.val < value.val.length := by omega
    have ahead : pos < Slice.len value := by simpa using bound
    obtain ⟨byte, read, source⟩ := returns (Slice.index_usize_spec value pos bound)
    have suffix : value.val.drop pos.val = byte :: value.val.drop (pos.val + 1) := by
      rw [List.drop_eq_getElem_cons bound, source]
    cases ws : fieldOws byte
    · refine ⟨pos, ?_, Nat.le_refl _, inside, by rw [suffix]; simp [ws]⟩
      rw [signature.value.obs_fold_end_loop.eq_1]
      simp [ahead, read, field_ows_refines byte, ws]
    · have max := Slice.length_ineq value
      obtain ⟨next, increment, advance⟩ := returns
        (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
      have nextPos : next.val = pos.val + 1 := advance
      obtain ⟨stop, finish, past, used, trim⟩ := ih next (by omega) (by omega)
      refine ⟨stop, ?_, by omega, used, by rw [suffix]; simpa [ws, nextPos] using trim⟩
      rw [signature.value.obs_fold_end_loop.eq_1]
      simp [ahead, read, field_ows_refines byte, ws, increment, finish]


namespace FieldNormalizationInternal
theorem obs_fold_end_refines (value : Slice U8) (index : Usize)
    (suffix : value.val.drop index.val = 13#u8 :: 10#u8 :: first :: rest)
    (ws : fieldOws first = true) :
    ∃ stop, signature.value.obs_fold_end value index = .ok (.Ok stop) ∧
      index.val + 3 ≤ stop.val ∧ stop.val ≤ value.val.length ∧
      value.val.drop stop.val = rest.dropWhile fieldOws := by
  have suffixLen := congrArg List.length suffix
  simp only [List.length_drop, List.length_cons] at suffixLen
  have max := Slice.length_ineq value
  obtain ⟨remaining, subtract, remainingVal⟩ := returns
    (Usize.sub_spec (x := Slice.len value) (y := index) (by simp; omega))
  have remainingLen : remaining.val = value.val.length - index.val := by simpa using remainingVal.1
  have enough : 3 ≤ remaining.val := by omega
  obtain ⟨lf, addOne, atLf⟩ := returns
    (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
  obtain ⟨start, addTwo, atStart⟩ := returns
    (Usize.add_spec (x := index) (y := 2#usize) (by scalar_tac))
  have lfPos : lf.val = index.val + 1 := atLf
  have startPos : start.val = index.val + 2 := atStart
  have lfInside : lf.val < value.val.length := by omega
  have startInside : start.val < value.val.length := by omega
  obtain ⟨lfByte, readLf, lfSource⟩ := returns (Slice.index_usize_spec value lf lfInside)
  obtain ⟨wsByte, readWs, wsSource⟩ := returns (Slice.index_usize_spec value start startInside)
  have lfEq : lfByte = 10#u8 := by
    have octet := congrArg (fun bytes : List U8 => bytes[1]?) suffix
    simp only [List.getElem?_drop, List.getElem?_cons_succ, List.getElem?_cons_zero] at octet
    rw [← lfPos, List.getElem?_eq_getElem lfInside, ← lfSource] at octet
    exact Option.some.inj octet
  have wsEq : wsByte = first := by
    have octet := congrArg (fun bytes : List U8 => bytes[2]?) suffix
    simp only [List.getElem?_drop, List.getElem?_cons_succ, List.getElem?_cons_zero] at octet
    rw [← startPos, List.getElem?_eq_getElem startInside, ← wsSource] at octet
    exact Option.some.inj octet
  have startSuffix : value.val.drop start.val = first :: rest := by
    have dropped := congrArg (List.drop 2) suffix
    simpa [List.drop_drop, startPos] using dropped
  obtain ⟨stop, run, past, bound, contents⟩ :=
    obs_fold_whitespace_refines value (value.val.length - start.val) start (by omega) rfl
  have consumed : start.val < stop.val := by
    by_contra! noProgress
    have samePos : stop.val = start.val := by omega
    rw [samePos, startSuffix, List.dropWhile_cons_of_pos ws] at contents
    have lengthEq := congrArg List.length contents
    have shorter := (List.dropWhile_sublist (l := rest) fieldOws).length_le
    simp only [List.length_cons] at lengthEq
    omega
  refine ⟨stop, ?_, by omega, bound, by simpa [startSuffix, ws] using contents⟩
  simp [signature.value.obs_fold_end, subtract, enough, addOne, addTwo, readLf, readWs,
    lfEq, wsEq, field_ows_refines first, ws, run]


end FieldNormalizationInternal

namespace FieldNormalizationInternal
theorem write_normalized_loop_refines (mode : signature.value.ByteMode) (value : Slice U8)
    (scan : FieldRun mode pending input bytes) :
    ∀ (out : Slice U8) (pos index run : Usize),
      run.val ≤ index.val → index.val ≤ value.val.length → value.val.drop index.val = input →
      value.val.slice run.val index.val = pending →
      pos.val + bytes.length ≤ out.val.length →
      ∃ written encoded,
        signature.value.write_normalized_loop mode out value pos index run =
          .ok (.Ok written, encoded) ∧
        written.val = pos.val + bytes.length ∧ OutputAt out encoded pos.val bytes := by
  induction scan with
  | @empty pending =>
    intro out pos index run ordered inside suffix scanned room
    have atEnd : index = Slice.len value := by
      apply UScalar.eq_imp
      have len := congrArg List.length suffix
      simp at len ⊢
      omega
    obtain ⟨source, slice, contents, _⟩ := returns
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨run⟩ value (by simp; omega))
    have sourceEq : source.val = pending := by
      rw [← scanned, contents, List.slice, List.take_of_length_le]
      simp [atEnd]
    obtain ⟨encoded, written, append, count, layout⟩ :=
      signature_append_refines out source pos (by rw [sourceEq]; exact room)
    refine ⟨written, encoded, ?_, by rw [count, sourceEq], sourceEq ▸ layout⟩
    rw [signature.value.write_normalized_loop.eq_1]
    simp [atEnd, slice, append, try_ok]
  | @octet byte pending rest bytes allowed _ ih =>
    intro out pos index run ordered inside suffix scanned room
    have suffixLen := congrArg List.length suffix
    simp only [List.length_drop, List.length_cons] at suffixLen
    have bound : index.val < value.val.length := by omega
    have beforeEnd : index ≠ Slice.len value := by
      intro eq
      simp [eq] at bound
    obtain ⟨found, read, member⟩ := returns (Slice.index_usize_spec value index bound)
    have splitSuffix : value.val.drop index.val = found :: value.val.drop (index.val + 1) := by
      rw [List.drop_eq_getElem_cons bound, member]
    have foundEq : found = byte := (List.cons.inj (splitSuffix.symm.trans suffix)).1
    have restEq : value.val.drop (index.val + 1) = rest :=
      (List.cons.inj (splitSuffix.symm.trans suffix)).2
    have max := Slice.length_ineq value
    obtain ⟨next, add, advance⟩ := returns
      (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
    have nextPos : next.val = index.val + 1 := advance
    have extended : value.val.slice run.val next.val = pending ++ [byte] := by
      rw [slice_last value.val run.val next.val (by omega) (by omega)]
      have prior : next.val - 1 = index.val := by omega
      simp only [prior, ← member, foundEq, scanned]
    obtain ⟨written, encoded, loop, count, layout⟩ :=
      ih out pos next run (by omega) (by omega) (by simpa [nextPos] using restEq) extended room
    refine ⟨written, encoded, ?_, count, layout⟩
    rw [signature.value.write_normalized_loop.eq_1]
    simp [beforeEnd, read, foundEq, allowed_octet_not_cr allowed, allowed_field_byte mode byte allowed,
      add, loop]
  | @fold first pending rest bytes ws _ ih =>
    intro out pos index run ordered inside suffix scanned room
    have suffixLen := congrArg List.length suffix
    simp only [List.length_drop, List.length_cons] at suffixLen
    have bound : index.val < value.val.length := by omega
    have beforeEnd : index ≠ Slice.len value := by
      intro eq
      simp [eq] at bound
    obtain ⟨found, read, member⟩ := returns (Slice.index_usize_spec value index bound)
    have splitSuffix : value.val.drop index.val = found :: value.val.drop (index.val + 1) := by
      rw [List.drop_eq_getElem_cons bound, member]
    have foundEq : found = 13#u8 := (List.cons.inj (splitSuffix.symm.trans suffix)).1
    obtain ⟨stop, foldRun, advanced, stopBound, tailEq⟩ := obs_fold_end_refines value index suffix ws
    obtain ⟨textEnd, trimRun, textLower, textUpper, textEq⟩ :=
      ows_start_refines value run (index.val - run.val) index ordered inside rfl
    obtain ⟨source, slice, contents, _⟩ := returns
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨run, textEnd⟩ value textLower
        (textUpper.trans inside))
    have sourceEq : source.val = withoutTrailingOws pending := by
      rw [← scanned, ← textEq]
      exact contents
    have sourceLen : source.val.length = (withoutTrailingOws pending).length := by rw [sourceEq]
    simp only [List.length_append, List.length_cons] at room
    obtain ⟨afterRun, beforeSpace, appendRun, runCount, runLayout⟩ :=
      signature_append_refines out source pos (by omega)
    let space := Array.to_slice (Array.make 1#usize [32#u8])
    have spaceEq : space.val = [32#u8] := by decide
    obtain ⟨afterSpace, afterPos, appendSpace, spaceCount, spaceLayout⟩ :=
      signature_append_refines afterRun space beforeSpace (by
        rw [spaceEq, runLayout.1]; simp only [List.length_cons, List.length_nil, Nat.zero_add]; omega)
    rw [spaceEq] at spaceCount spaceLayout
    simp only [List.length_cons, List.length_nil, Nat.zero_add] at spaceCount
    obtain ⟨written, encoded, loop, count, layout⟩ :=
      ih afterSpace afterPos stop stop (Nat.le_refl _) stopBound tailEq (by simp [List.slice]) (by
        rw [spaceLayout.1, runLayout.1]; omega)
    have totalLayout := outputAt_append runLayout
      (runCount ▸ outputAt_append spaceLayout (spaceCount ▸ layout))
    refine ⟨written, encoded, ?_, by simp only [List.length_append, List.length_cons]; omega, ?_⟩
    · rw [signature.value.write_normalized_loop.eq_1]
      dsimp only [space] at appendSpace
      simp [beforeEnd, read, foundEq, signature.value.ows_start, trimRun, slice, appendRun, try_ok,
        foldRun, lift, appendSpace, loop]
    · simpa [sourceEq, List.append_assoc] using totalLayout


end FieldNormalizationInternal
/-- Given a valid trimmed field occurrence and enough room for its unfolded
    octets, the translated writer emits exactly those octets. It preserves the
    caller buffer outside the written prefix and never expands the input. -/
theorem write_normalized_field_refines (value out : Slice U8) (mode : signature.value.ByteMode)
    (unfolding : FieldUnfolding mode (trimmedFieldValue value.val) bytes)
    (room : bytes.length ≤ out.val.length) :
    ∃ written encoded, signature.value.write_normalized value mode out = .ok (.Ok written, encoded) ∧
      written.val = bytes.length ∧ written.val ≤ value.val.length ∧
      written.val ≤ out.val.length ∧ OutputAt out encoded 0 bytes := by
  obtain ⟨trimmed, trim, contents⟩ := trim_field_refines value
  obtain ⟨written, encoded, run, count, layout⟩ :=
    write_normalized_loop_refines mode trimmed unfolding out 0#usize 0#usize 0#usize
      (by simp) (by simp) (by simpa using contents) (by simp [List.slice]) (by simpa using room)
  have exactCount : written.val = bytes.length := by simpa using count
  have trimBound : (trimmedFieldValue value.val).length ≤ value.val.length := by
    simp only [trimmedFieldValue, List.length_reverse]
    exact (List.dropWhile_sublist (l := (value.val.dropWhile fieldOws).reverse) fieldOws).length_le.trans
      (by simpa using (List.dropWhile_sublist (l := value.val) fieldOws).length_le)
  exact ⟨written, encoded, by simp [signature.value.write_normalized, trim, run], exactCount,
    exactCount ▸ (FieldUnfolding.length_le unfolding).trans trimBound, exactCount ▸ room,
    by simpa using layout⟩

/-- A scan over octets with no CR copies them after what it has read. -/
theorem FieldRun.copies (mode : signature.value.ByteMode) (value : List U8) :
    ∀ run : List U8, (∀ byte ∈ value, AllowedUnfoldedOctet mode byte) →
      FieldRun mode run value (run ++ value) := by
  induction value with
  | nil =>
    intro run _
    rw [List.append_nil]
    exact .empty
  | cons byte rest ih =>
    intro run allowed
    have tail := ih (run ++ [byte]) fun b member => allowed b (by simp [member])
    rw [List.append_assoc] at tail
    exact .octet (allowed byte (by simp)) tail

theorem FieldUnfolding.alreadyUnfolded (mode : signature.value.ByteMode) (value : List U8)
    (allowed : ∀ byte ∈ value, AllowedUnfoldedOctet mode byte) :
    FieldUnfolding mode value value :=
  FieldRun.copies mode value [] allowed

/-- An unfolded HTTP field value is trimmed and copied exactly. The plain
    and binary modes share trimming and permit their respective RFC octets. -/
theorem write_unfolded_field_refines (value out : Slice U8) (mode : signature.value.ByteMode)
    (allowed : ∀ byte ∈ trimmedFieldValue value.val, AllowedUnfoldedOctet mode byte)
    (room : (trimmedFieldValue value.val).length ≤ out.val.length) :
    ∃ written encoded, signature.value.write_normalized value mode out = .ok (.Ok written, encoded) ∧
      written.val = (trimmedFieldValue value.val).length ∧
      OutputAt out encoded 0 (trimmedFieldValue value.val) := by
  obtain ⟨written, encoded, run, count, _, _, layout⟩ :=
    write_normalized_field_refines value out mode (FieldUnfolding.alreadyUnfolded mode _ allowed) room
  exact ⟨written, encoded, run, count, layout⟩

/-- The octet of the protocol specification that a translated octet stands for. -/
def fieldOctet (byte : U8) : UInt8 := UInt8.ofNat byte.val


namespace FieldNormalizationInternal
theorem field_octet_toNat (byte : U8) : (fieldOctet byte).toNat = byte.val := by
  have bound : byte.val < 256 := by scalar_tac
  exact UInt8.toNat_ofNat_of_lt' bound


end FieldNormalizationInternal

namespace FieldNormalizationInternal
theorem field_octet_eq (byte : U8) (octet : UInt8) :
    fieldOctet byte = octet ↔ byte.val = octet.toNat := by
  rw [← field_octet_toNat byte]
  exact UInt8.toNat_inj.symm


end FieldNormalizationInternal

namespace FieldNormalizationInternal
theorem field_octet_ows (byte : U8) : SignatureBase.isOWS (fieldOctet byte) = fieldOws byte := by
  have space : (fieldOctet byte == 32) = (byte.val == 32) := by
    rw [Bool.eq_iff_iff]
    simpa using field_octet_eq byte 32
  have tab : (fieldOctet byte == 9) = (byte.val == 9) := by
    rw [Bool.eq_iff_iff]
    simpa using field_octet_eq byte 9
  simp only [SignatureBase.isOWS, fieldOws, space, tab]


end FieldNormalizationInternal

namespace FieldNormalizationInternal
theorem field_octets_dropWhile (value : List U8) :
    (value.map fieldOctet).dropWhile SignatureBase.isOWS = (value.dropWhile fieldOws).map fieldOctet := by
  rw [List.dropWhile_map]
  congr 2
  funext byte
  exact field_octet_ows byte


end FieldNormalizationInternal
private theorem field_octets_withoutTrailingOws (value : List U8) :
    SignatureBase.withoutTrailingOWS (value.map fieldOctet) = (withoutTrailingOws value).map fieldOctet := by
  simp only [SignatureBase.withoutTrailingOWS, withoutTrailingOws, ← List.map_reverse,
    field_octets_dropWhile]

/-- The trimmed value is the specification's `trimOWS` of the same octets. -/
theorem trimmed_field_value_spec (value : List U8) :
    (trimmedFieldValue value).map fieldOctet = SignatureBase.trimOWS (value.map fieldOctet) := by
  have ows : (fun b : UInt8 => b == 32 || b == 9) = SignatureBase.isOWS := rfl
  simp only [SignatureBase.trimOWS, trimmedFieldValue, ows, ← List.map_reverse, field_octets_dropWhile]

/-- A scan emits what the specification's unfolding gives for the octets
    read and the octets still to read, whenever the octets read hold no CR. -/
theorem FieldRun.unfolds (scan : FieldRun mode run value bytes) :
    (∀ byte ∈ run, byte ≠ 13#u8) → ∀ steps, run.length + value.length ≤ steps →
      bytes.map fieldOctet = SignatureBase.unfoldWithin steps ((run ++ value).map fieldOctet) := by
  have plainOctets : ∀ text : List U8, (∀ byte ∈ text, byte ≠ 13#u8) →
      ∀ octet ∈ text.map fieldOctet, octet ≠ 13 := by
    intro text plain octet member
    obtain ⟨byte, inside, rfl⟩ := List.mem_map.mp member
    intro cr
    have value : byte.val = 13 := by simpa using (field_octet_eq byte 13).mp cr
    exact plain byte inside (by apply UScalar.eq_imp; exact value)
  induction scan with
  | @empty run =>
    intro plain steps _
    rw [List.append_nil, SignatureBase.unfoldWithin_plain steps _ (plainOctets run plain)]
  | @octet byte run rest bytes allowed _ ih =>
    intro plain steps enough
    have extended : ∀ b ∈ run ++ [byte], b ≠ 13#u8 := by
      intro b member
      rcases List.mem_append.mp member with before | last
      · exact plain b before
      · rw [List.mem_singleton.mp last]
        exact allowed_octet_not_cr allowed
    have fits : (run ++ [byte]).length + rest.length ≤ steps := by
      simp only [List.length_append, List.length_cons, List.length_nil] at enough ⊢
      omega
    have same := ih extended steps fits
    have joined : run ++ [byte] ++ rest = run ++ byte :: rest := by simp
    rw [joined] at same
    exact same
  | @fold first run rest bytes ws _ ih =>
    intro plain steps enough
    simp only [List.length_cons] at enough
    obtain ⟨fewer, rfl⟩ : ∃ fewer, steps = fewer + 1 := ⟨steps - 1, by omega⟩
    have skipped := (List.dropWhile_sublist (l := rest) fieldOws).length_le
    have tail := ih (by simp) fewer (by simp only [List.length_nil]; omega)
    have firstOws : SignatureBase.isOWS (fieldOctet first) = true := by rw [field_octet_ows, ws]
    have follows : SignatureBase.foldFollows
        (fieldOctet 10#u8 :: fieldOctet first :: rest.map fieldOctet) = true := by
      have lineFeed : fieldOctet 10#u8 = 10 := (field_octet_eq 10#u8 10).mpr (by decide)
      simp [SignatureBase.foldFollows, lineFeed, firstOws]
    have carriageReturn : fieldOctet 13#u8 = 13 := (field_octet_eq 13#u8 13).mpr (by decide)
    have space : fieldOctet 32#u8 = 32 := (field_octet_eq 32#u8 32).mpr (by decide)
    have wire : (run ++ 13#u8 :: 10#u8 :: first :: rest).map fieldOctet =
        run.map fieldOctet ++ 13 :: (fieldOctet 10#u8 :: fieldOctet first :: rest.map fieldOctet) := by
      rw [List.map_append, List.map_cons, List.map_cons, List.map_cons, carriageReturn]
    have resume : ((fieldOctet 10#u8 :: fieldOctet first :: rest.map fieldOctet).drop 1).dropWhile
        SignatureBase.isOWS = (rest.dropWhile fieldOws).map fieldOctet := by
      rw [show (fieldOctet 10#u8 :: fieldOctet first :: rest.map fieldOctet).drop 1 =
        fieldOctet first :: rest.map fieldOctet from rfl,
        List.dropWhile_cons_of_pos firstOws, field_octets_dropWhile]
    rw [wire, SignatureBase.unfoldWithin_fold fewer _ _ (plainOctets run plain) follows,
      field_octets_withoutTrailingOws, resume, List.map_append, List.map_cons, space, tail,
      List.nil_append]

/-- The translated unfolding of a trimmed field value is RFC 9421 §2.1 step 3
    as the protocol specification states it. -/
theorem FieldUnfolding.unfolds (unfolding : FieldUnfolding mode value bytes) :
    bytes.map fieldOctet = SignatureBase.unfold (value.map fieldOctet) := by
  have same := FieldRun.unfolds unfolding (by simp) value.length (by simp)
  simpa [SignatureBase.unfold] using same

/-- The octets the translated writer emits for one field occurrence are the
    specification's field line: trimmed, then unfolded (RFC 9421 §2.1 steps 2
    and 3, the elements of `SignatureBase.fieldLines`). -/
theorem normalized_field_line (value : List U8)
    (unfolding : FieldUnfolding mode (trimmedFieldValue value) bytes) :
    bytes.map fieldOctet =
      SignatureBase.unfold (SignatureBase.trimOWS (value.map fieldOctet)) := by
  rw [← trimmed_field_value_spec]
  exact unfolding.unfolds

example : FieldUnfolding .Ascii
    (trimmedFieldValue [9#u8, 97#u8, 13#u8, 10#u8, 32#u8, 9#u8, 98#u8, 32#u8])
    [97#u8, 32#u8, 98#u8] := by
  change FieldRun .Ascii [] [97#u8, 13#u8, 10#u8, 32#u8, 9#u8, 98#u8] _
  refine .octet (by simp [AllowedUnfoldedOctet]) ?_
  change FieldRun .Ascii [97#u8] _ (withoutTrailingOws [97#u8] ++ 32#u8 :: [98#u8])
  refine .fold (by decide) ?_
  change FieldRun .Ascii [] [98#u8] _
  exact .octet (by simp [AllowedUnfoldedOctet]) .empty

example : FieldUnfolding .Binary
    (trimmedFieldValue [128#u8, 13#u8, 10#u8, 9#u8, 255#u8, 32#u8])
    [128#u8, 32#u8, 255#u8] := by
  change FieldRun .Binary [] [128#u8, 13#u8, 10#u8, 9#u8, 255#u8] _
  refine .octet (by simp [AllowedUnfoldedOctet]) ?_
  change FieldRun .Binary [128#u8] _ (withoutTrailingOws [128#u8] ++ 32#u8 :: [255#u8])
  refine .fold (by decide) ?_
  change FieldRun .Binary [] [255#u8] _
  exact .octet (by simp [AllowedUnfoldedOctet]) .empty

/-- RFC 9112 §5.2: the whitespace before CRLF is part of the fold. -/
example : FieldUnfolding .Ascii
    (trimmedFieldValue [97#u8, 32#u8, 13#u8, 10#u8, 32#u8, 98#u8])
    [97#u8, 32#u8, 98#u8] := by
  change FieldRun .Ascii [] [97#u8, 32#u8, 13#u8, 10#u8, 32#u8, 98#u8] _
  refine .octet (by simp [AllowedUnfoldedOctet]) (.octet (by simp [AllowedUnfoldedOctet]) ?_)
  change FieldRun .Ascii [97#u8, 32#u8] _ (withoutTrailingOws [97#u8, 32#u8] ++ 32#u8 :: [98#u8])
  refine .fold (by decide) ?_
  change FieldRun .Ascii [] [98#u8] _
  exact .octet (by simp [AllowedUnfoldedOctet]) .empty

namespace FieldNormalizationInternal

theorem refused_field_byte (byte : U8) (refused : ¬ AllowedUnfoldedOctet .Ascii byte) :
    signature.value.field_byte byte .Ascii = .ok false := by
  simp only [AllowedUnfoldedOctet, or_false, not_or, not_and] at refused
  obtain ⟨notTab, notVisible⟩ := refused
  have outside : byte.val < 32 ∨ 126 < byte.val := by
    by_cases low : 32 ≤ byte.val
    · exact Or.inr (by have := notVisible low; omega)
    · exact Or.inl (by omega)
  have bound : byte.val ≤ 255 := by scalar_tac
  unfold signature.value.field_byte
  split
  · exact absurd rfl notTab
  · split_ifs <;> first | rfl | (exfalso; scalar_tac)

private theorem branch_invalid {α : Type} :
    core.result.Result.Insts.CoreOpsTry.branch (T := α) (.Err signature.Error.Invalid) =
      .ok (.Break (.Err signature.Error.Invalid)) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry.branch_Err.spec (T := α) signature.Error.Invalid)
  exact run

private theorem residual_invalid (α : Type) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      α (core.convert.FromSame signature.Error) (.Err .Invalid) = .ok (.Err .Invalid) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
      α (core.convert.FromSame signature.Error) .Invalid .Invalid rfl)
  exact run

theorem obs_fold_end_refuses (value : Slice U8) (index : Usize)
    (suffix : value.val.drop index.val = 13#u8 :: tail)
    (notFold : ¬ ∃ first rest, tail = 10#u8 :: first :: rest ∧ fieldOws first = true) :
    signature.value.obs_fold_end value index = .ok (.Err .Invalid) := by
  have max := Slice.length_ineq value
  have suffixLen := congrArg List.length suffix
  simp only [List.length_drop, List.length_cons] at suffixLen
  obtain ⟨remaining, subtract, remainingVal⟩ := returns
    (Usize.sub_spec (x := Slice.len value) (y := index) (by simp; omega))
  have remainingLen : remaining.val = value.val.length - index.val := by simpa using remainingVal.1
  rcases tail with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · have short : ¬ 3 ≤ remaining.val := by simp at suffixLen; omega
    simp [signature.value.obs_fold_end, subtract, short]
  · have short : ¬ 3 ≤ remaining.val := by simp at suffixLen; omega
    simp [signature.value.obs_fold_end, subtract, short]
  · simp only [List.length_cons] at suffixLen
    have long : 3 ≤ remaining.val := by omega
    obtain ⟨lf, addOne, atLf⟩ := returns
      (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
    have lfPos : lf.val = index.val + 1 := atLf
    have lfInside : lf.val < value.val.length := by omega
    obtain ⟨lfByte, readLf, lfSource⟩ := returns (Slice.index_usize_spec value lf lfInside)
    have lfEq : lfByte = x := by
      have octet := congrArg (fun bytes : List U8 => bytes[1]?) suffix
      simp only [List.getElem?_drop, List.getElem?_cons_succ, List.getElem?_cons_zero] at octet
      rw [← lfPos, List.getElem?_eq_getElem lfInside, ← lfSource] at octet
      exact Option.some.inj octet
    by_cases isLf : x = 10#u8
    · subst isLf
      obtain ⟨start, addTwo, atStart⟩ := returns
        (Usize.add_spec (x := index) (y := 2#usize) (by scalar_tac))
      have startPos : start.val = index.val + 2 := atStart
      have startInside : start.val < value.val.length := by omega
      obtain ⟨wsByte, readWs, wsSource⟩ := returns (Slice.index_usize_spec value start startInside)
      have wsEq : wsByte = y := by
        have octet := congrArg (fun bytes : List U8 => bytes[2]?) suffix
        simp only [List.getElem?_drop, List.getElem?_cons_succ, List.getElem?_cons_zero] at octet
        rw [← startPos, List.getElem?_eq_getElem startInside, ← wsSource] at octet
        exact Option.some.inj octet
      have notWs : fieldOws y = false := by
        cases ws : fieldOws y
        · rfl
        · exact absurd ⟨y, rest, rfl, ws⟩ notFold
      simp [signature.value.obs_fold_end, subtract, addOne, readLf, lfEq, addTwo, readWs,
        wsEq, field_ows_refines y, notWs]
    · have differs : ¬ x.val = 10 := fun eq => isLf (by apply UScalar.eq_imp; exact eq)
      simp [signature.value.obs_fold_end, subtract, addOne, readLf, lfEq, differs]

theorem write_normalized_eq (value trimmed out : Slice U8) (mode : signature.value.ByteMode)
    (trim : signature.value.trim value = .ok trimmed) :
    signature.value.write_normalized value mode out =
      signature.value.write_normalized_loop mode out trimmed 0#usize 0#usize 0#usize := by
  simp [signature.value.write_normalized, trim]

theorem write_normalized_loop_fold_ok (value out afterRun afterSpace source : Slice U8)
    (pos index run textEnd beforeSpace stop afterPos : Usize)
    (beforeEnd : index ≠ Slice.len value)
    (read : Slice.index_usize value index = .ok 13#u8)
    (trimRun : signature.value.ows_start_loop value run index = .ok textEnd)
    (slice : core.slice.index.SliceIndexRangeUsizeSlice.index ⟨run, textEnd⟩ value = .ok source)
    (appendRun : signature.append out pos source = .ok (.Ok (), afterRun, beforeSpace))
    (foldRun : signature.value.obs_fold_end value index = .ok (.Ok stop))
    (appendSpace : signature.append afterRun beforeSpace (Array.to_slice (Array.make 1#usize [32#u8])) =
      .ok (.Ok (), afterSpace, afterPos)) :
    signature.value.write_normalized_loop .Ascii out value pos index run =
      signature.value.write_normalized_loop .Ascii afterSpace value afterPos stop stop := by
  rw [signature.value.write_normalized_loop.eq_1]
  simp [beforeEnd, read, signature.value.ows_start, trimRun, slice, appendRun, try_ok,
    foldRun, lift, appendSpace]

theorem write_normalized_loop_fold_err (value out afterRun source : Slice U8)
    (pos index run textEnd beforeSpace : Usize)
    (beforeEnd : index ≠ Slice.len value)
    (read : Slice.index_usize value index = .ok 13#u8)
    (trimRun : signature.value.ows_start_loop value run index = .ok textEnd)
    (slice : core.slice.index.SliceIndexRangeUsizeSlice.index ⟨run, textEnd⟩ value = .ok source)
    (appendRun : signature.append out pos source = .ok (.Ok (), afterRun, beforeSpace))
    (refused : signature.value.obs_fold_end value index = .ok (.Err .Invalid)) :
    signature.value.write_normalized_loop .Ascii out value pos index run =
      .ok (.Err .Invalid, afterRun) := by
  rw [signature.value.write_normalized_loop.eq_1]
  simp [beforeEnd, read, signature.value.ows_start, trimRun, slice, appendRun, try_ok,
    refused, branch_invalid, residual_invalid]

theorem write_normalized_loop_octet_ok (value out : Slice U8)
    (pos index run next : Usize) (byte : U8)
    (beforeEnd : index ≠ Slice.len value)
    (read : Slice.index_usize value index = .ok byte)
    (cr : byte ≠ 13#u8)
    (allowed : AllowedUnfoldedOctet .Ascii byte)
    (add : (index + 1#usize) = Result.ok next) :
    signature.value.write_normalized_loop .Ascii out value pos index run =
      signature.value.write_normalized_loop .Ascii out value pos next run := by
  rw [signature.value.write_normalized_loop.eq_1]
  simp [beforeEnd, read, cr, allowed_field_byte .Ascii byte allowed, add]

theorem write_normalized_loop_octet_err (value out : Slice U8)
    (pos index run : Usize) (byte : U8)
    (beforeEnd : index ≠ Slice.len value)
    (read : Slice.index_usize value index = .ok byte)
    (cr : byte ≠ 13#u8)
    (refused : ¬ AllowedUnfoldedOctet .Ascii byte) :
    signature.value.write_normalized_loop .Ascii out value pos index run =
      .ok (.Err .Invalid, out) := by
  rw [signature.value.write_normalized_loop.eq_1]
  simp [beforeEnd, read, cr, refused_field_byte byte refused]

end FieldNormalizationInternal

end HttpsigInterface

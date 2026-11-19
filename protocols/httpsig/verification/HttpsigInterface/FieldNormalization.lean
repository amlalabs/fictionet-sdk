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

/-- The supported per-occurrence unfolding for RFC 9421 §§2.1 and 2.1.3.
    Give this relation the already trimmed field value. Only an HTTP/1.1
    adapter may supply obsolete folding. A fold consumes CRLF and the
    maximal nonempty run of following SP and HTAB. The fallback preserves
    interior whitespace before CRLF. RFC 9112 §5.2 includes optional
    whitespace before CRLF in its obs-fold rule, so agreement with removal
    of that whole rule applies when the adapter supplies no such prefix.
    Edge trimming can also erase the required whitespace of a terminal
    fold. The relation requires a complete fold after trimming. -/
inductive FieldUnfolding (mode : signature.value.ByteMode) :
    List U8 → List U8 → Prop where
  | empty : FieldUnfolding mode [] []
  | octet : AllowedUnfoldedOctet mode byte → FieldUnfolding mode rest bytes →
      FieldUnfolding mode (byte :: rest) (byte :: bytes)
  | fold : fieldOws first = true →
      FieldUnfolding mode (rest.dropWhile fieldOws) bytes →
      FieldUnfolding mode (13#u8 :: 10#u8 :: first :: rest) (32#u8 :: bytes)

theorem FieldUnfolding.length_le (unfolding : FieldUnfolding mode value bytes) :
    bytes.length ≤ value.length := by
  induction unfolding with
  | empty => simp
  | octet _ _ ih => simpa using ih
  | @fold first tail rest ws folded ih =>
    have bound := (List.dropWhile_sublist (l := rest) fieldOws).length_le
    simp only [List.length_cons] at *
    omega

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

private theorem obs_fold_end_refines (value : Slice U8) (index : Usize)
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

private theorem write_normalized_loop_refines (mode : signature.value.ByteMode) (value : Slice U8)
    (unfolding : FieldUnfolding mode input bytes) :
    ∀ (out : Slice U8) (pos index run : Usize),
      run.val ≤ index.val → index.val ≤ value.val.length → value.val.drop index.val = input →
      pos.val + (index.val - run.val) + bytes.length ≤ out.val.length →
      ∃ written encoded,
        signature.value.write_normalized_loop mode out value pos index run =
          .ok (.Ok written, encoded) ∧
        written.val = pos.val + (index.val - run.val) + bytes.length ∧
        OutputAt out encoded pos.val (value.val.slice run.val index.val ++ bytes) := by
  induction unfolding with
  | empty =>
    intro out pos index run ordered inside suffix room
    have atEnd : index = Slice.len value := by
      apply UScalar.eq_imp
      have len := congrArg List.length suffix
      simp at len ⊢
      omega
    obtain ⟨source, slice, contents, _⟩ := returns
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨run⟩ value (by simp; omega))
    have sourceEq : source.val = value.val.slice run.val index.val := by
      rw [contents, List.slice, List.take_of_length_le]
      simp [atEnd]
    have len : source.val.length = index.val - run.val := by
      rw [sourceEq]
      simp [List.slice]
      omega
    obtain ⟨encoded, written, append, count, layout⟩ :=
      signature_append_refines out source pos (by simp only [len, List.length_nil, Nat.add_zero] at *; exact room)
    refine ⟨written, encoded, ?_, by simpa [len] using count, by simpa [sourceEq] using layout⟩
    rw [signature.value.write_normalized_loop.eq_1]
    simp [atEnd, slice, append, try_ok]
  | @octet byte rest tail allowed _ ih =>
    intro out pos index run ordered inside suffix room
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
    obtain ⟨written, encoded, loop, count, layout⟩ :=
      ih out pos next run (by omega) (by omega) (by simpa [nextPos] using restEq)
        (by simp only [List.length_cons] at room; omega)
    have extended : value.val.slice run.val next.val = value.val.slice run.val index.val ++ [byte] := by
      rw [slice_last value.val run.val next.val (by omega) (by omega)]
      have prior : next.val - 1 = index.val := by omega
      simp only [prior, ← member, foundEq]
    refine ⟨written, encoded, ?_, by simp only [List.length_cons]; omega, ?_⟩
    · rw [signature.value.write_normalized_loop.eq_1]
      simp [beforeEnd, read, foundEq, allowed_octet_not_cr allowed, allowed_field_byte mode byte allowed,
        add, loop]
    · simpa [extended, List.append_assoc] using layout
  | @fold first rest tail ws _ ih =>
    intro out pos index run ordered inside suffix room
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
    obtain ⟨source, slice, contents, _⟩ := returns
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨run, index⟩ value ordered inside)
    have sourceEq : source.val = value.val.slice run.val index.val := contents
    have len : source.val.length = index.val - run.val := by
      rw [sourceEq]
      simp [List.slice]
      omega
    simp only [List.length_cons] at room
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
      ih afterSpace afterPos stop stop (Nat.le_refl _) stopBound tailEq (by
        rw [spaceLayout.1, runLayout.1]; omega)
    have noRun : value.val.slice stop.val stop.val = [] := by simp [List.slice]
    have totalLayout := outputAt_append runLayout
      (runCount ▸ outputAt_append spaceLayout (spaceCount ▸ layout))
    refine ⟨written, encoded, ?_, by simp only [List.length_cons]; omega, ?_⟩
    · rw [signature.value.write_normalized_loop.eq_1]
      dsimp only [space] at appendSpace
      simp [beforeEnd, read, foundEq, slice, appendRun, try_ok, foldRun, lift, appendSpace, loop]
    · simpa [sourceEq, noRun, List.append_assoc] using totalLayout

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
      (by simp) (by simp) (by simpa using contents) (by simpa using room)
  have exactCount : written.val = bytes.length := by simpa using count
  have trimBound : (trimmedFieldValue value.val).length ≤ value.val.length := by
    simp only [trimmedFieldValue, List.length_reverse]
    exact (List.dropWhile_sublist (l := (value.val.dropWhile fieldOws).reverse) fieldOws).length_le.trans
      (by simpa using (List.dropWhile_sublist (l := value.val) fieldOws).length_le)
  exact ⟨written, encoded, by simp [signature.value.write_normalized, trim, run], exactCount,
    exactCount ▸ unfolding.length_le.trans trimBound, exactCount ▸ room,
    by simpa [List.slice] using layout⟩

theorem FieldUnfolding.alreadyUnfolded (mode : signature.value.ByteMode) (value : List U8)
    (allowed : ∀ byte ∈ value, AllowedUnfoldedOctet mode byte) :
    FieldUnfolding mode value value := by
  induction value with
  | nil => exact .empty
  | cons byte rest ih =>
    exact .octet (allowed byte (by simp)) (ih fun b member => allowed b (by simp [member]))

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

example : FieldUnfolding .Ascii
    (trimmedFieldValue [9#u8, 97#u8, 13#u8, 10#u8, 32#u8, 9#u8, 98#u8, 32#u8])
    [97#u8, 32#u8, 98#u8] := by
  change FieldUnfolding .Ascii [97#u8, 13#u8, 10#u8, 32#u8, 9#u8, 98#u8] _
  refine .octet (by simp [AllowedUnfoldedOctet]) (.fold (by decide) ?_)
  change FieldUnfolding .Ascii [98#u8] _
  exact .octet (by simp [AllowedUnfoldedOctet]) .empty

example : FieldUnfolding .Binary
    (trimmedFieldValue [128#u8, 13#u8, 10#u8, 9#u8, 255#u8, 32#u8])
    [128#u8, 32#u8, 255#u8] := by
  change FieldUnfolding .Binary [128#u8, 13#u8, 10#u8, 9#u8, 255#u8] _
  refine .octet (by simp [AllowedUnfoldedOctet]) (.fold (by decide) ?_)
  change FieldUnfolding .Binary [255#u8] _
  exact .octet (by simp [AllowedUnfoldedOctet]) .empty

example : FieldUnfolding .Ascii
    (trimmedFieldValue [97#u8, 32#u8, 13#u8, 10#u8, 32#u8, 98#u8])
    [97#u8, 32#u8, 32#u8, 98#u8] := by
  change FieldUnfolding .Ascii [97#u8, 32#u8, 13#u8, 10#u8, 32#u8, 98#u8] _
  exact .octet (by simp [AllowedUnfoldedOctet])
    (.octet (by simp [AllowedUnfoldedOctet]) (.fold (by decide) (.octet (by simp [AllowedUnfoldedOctet]) .empty)))

end HttpsigInterface

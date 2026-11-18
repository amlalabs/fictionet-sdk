import TlsRustOpen

open Aeneas Aeneas.Std Result
open fictionet_core.piece
open fictionet_engine_tls record
open TableProofs (ok_of_spec)

namespace TlsRust.Owned

variable {B : Type}

/-- The world's mutable ordering of bytes agrees with its immutable view.
Writing back the original borrow preserves the exact owner. -/
structure BufferBorrow (reader : core.convert.AsRef B (Slice U8))
    (writer : core.convert.AsMut B (Slice U8)) (owner : B) where
  backing : Slice U8
  commit : Slice U8 → B
  borrowed : writer.as_mut owner = ok (backing, commit)
  unchanged : commit backing = owner
  readback : ∀ current, current.length = backing.length → reader.as_ref (commit current) = ok current

private theorem piece_bytes (reader : core.convert.AsRef B (Slice U8)) (p : Piece B)
    (whole : Slice U8) (visible : reader.as_ref p.bytes = ok whole)
    (ordered : p.start.val ≤ p.end.val) (inside : p.end.val ≤ whole.length) :
    ∃ v, Piece.Insts.CoreConvertAsRefSliceU8.as_ref reader p = ok v ∧
       v.val = whole.val.slice p.start.val p.end.val := by
  unfold Piece.Insts.CoreConvertAsRefSliceU8.as_ref
  rw [visible, bind_ok]
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, UScalar.le_equiv,
    ordered, inside, Slice.length, true_and, ↓reduceIte, bind_ok]
  exact ⟨_, rfl, by simp⟩

private theorem restore_slice (whole part : Slice U8) (lo hi : Nat)
    (range : part.val = whole.val.slice lo hi) (size : part.length = hi - lo)
    (ordered : lo ≤ hi) (inside : hi ≤ whole.length) :
    whole.setSlice! lo part.val = whole := by
  have len : part.val.length = hi - lo := size
  have le : part.val.length ≤ whole.val.length - lo := by
    change hi ≤ whole.val.length at inside
    omega
  apply Slice.ext
  rw [Slice.setSlice!_val, List.setSlice!, Nat.min_eq_left le, List.take_length, len]
  rw [range, List.slice, ← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]

private theorem read_replaced_range (whole edited : Slice U8) (lo atEnd startAt endAt : Nat)
    (bounds : lo ≤ startAt ∧ startAt ≤ endAt ∧ endAt ≤ atEnd ∧ atEnd ≤ whole.length)
    (size : edited.length = atEnd - lo) :
    (whole.setSlice! lo edited.val).val.slice startAt endAt =
      edited.val.slice (startAt - lo) (endAt - lo) := by
  obtain ⟨offset, ordered, ends, inside⟩ := bounds
  have len : edited.val.length = atEnd - lo := size
  have le : edited.val.length ≤ whole.val.length - lo := by
    change atEnd ≤ whole.val.length at inside
    omega
  rw [Slice.setSlice!_val, List.setSlice!, Nat.min_eq_left le, List.take_length, len]
  unfold List.slice
  have prefixSize : (whole.val.take lo).length = lo := List.length_take_of_le (by
    change atEnd ≤ whole.val.length at inside
    omega)
  have dropPrefix : (whole.val.take lo).drop startAt = [] :=
    List.drop_eq_nil_of_le (by rw [prefixSize]; exact offset)
  rw [List.append_assoc, List.drop_append, prefixSize, dropPrefix, List.nil_append, List.drop_append_of_le_length (by omega : startAt - lo ≤ edited.val.length)]
  rw [List.take_append_of_le_length (by rw [List.length_drop, len]; omega)]
  rw [show endAt - startAt = endAt - lo - (startAt - lo) by omega]

private theorem sub_value (x y : Usize) :
    (core.num.Usize.saturating_sub x y).val = x.val - y.val := by
  change (UScalar.saturating_sub x y).val = _
  simp only [UScalar.saturating_sub, Nat.zero_le, max_eq_right, UScalar.val, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) x.hBounds)

private theorem content_range (reader : core.convert.AsRef B (Slice U8)) (p : Piece B)
    (content : Usize) (fits : p.start.val + 5 + content.val ≤ p.end.val) :
    ∃ front result,
      Piece.Insts.Fictionet_coreSourceU8.skip reader p 5#usize = ok front ∧
      Piece.truncate reader front content = ok result ∧ result.bytes = p.bytes ∧
      result.start.val = p.start.val + 5 ∧ result.end.val = p.start.val + 5 + content.val := by
  let first := core.num.Usize.saturating_add p.start 5#usize
  have maxEnd : p.end.val ≤ Usize.max := by scalar_tac
  have firstVal : first.val = p.start.val + 5 := by
    simp only [first, core.num.Usize.saturating_add_val_eq, UScalar.ofNatCore_val_eq]
    rw [UScalar.max_USize_eq, Nat.min_eq_right (by omega)]
  let advance := { p with start := first }
  have skip : Piece.Insts.Fictionet_coreSourceU8.skip reader p 5#usize = ok advance := by
    have width : ¬ (core.num.Usize.saturating_sub p.end p.start).val < 5 := by
      rw [sub_value]
      omega
    simp [Piece.Insts.Fictionet_coreSourceU8.skip, Piece.len, lift, core.cmp.impls.OrdUsize.min,
      width, advance, first]
  by_cases shorter : content.val < p.end.val - (p.start.val + 5)
  · let stop := core.num.Usize.saturating_add first content
    have endVal : stop.val = p.start.val + 5 + content.val := by
      simp only [stop, core.num.Usize.saturating_add_val_eq, firstVal]
      rw [UScalar.max_USize_eq, Nat.min_eq_right (by omega)]
    have less : content.val < (core.num.Usize.saturating_sub p.end first).val := by
      rw [sub_value, firstVal]
      exact shorter
    exact ⟨advance, { advance with «end» := stop }, skip,
      by simp [Piece.truncate, Piece.len, advance, less, stop, lift], rfl, firstVal, endVal⟩
  · have equal : p.end.val = p.start.val + 5 + content.val := by omega
    have notLess : ¬content.val < (core.num.Usize.saturating_sub p.end first).val := by
      rw [sub_value, firstVal]
      exact shorter
    exact ⟨advance, advance, skip, by simp [Piece.truncate, Piece.len, advance, notLess],
      rfl, firstVal, equal⟩

structure RangeBorrow (reader : core.convert.AsRef B (Slice U8))
    (writer : core.convert.AsMut B (Slice U8)) (p : Piece B) where
  wire : Slice U8
  commit : Slice U8 → Piece B
  borrowed : Piece.Insts.CoreConvertAsMutSliceU8.as_mut reader writer p = ok (wire, commit)
  viewed : Piece.Insts.CoreConvertAsRefSliceU8.as_ref reader p = ok wire
  extent : wire.length = p.end.val - p.start.val
  unchanged : commit wire = p
  start_same : ∀ v, (commit v).start = p.start
  end_same : ∀ v, (commit v).end = p.end
  view_subrange : ∀ edited (lo hi : Usize), edited.length = wire.length →
    p.start.val ≤ lo.val → lo.val ≤ hi.val → hi.val ≤ p.end.val →
    ∃ v, Piece.Insts.CoreConvertAsRefSliceU8.as_ref reader
      { commit edited with start := lo, «end» := hi } = ok v ∧
      v.val = edited.val.slice (lo.val - p.start.val) (hi.val - p.start.val)

theorem borrow_range (reader : core.convert.AsRef B (Slice U8))
    (writer : core.convert.AsMut B (Slice U8)) (p : Piece B)
    (borrow : BufferBorrow reader writer p.bytes) (ordered : p.start.val ≤ p.end.val)
    (inside : p.end.val ≤ borrow.backing.length) : Nonempty (RangeBorrow reader writer p) := by
  let whole := borrow.backing
  let extent : core.ops.range.Range Usize := ⟨p.start, p.end⟩
  obtain ⟨⟨raw, changeRange⟩, ranged, exactWire, size, commitRange⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec extent whole
      (by simpa [extent, UScalar.le_equiv] using ordered) (by simpa [extent, whole] using inside))
  let commit := fun edited : Slice U8 => { p with bytes := borrow.commit (changeRange edited) }
  have unmodified := restore_slice whole raw p.start.val p.end.val exactWire size ordered inside
  have readOriginal : reader.as_ref p.bytes = ok whole := by
    exact borrow.unchanged ▸ borrow.readback borrow.backing rfl
  obtain ⟨asRef, read, asRefBytes⟩ := piece_bytes reader p whole readOriginal ordered inside
  have visible : asRef = raw := Slice.ext _ _ (asRefBytes.trans exactWire.symm)
  refine ⟨⟨raw, commit, ?_, visible ▸ read, size, ?_, fun _ => rfl, fun _ => rfl, ?_⟩⟩
  · have ranged' : core.slice.index.SliceIndexRangeUsizeSlice.index_mut ⟨p.start, p.end⟩
        borrow.backing = ok (raw, changeRange) := ranged
    simp [Piece.Insts.CoreConvertAsMutSliceU8.as_mut, borrow.borrowed, UScalar.le_equiv, ordered,
      inside, ranged', commit]
  · have rest : borrow.commit (changeRange raw) = p.bytes := by
      rw [commitRange, unmodified]
      exact borrow.unchanged
    cases p
    simp only [commit, rest]
  · intro edited low high width start ordered' stop
    let updated := whole.setSlice! p.start.val edited.val
    have length : updated.length = whole.length := Slice.setSlice!_length ..
    let narrowed : Piece B := { commit edited with start := low, «end» := high }
    have reads : reader.as_ref narrowed.bytes = ok updated := by
      simpa only [narrowed, commit, commitRange, extent] using borrow.readback updated length
    obtain ⟨v, got, contents⟩ := piece_bytes reader narrowed updated reads ordered' (by
      change high.val ≤ updated.length
      rw [length]
      exact stop.trans inside)
    refine ⟨v, got, contents.trans ?_⟩
    exact read_replaced_range whole edited p.start.val p.end.val low.val high.val
      ⟨start, ordered', stop, inside⟩ (width.trans size)

private def AuthenticatedError (reader : core.convert.AsRef B (Slice U8))
    (original returned : Piece B) (clear : Tls.Bytes) : Prop :=
  returned.start = original.start ∧ returned.end = original.end ∧
    ∃ visible, Piece.Insts.CoreConvertAsRefSliceU8.as_ref reader returned = ok visible ∧
      Open.segment visible 5 (5 + clear.length) = clear

private theorem read_all {reader : core.convert.AsRef B (Slice U8)}
    {writer : core.convert.AsMut B (Slice U8)} {p : Piece B} (held : RangeBorrow reader writer p)
    (ordered : p.start.val ≤ p.end.val) (edited : Slice U8) (size : edited.length = held.wire.length) :
    Piece.Insts.CoreConvertAsRefSliceU8.as_ref reader (held.commit edited) = ok edited := by
  obtain ⟨visible, read, region⟩ := held.view_subrange edited p.start p.end size (Nat.le_refl _)
    ordered (Nat.le_refl _)
  have same : { held.commit edited with start := p.start, «end» := p.end } = held.commit edited := by
    rw [← held.start_same edited, ← held.end_same edited]
  rw [same] at read
  have val : visible.val = edited.val := by
    rw [region, List.slice, Nat.sub_self, List.drop_zero, Nat.sub_zero,
      ← held.extent, ← size]
    exact List.take_length
  rw [Slice.ext _ _ val] at read
  exact read

/-- Bind the in-place inspection to the exact full input range, then hand
delivery the content as a narrowed owner over the same edited backing. -/
theorem ready_record_content {reader : core.convert.AsRef B (Slice U8)}
    {writer : core.convert.AsMut B (Slice U8)} {original : Piece B}
    (held : RangeBorrow reader writer original) (edited : Slice U8)
    (width : edited.length = held.wire.length) (content : read.RecordContent)
    (fits : 5 + content.content_bytes.val ≤ held.wire.length) :
    ∃ payload part,
      read.ReadyRecord.into_content reader ⟨content, held.commit edited⟩ = ok (content, payload) ∧
      payload.bytes = (held.commit edited).bytes ∧
      payload.start.val = original.start.val + 5 ∧
      payload.end.val = payload.start.val + content.content_bytes.val ∧
      Piece.Insts.CoreConvertAsRefSliceU8.as_ref reader payload = ok part ∧
      bytes part = Open.segment edited 5 (5 + content.content_bytes.val) := by
  have wholeSize := held.extent
  have contentFits : (held.commit edited).start.val + 5 + content.content_bytes.val ≤
      (held.commit edited).end.val := by rw [held.start_same, held.end_same]; omega
  obtain ⟨front, payload, skip, truncate, backing, startAt, endAt⟩ :=
    content_range reader (held.commit edited) content.content_bytes contentFits
  rw [held.start_same] at startAt endAt
  obtain ⟨part, view, range⟩ := held.view_subrange edited payload.start payload.end width
    (by omega) (by omega) (by omega)
  have same : { held.commit edited with start := payload.start, «end» := payload.end } = payload := by
    cases payload
    simp only at backing ⊢
    rw [backing]
  rw [same] at view
  have octets : bytes part = Open.segment edited 5 (5 + content.content_bytes.val) := by
    rw [bytes, range, startAt, endAt, Open.segment, bytes]
    rw [show original.start.val + 5 - original.start.val = 5 by omega,
      show original.start.val + 5 + content.content_bytes.val - original.start.val =
        5 + content.content_bytes.val by omega]
    simp [List.slice]
  refine ⟨payload, part, ?_, backing, startAt, by simpa only [startAt] using endAt, view, octets⟩
  simp [read.ReadyRecord.into_content, record.HEADER, skip, truncate]

/-- The translated owned entry point delivers the exact inner content of a
framed ciphertext without narrowing or changing the owner on authentication
failure. Authenticated framing errors return the original range with the open
bytes still in it. The readable and writable views share the same backing. -/
theorem open_owned_ciphertext {A : Type} (inst : Aead A) (traffic : Traffic A)
    (reader : core.convert.AsRef B (Slice U8)) (writer : core.convert.AsMut B (Slice U8))
    (original : Piece B) (borrow : BufferBorrow reader writer original.bytes)
    (ordered : original.start.val ≤ original.end.val) (inside : original.end.val ≤ borrow.backing.length)
    (wire : Slice U8) (visible : Piece.Insts.CoreConvertAsRefSliceU8.as_ref reader original = ok wire)
    (header : Header) (parsed : record.decode wire = ok (.Ok header)) (encrypted : header.kind = 23#u8)
    (extent : header.length.val + 5 = wire.length)
    (decrypt : Tls.Bytes → Tls.Bytes → Tls.Bytes → Option Tls.Bytes)
    (crypto : Open.Opens inst traffic.aead traffic.expansion.val decrypt) :
    let cleartext := decrypt (Tls.recordNonce (traffic.iv.val.map byte) traffic.sequence.val)
      ((bytes wire).take 5) ((bytes wire).drop 5)
    Traffic.open_owned inst reader writer traffic original ⦃ result =>
      if traffic.exhausted then result = (.Err (.SequenceLimit, original), traffic) else
      match cleartext with
      | none => result = (.Err (.BadMac, original), traffic)
      | some clear =>
        if 16385 < clear.length then ∃ returned,
          result = (.Err (.Overflow, returned), traffic) ∧ AuthenticatedError reader original returned clear
        else match TlsEngine.splitInner clear with
        | none => ∃ returned, result = (.Err (.AllZero, returned), traffic) ∧
            AuthenticatedError reader original returned clear
        | some (kind, content) => ∃ tag payload next v,
            result = (.Ok (tag, payload), next) ∧ byte tag = kind ∧
            Piece.Insts.CoreConvertAsRefSliceU8.as_ref reader payload = ok v ∧ bytes v = content ∧
            payload.start.val = original.start.val + 5 ∧ payload.end.val = payload.start.val + content.length ∧
            Sequence.count next = Sequence.count traffic + 1 ∧ next.aead = traffic.aead ∧
            next.iv = traffic.iv ∧ next.write_limit = traffic.write_limit ∧ next.expansion = traffic.expansion ⦄ := by
  dsimp only
  obtain ⟨held⟩ := borrow_range reader writer original borrow ordered inside
  have aligns : held.wire = wire := by
    simpa only [Result.ok.injEq] using held.viewed.symm.trans visible
  have unchanged : held.commit wire = original := by rw [← aligns]; exact held.unchanged
  obtain ⟨⟨outcome, next, edited⟩, openRun, agrees⟩ :=
    ok_of_spec (Open.open_ciphertext inst traffic decrypt crypto wire header parsed encrypted extent)
  rw [Traffic.open_owned, held.borrowed, bind_ok, aligns]
  change (do
    let (r, state, octets) ← Traffic.open inst traffic wire
    match r with
    | .Ok opened =>
      let body ← Piece.Insts.Fictionet_coreSourceU8.skip reader (held.commit octets) HEADER
      let content ← Piece.truncate reader body opened.content
      ok (core.result.Result.Ok (opened.kind, content), state)
    | .Err error => ok (core.result.Result.Err (error, held.commit octets), state)) ⦃ _ ⦄
  rw [openRun, bind_ok]
  cases exhausted : traffic.exhausted
  · simp only [exhausted, Bool.false_eq_true, ↓reduceIte] at agrees ⊢
    cases cleartext : decrypt (Tls.recordNonce (traffic.iv.val.map byte) traffic.sequence.val)
        ((bytes wire).take 5) ((bytes wire).drop 5) with
    | none =>
      simp only [cleartext, Prod.mk.injEq] at agrees
      obtain ⟨rfl, rfl, rfl⟩ := agrees
      simp [unchanged]
    | some clear =>
      simp only [cleartext] at agrees
      obtain ⟨size, decrypted, verdict⟩ := agrees
      have openedView := read_all held ordered edited (size.trans (congrArg Slice.length aligns.symm))
      have readError : AuthenticatedError reader original (held.commit edited) clear :=
        ⟨held.start_same _, held.end_same _, edited, openedView, decrypted⟩
      by_cases tooLong : 16385 < clear.length
      · simp only [tooLong, ↓reduceIte] at verdict
        obtain ⟨rfl, rfl⟩ := verdict
        simpa [tooLong] using readError
      · simp only [tooLong, ↓reduceIte] at verdict ⊢
        cases split : TlsEngine.splitInner clear with
        | none =>
          simp only [split] at verdict
          obtain ⟨rfl, rfl⟩ := verdict
          simpa using readError
        | some parsed =>
          rcases parsed with ⟨kind, content⟩
          simp only [split] at verdict
          obtain ⟨opened, rfl, tag, len, actual, count, key, iv, budget, width⟩ := verdict
          have contentFits : 5 + opened.content.val ≤ edited.length := by
            have within := congrArg List.length actual
            simp only [Open.segment, Nat.add_sub_cancel_left, List.length_take, List.length_drop,
              bytes, List.length_map] at within
            change edited.val.length = wire.length at size
            change 5 + opened.content.val ≤ edited.val.length
            omega
          have inputSize : edited.length = original.end.val - original.start.val :=
            size.trans (aligns ▸ held.extent)
          obtain ⟨front, payload, skip, truncate, backing, startAt, endAt⟩ :=
            content_range reader (held.commit edited) opened.content (by
              rw [held.start_same, held.end_same]
              omega)
          rw [held.start_same] at startAt endAt
          obtain ⟨v, read, range⟩ := held.view_subrange edited payload.start payload.end
            (size.trans (congrArg Slice.length aligns.symm)) (by omega) (by omega) (by omega)
          have owner : { held.commit edited with start := payload.start, «end» := payload.end } = payload := by
            cases payload
            simp only at backing ⊢
            rw [backing]
          rw [owner] at read
          have payloadBytes : bytes v = content := by
            rw [bytes, range, startAt, endAt]
            rw [show original.start.val + 5 + opened.content.val - original.start.val =
              5 + opened.content.val by omega]
            simpa [Open.segment, List.slice, bytes] using actual
          change (do
            let body ← Piece.Insts.Fictionet_coreSourceU8.skip reader (held.commit edited) HEADER
            let clear ← Piece.truncate reader body opened.content
            ok (core.result.Result.Ok (opened.kind, clear), next)) ⦃ _ ⦄
          simp only [record.HEADER, skip, bind_ok, truncate, WP.spec_ok]
          exact ⟨_, _, _, _, rfl, tag, read, payloadBytes, startAt, by omega, count, key, iv, budget, width⟩
  · simp only [exhausted, ↓reduceIte, Prod.mk.injEq] at agrees ⊢
    obtain ⟨rfl, rfl, rfl⟩ := agrees
    simp [unchanged]

end TlsRust.Owned

#print axioms TlsRust.Owned.open_owned_ciphertext
#print axioms TlsRust.Owned.ready_record_content

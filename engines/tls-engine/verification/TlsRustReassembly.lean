import TlsRustControl

open Aeneas Aeneas.Std Result
open fictionet_engine_tls handshake
open TableProofs (ok_of_spec)

namespace TlsRust.Reassembly

/-- Before another record is processed, the staging bytes are exactly one
proper prefix. The target is computed at the first complete header. -/
def Held (rust : handshake.Reassembly) (staged : Tls.Bytes) : Prop :=
  Control.vecBytes rust.buffer = staged ∧
  if staged.length < 4 then rust.target.val = 0 else
    TlsEngine.frameLength staged = some rust.target.val ∧ staged.length < rust.target.val

theorem clear (rust : handshake.Reassembly) :
    handshake.Reassembly.clear rust ⦃ reset => Held reset [] ⦄ := by
  unfold handshake.Reassembly.clear
  step*
  simp [Held, Control.vecBytes, List.resize, *]

theorem starts (buffer : alloc.vec.Vec U8) :
    handshake.Reassembly.new buffer ⦃ rust => Held rust [] ⦄ := by
  simpa [handshake.Reassembly.new] using clear ⟨buffer, 0#usize⟩

theorem pending (rust : handshake.Reassembly) (held : Held rust staged) :
    handshake.Reassembly.pending rust = ok (alloc.vec.Vec.deref rust.buffer) ∧
      bytes (alloc.vec.Vec.deref rust.buffer) = staged := by
  exact ⟨rfl, by simpa [bytes, alloc.vec.Vec.deref, Control.vecBytes] using held.1⟩

private theorem raw_length (record : Slice U8) (start : Usize)
    (room : start.val + 4 ≤ record.val.length) :
    handshake.wire_length record start ⦃ result =>
      result.val = 4 + record.val[start.val + 1].val * 65536 +
        record.val[start.val + 2].val * 256 + record.val[start.val + 3].val ⦄ := by
  unfold handshake.wire_length
  simp only [handshake.HEADER]
  step*

private theorem frame_length_header (wire : Tls.Bytes) (room : 4 ≤ wire.length) :
    TlsEngine.frameLength wire =
      some (4 + wire[1].toNat * 65536 + wire[2].toNat * 256 + wire[3].toNat) := by
  match wire, room with
  | _ :: _ :: _ :: _ :: _, _ => simp [TlsEngine.frameLength]; omega

theorem wire_length (record : Slice U8) (start : Usize)
    (room : start.val + 4 ≤ record.val.length) :
    handshake.wire_length record start ⦃ result =>
      TlsEngine.frameLength ((bytes record).drop start.val) = some result.val ⦄ := by
  apply WP.spec_mono (raw_length record start room)
  intro length equals
  have four : 4 ≤ ((bytes record).drop start.val).length := by
    simp [bytes]
    omega
  rw [frame_length_header _ four, equals]
  simp [bytes, List.getElem_drop]

/-- Alignment is checked after decoding. Its Rust tag test covers exactly
the key-changing handshake bodies named by the specification. -/
theorem boundary_tag (message : Tls.Body) (kind : U8) (decoded : byte kind = message.msgType) :
    handshake.ends_record kind = ok (TlsEngine.boundaryMessage message) := by
  let tag := U8.ofNat message.msgType.toNat
    (by have := message.msgType.toBitVec.isLt; exact Nat.le_of_lt_succ this)
  have known : kind.val = message.msgType.toNat := by
    simpa only [byte_toNat] using congrArg UInt8.toNat decoded
  have eq : kind = tag := by
    have value : tag.val = message.msgType.toNat := rfl
    scalar_tac
  rw [eq]
  cases message <;> rfl

/-- A complete message already in the record is framed at its exact end.
The translated method leaves scratch untouched, including for messages
whose bodies the codec will reject. -/
theorem direct (rust : handshake.Reassembly) (record : Slice U8) (start : Usize)
    (empty : Held rust []) (count : Nat)
    (head : TlsEngine.frameLength ((bytes record).drop start.val) = some count)
    (complete : count ≤ ((bytes record).drop start.val).length) :
    ∃ end_, handshake.Reassembly.next rust record start = ok (.Ok (.Direct end_), rust) ∧
      end_.val = start.val + count ∧
      TlsEngine.Frame ((bytes record).drop start.val)
        (((bytes record).drop start.val).take count) ((bytes record).drop end_.val) := by
  have logicalLength : ((bytes record).drop start.val).length = record.val.length - start.val := by
    simp [bytes]
  have minHeader := (TlsEngine.frameLength_four head).1
  have inside : start.val + 4 ≤ record.val.length := by omega
  obtain ⟨target, measured, exactSize⟩ := ok_of_spec (wire_length record start inside)
  have countEq : target.val = count := Option.some.inj (exactSize.symm.trans head)
  obtain ⟨available, sub, availableEq⟩ :=
    ok_of_spec (Usize.sub_spec (x := Slice.len record) (y := start) (by scalar_tac))
  have availableVal : available.val = record.val.length - start.val := availableEq.1
  have endBound : start.val + target.val ≤ Usize.max := by scalar_tac
  obtain ⟨end_, added, endVal⟩ :=
    ok_of_spec (Usize.add_spec (x := start) (y := target) endBound)
  have off : start.val ≤ record.val.length := by omega
  have headerRoom : handshake.HEADER.val ≤ available.val := by
    simp [handshake.HEADER]
    omega
  have whole : target.val ≤ available.val := by omega
  have isEmpty : alloc.vec.Vec.len rust.buffer = 0#usize := by
    have h := congrArg List.length empty.1
    simp [Control.vecBytes] at h
    scalar_tac
  refine ⟨end_, ?_, by rw [endVal, countEq], ?_⟩
  · simp [handshake.Reassembly.next, off, sub, isEmpty, headerRoom, measured, whole, added]
  · have frame := TlsEngine.Frame.split head complete
    simpa [List.drop_drop, endVal, countEq, Nat.add_comm] using frame

private theorem append_octets (v : alloc.vec.Vec U8) (s : Slice U8)
    (room : v.length + s.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ next =>
      next.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  simp only [room, ↓reduceDIte]
  apply WP.spec_bind (List.clone_spec (l := s.val) (fun x _ => rfl))
  intro l hl
  simp [hl.1]

/-- A first fragment with a complete header measures that header once and
keeps only bytes present in this record. The retained bytes are a proper
prefix regardless of the original scratch capacity. -/
theorem first_partial (rust : handshake.Reassembly) (record : Slice U8) (start : Usize)
    (empty : Held rust []) (inside : start.val + 4 ≤ record.val.length)
    (count : Nat) (head : TlsEngine.frameLength ((bytes record).drop start.val) = some count)
    (short : ((bytes record).drop start.val).length < count) :
    ∃ next, handshake.Reassembly.next rust record start = ok (.Ok .Pending, next) ∧
      Held next ((bytes record).drop start.val) := by
  have off : start.val ≤ record.val.length := by omega
  have logicalLength : ((bytes record).drop start.val).length = record.val.length - start.val := by
    simp [bytes]
  obtain ⟨target, measured, exactSize⟩ := ok_of_spec (wire_length record start inside)
  have countEq : target.val = count := Option.some.inj (exactSize.symm.trans head)
  obtain ⟨available, sub, availableEq⟩ :=
    ok_of_spec (Usize.sub_spec (x := Slice.len record) (y := start) (by scalar_tac))
  have amount : available.val = record.val.length - start.val := availableEq.1
  have headerRoom : handshake.HEADER.val ≤ available.val := by simp [handshake.HEADER]; omega
  have incomplete : available.val < target.val := by omega
  have vacant : rust.buffer.val = [] := List.map_eq_nil_iff.mp empty.1
  have emptyLength : alloc.vec.Vec.len rust.buffer = 0#usize := by
    have h : rust.buffer.length = 0 := by simpa [alloc.vec.Vec.length] using congrArg List.length vacant
    scalar_tac
  obtain ⟨slice, read, selected, len⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨start⟩ record (by scalar_tac))
  have space : rust.buffer.length + slice.length ≤ Usize.max := by
    simp [alloc.vec.Vec.length, vacant]
  obtain ⟨new, appended, stored⟩ := ok_of_spec (append_octets rust.buffer slice space)
  refine ⟨⟨new, target⟩, ?_, ?_⟩
  · simp [handshake.Reassembly.next, off, sub, emptyLength, headerRoom, measured,
      Nat.not_le.mpr incomplete, Slice.index_SliceIndexRangeFromUsizeSliceInst, read, appended]
  · refine ⟨by simp [Control.vecBytes, stored, vacant, selected, bytes], ?_⟩
    have completeHeader : ¬ ((bytes record).drop start.val).length < 4 := by omega
    rw [ite_eq_right completeHeader]
    refine ⟨exactSize, ?_⟩
    change ((bytes record).drop start.val).length < target.val
    rwa [countEq]

private theorem keep_header (staged suffix : Tls.Bytes) (header : 4 ≤ staged.length) :
    TlsEngine.frameLength (staged ++ suffix) = TlsEngine.frameLength staged := by
  match staged, header with
  | _ :: _ :: _ :: _ :: _, _ => rfl

/-- Once the header is complete, the translated collector appends exactly
the needed range. A result is either the retained proper prefix or a
whole frame followed by the unconsumed record bytes. -/
theorem collect_body (rust : handshake.Reassembly) (record : Slice U8) (start : Usize)
    (inside : start.val ≤ record.val.length)
    (header : 4 ≤ rust.buffer.length)
    (leTarget : rust.buffer.length ≤ rust.target.val)
    (measured : TlsEngine.frameLength (Control.vecBytes rust.buffer) = some rust.target.val) :
    let staged := Control.vecBytes rust.buffer
    let input := (bytes record).drop start.val
    handshake.Reassembly.collect_body rust record start ⦃ out =>
      out.2.target = rust.target ∧
      match out.1 with
      | .Ok .Pending => Held out.2 (staged ++ input) ∧ TlsEngine.Incomplete (staged ++ input)
      | .Ok (.Assembled end_) =>
        start.val ≤ end_.val ∧ end_.val ≤ record.val.length ∧
        TlsEngine.Frame (staged ++ input) (Control.vecBytes out.2.buffer)
          ((bytes record).drop end_.val)
      | _ => False ⦄ := by
  dsimp only
  unfold handshake.Reassembly.collect_body
  step as ⟨wanted, wantedLength⟩
  step as ⟨available, availableLength⟩
  simp only [lift, bind_ok]
  let count := core.cmp.impls.OrdUsize.min wanted available
  have countVal : count.val = min wanted.val available.val := by simp [count]
  change (do
      let end_ ← start + count
      let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) record
        ⟨start, end_⟩
      let v ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 rust.buffer s
      if count < wanted then
        ok ((.Ok Fragment.Pending : core.result.Result Fragment handshake.Error), { rust with buffer := v })
      else
        ok ((.Ok (Fragment.Assembled end_) : core.result.Result Fragment handshake.Error),
          { rust with buffer := v })) ⦃ out =>
    out.2.target = rust.target ∧
      match out.1 with
      | .Ok .Pending => Held out.2 (Control.vecBytes rust.buffer ++ (bytes record).drop start.val) ∧
          TlsEngine.Incomplete (Control.vecBytes rust.buffer ++ (bytes record).drop start.val)
      | .Ok (.Assembled end_) => start.val ≤ end_.val ∧ end_.val ≤ record.val.length ∧
          TlsEngine.Frame (Control.vecBytes rust.buffer ++ (bytes record).drop start.val)
            (Control.vecBytes out.2.buffer) ((bytes record).drop end_.val)
      | _ => False ⦄
  have hMax : rust.target.val ≤ Usize.max := by scalar_tac
  step as ⟨end_, endVal⟩
  step as ⟨selected, selection, selectedLength⟩
  have bounded : rust.buffer.length + selected.length ≤ Usize.max := by scalar_tac
  step with append_octets rust.buffer selected bounded as ⟨v, appended⟩
  let staged := Control.vecBytes rust.buffer
  let input := (bytes record).drop start.val
  have stagedLength : staged.length = rust.buffer.length := by simp [staged, Control.vecBytes]
  have inputLength : input.length = available.val := by simp [input, bytes]; scalar_tac
  have want : wanted.val = rust.target.val - staged.length := by
    rw [stagedLength]
    exact wantedLength
  have position : end_.val = start.val + count.val := endVal
  have used : end_.val - start.val = count.val := by scalar_tac
  have stored : Control.vecBytes v = staged ++ input.take count.val := by
    simp [Control.vecBytes, appended, selection, List.slice, used, staged, input, bytes]
  have readLength : (Control.vecBytes v).length = staged.length + count.val := by
    rw [stored, List.length_append, List.length_take_of_le (by omega)]
  have newHeader : TlsEngine.frameLength (Control.vecBytes v) = some rust.target.val := by
    rw [stored, keep_header _ _ (by omega)]
    exact measured
  split
  · rename_i short
    apply (WP.spec_ok _).mpr
    have shortVal : count.val < wanted.val := (UScalar.lt_equiv _ _).mp short
    have tookAll : count.val = input.length := by omega
    have left : staged.length + input.length < rust.target.val := by omega
    have fullInput : Control.vecBytes v = staged ++ input := by
      rw [stored, tookAll, List.take_length]
    refine ⟨rfl, ⟨fullInput, ?_⟩, ?_⟩
    · have notShort : ¬ (staged ++ input).length < 4 := by simp [List.length_append]; omega
      rw [ite_eq_right notShort, ← fullInput]
      refine ⟨newHeader, ?_⟩
      rw [readLength, tookAll]
      exact left
    · intro n found
      rw [← fullInput, newHeader] at found
      cases found
      simpa only [List.length_append] using left
  · rename_i done
    apply (WP.spec_ok _).mpr
    have maxed : wanted.val ≤ count.val :=
      Nat.le_of_not_gt (fun less => done ((UScalar.lt_equiv _ _).mpr less))
    have correctLength : (Control.vecBytes v).length = rust.target.val := by omega
    have stop : end_.val ≤ record.val.length := by scalar_tac
    refine ⟨rfl, by omega, stop, ?_, by rw [correctLength]; exact newHeader⟩
    rw [stored, List.append_assoc]
    have remainder : (bytes record).drop end_.val = input.drop count.val := by
      simp only [input, List.drop_drop, position]
    rw [remainder, List.take_append_drop]

def Frames (rust : handshake.Reassembly) (staged : Tls.Bytes) (record : Slice U8)
    (start : Usize) (out : core.result.Result Fragment handshake.Error × handshake.Reassembly) : Prop :=
  let input := (bytes record).drop start.val
  let whole := staged ++ input
  match out.1 with
  | .Ok .Pending => Held out.2 whole ∧ TlsEngine.Incomplete whole
  | .Ok (.Assembled end_) =>
    start.val ≤ end_.val ∧ end_.val ≤ record.val.length ∧
    TlsEngine.Frame whole (Control.vecBytes out.2.buffer) ((bytes record).drop end_.val)
  | .Ok (.Direct end_) =>
    out.2 = rust ∧ staged = [] ∧ start.val ≤ end_.val ∧ end_.val ≤ record.val.length ∧
    TlsEngine.Frame whole (input.take (end_.val - start.val)) ((bytes record).drop end_.val)
  | .Err _ => False

private theorem collect_body_frames (rust : handshake.Reassembly) (record : Slice U8) (start : Usize)
    (inside : start.val ≤ record.val.length)
    (header : 4 ≤ rust.buffer.length) (leTarget : rust.buffer.length ≤ rust.target.val)
    (measured : TlsEngine.frameLength (Control.vecBytes rust.buffer) = some rust.target.val) :
    handshake.Reassembly.collect_body rust record start
      ⦃ out => Frames rust (Control.vecBytes rust.buffer) record start out ⦄ := by
  apply WP.spec_mono (collect_body rust record start inside header leTarget measured)
  rintro ⟨out, next⟩ proof
  cases out with
  | Err _ => exact proof.2
  | Ok f =>
    cases f with
    | Pending => exact proof.2
    | Assembled _ => exact proof.2
    | Direct _ => exact proof.2.elim

private theorem short_incomplete (staged : Tls.Bytes) (short : staged.length < 4) :
    TlsEngine.Incomplete staged := by
  intro n found
  match staged, short with
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => simp [TlsEngine.frameLength] at found

private theorem prefix_byte (rust : handshake.Reassembly) (record : Slice U8) (offset : Usize)
    (inside : offset.val < (Control.vecBytes rust.buffer ++ bytes record).length) :
    handshake.Reassembly.prefix_byte rust record offset ⦃ value =>
      value.val = (Control.vecBytes rust.buffer ++ bytes record)[offset.val].toNat ∧ value.val < 256 ⦄ := by
  have held : (Control.vecBytes rust.buffer).length = rust.buffer.length := by simp [Control.vecBytes]
  have incoming : (bytes record).length = record.length := by simp [bytes, Slice.length]
  unfold handshake.Reassembly.prefix_byte
  dsimp only
  split
  · next before =>
    have bound : offset.val < rust.buffer.length := before
    simp only [alloc.vec.Vec.index_slice_index]
    step with alloc.vec.Vec.index_usize_spec as ⟨value, exactByte⟩
    have cast := UScalar.cast_inBounds_spec .Usize value (by scalar_tac)
    obtain ⟨wide, ran, val⟩ := ok_of_spec cast
    have width : UScalar.cast .Usize value = wide := by simpa only [lift, Result.ok.injEq] using ran
    simp only [width]
    have stored : offset.val < (Control.vecBytes rust.buffer).length := by omega
    rw [List.getElem_append_left stored]
    simp [Control.vecBytes, byte_toNat, exactByte, val]
    scalar_tac
  · next past =>
    have fromRecord : rust.buffer.length ≤ offset.val := Nat.le_of_not_gt past
    step as ⟨start, position⟩
    step as ⟨value, exactByte⟩
    have cast := UScalar.cast_inBounds_spec .Usize value (by scalar_tac)
    obtain ⟨wide, ran, val⟩ := ok_of_spec cast
    have width : UScalar.cast .Usize value = wide := by simpa only [lift, Result.ok.injEq] using ran
    simp only [width]
    have beyond : (Control.vecBytes rust.buffer).length ≤ offset.val := by omega
    rw [List.getElem_append_right beyond]
    simp [bytes, byte_toNat, exactByte, val, held, position]
    scalar_tac

/-- Header lookahead classifies a proper prefix using the bytes already
held and at most three octets of the incoming record. -/
theorem incomplete (rust : handshake.Reassembly) (staged : Tls.Bytes) (record : Slice U8)
    (held : Held rust staged) :
    handshake.Reassembly.incomplete rust record ⦃ result =>
      result = true ↔ TlsEngine.Incomplete (staged ++ bytes record) ⦄ := by
  have heldBytes := held.1
  have heldSize : staged.length = rust.buffer.length := by rw [← heldBytes]; simp [Control.vecBytes]
  have received : (bytes record).length = record.length := by simp [bytes, Slice.length]
  have frameSize : (staged ++ bytes record).length = rust.buffer.length + record.length := by
    simp [heldSize, received]
  unfold handshake.Reassembly.incomplete
  simp only [handshake.HEADER]
  split
  · next header =>
    have headerSize : 4 ≤ staged.length := by scalar_tac
    obtain ⟨width, shorter⟩ := (ite_eq_right (Nat.not_lt.mpr headerSize)) ▸ held.2
    have measured := (keep_header staged (bytes record) headerSize).trans width
    step as ⟨remaining, length⟩
    simp only [decide_eq_true_eq, UScalar.lt_equiv, TlsEngine.Incomplete, measured,
      Option.some.injEq, forall_eq', frameSize]
    scalar_tac
  · next header =>
    have shortHeld : rust.buffer.length < 4 := by scalar_tac
    step as ⟨need, count⟩
    split
    · next short =>
      exact (WP.spec_ok _).mpr (by simp [short_incomplete _ (by scalar_tac : (staged ++ bytes record).length < 4)])
    · next enough =>
      have whole : 4 ≤ (staged ++ bytes record).length := by scalar_tac
      have whole' : 4 ≤ (Control.vecBytes rust.buffer ++ bytes record).length := by rwa [heldBytes]
      step with prefix_byte as ⟨high, exactHigh, boundedHigh⟩
      step with prefix_byte as ⟨middle, exactMiddle, boundedMiddle⟩
      step with prefix_byte as ⟨low, exactLow, boundedLow⟩
      step*
      have measured := frame_length_header (staged ++ bytes record) whole
      have demand : TlsEngine.Incomplete (staged ++ bytes record) ↔
          (staged ++ bytes record).length < 4 + high.val * 65536 + middle.val * 256 + low.val := by
        simp [TlsEngine.Incomplete, measured, exactHigh, exactMiddle, exactLow, heldBytes]
      simp only [decide_eq_true_eq, UScalar.lt_equiv, demand, frameSize]
      scalar_tac

private theorem collect (rust : handshake.Reassembly) (record : Slice U8) (start : Usize)
    (inside : start.val ≤ record.val.length) (held : Held rust staged) :
    handshake.Reassembly.collect rust record start ⦃ out => Frames rust staged record start out ⦄ := by
  have heldLength : staged.length = rust.buffer.length := by
    rw [← held.1]
    simp [Control.vecBytes]
  unfold handshake.Reassembly.collect
  dsimp only
  split
  · rename_i short
    have shortVal : rust.buffer.length < 4 := by simpa [handshake.HEADER] using short
    have oldTarget : rust.target.val = 0 := by
      simpa only [heldLength, shortVal, ite_true] using held.2
    step as ⟨wanted, hwant⟩
    step as ⟨available, havail⟩
    simp only [lift, bind_ok]
    let count := core.cmp.impls.OrdUsize.min wanted available
    have countVal : count.val = min wanted.val available.val := by simp [count]
    have want : wanted.val = 4 - rust.buffer.length := by simpa [handshake.HEADER] using hwant
    have availableVal : available.val = record.val.length - start.val := havail
    step as ⟨end_, endVal⟩
    step as ⟨selected, selection, selectedLength⟩
    have bound : rust.buffer.length + selected.length ≤ Usize.max := by scalar_tac
    step with append_octets rust.buffer selected bound as ⟨v, appended⟩
    let input := (bytes record).drop start.val
    have inputLen : input.length = available.val := by simp [input, bytes, availableVal]
    have endAt : end_.val = start.val + count.val := endVal
    have used : end_.val - start.val = count.val := by
      rw [endAt]
      omega
    have stop : end_.val ≤ record.val.length := by omega
    have stored : Control.vecBytes v = staged ++ input.take count.val := by
      rw [← held.1]
      simp [Control.vecBytes, appended, selection, List.slice, used, input, bytes]
    have buffered : v.length = staged.length + count.val := by
      have size := congrArg List.length stored
      simp only [Control.vecBytes, List.length_map, List.length_append,
        List.length_take_of_le (show count.val ≤ input.length by omega)] at size
      exact size
    split
    · rename_i shortHeader
      apply (WP.spec_ok _).mpr
      have shortLen : v.length < 4 := by simpa [handshake.HEADER] using shortHeader
      have tookAll : count.val = input.length := by omega
      have totalShort : (staged ++ input).length < 4 := by
        simp only [List.length_append]
        omega
      have all : Control.vecBytes v = staged ++ input := by rw [stored, tookAll, List.take_length]
      refine ⟨⟨all, ?_⟩, short_incomplete _ totalShort⟩
      change (if (staged ++ input).length < 4 then rust.target.val = 0 else _)
      rw [ite_eq_left totalShort]
      exact oldTarget
    · rename_i header
      have fullHeader : v.length = 4 := by
        have lower : 4 ≤ v.length := by simpa [handshake.HEADER] using header
        omega
      have enough : (0#usize : Usize).val + 4 ≤ (alloc.vec.Vec.deref v).val.length := by
        simp only [alloc.vec.Vec.deref, Slice.from_val]
        exact Nat.le_of_eq fullHeader.symm
      step with wire_length (alloc.vec.Vec.deref v) 0#usize enough as ⟨target, exactSize⟩
      have measured : TlsEngine.frameLength (Control.vecBytes v) = some target.val := by
        simpa [bytes, alloc.vec.Vec.deref, Control.vecBytes] using exactSize
      have leTarget : v.length ≤ target.val := fullHeader ▸ (TlsEngine.frameLength_four measured).1
      have remainder : (bytes record).drop end_.val = input.drop count.val := by
        simp only [input, List.drop_drop, endAt]
      have whole : Control.vecBytes v ++ (bytes record).drop end_.val = staged ++ input := by
        rw [stored, remainder, List.append_assoc, List.take_append_drop]
      apply WP.spec_mono (collect_body ⟨v, target⟩ record end_ stop
        (Nat.le_of_eq fullHeader.symm) leTarget measured)
      rintro ⟨out, next⟩ proof
      cases out with
      | Err _ => exact proof.2
      | Ok fragment =>
        cases fragment with
        | Direct _ => exact proof.2.elim
        | Pending =>
          have retained := proof.2
          rw [whole] at retained
          exact retained
        | Assembled endOf =>
          obtain ⟨lower, upper, frame⟩ := proof.2
          rw [whole] at frame
          exact ⟨by omega, upper, frame⟩
  · rename_i full
    have four : 4 ≤ rust.buffer.length := by simpa [handshake.HEADER] using full
    have related : TlsEngine.frameLength staged = some rust.target.val ∧
        staged.length < rust.target.val := by
      have h : ¬ staged.length < 4 := by omega
      simpa only [h, ↓reduceIte] using held.2
    rw [← held.1]
    exact collect_body_frames rust record start inside four
      (by omega) (by rw [held.1]; exact related.1)

/-- Every in-range record offset and related staging state returns a
specification frame or the exact incomplete prefix. A complete frame in
the input range keeps scratch unchanged. -/
theorem next (rust : handshake.Reassembly) (record : Slice U8) (start : Usize)
    (inside : start.val ≤ record.val.length) (held : Held rust staged) :
    handshake.Reassembly.next rust record start ⦃ out => Frames rust staged record start out ⦄ := by
  have heldLength : staged.length = rust.buffer.length := by
    rw [← held.1]
    simp [Control.vecBytes]
  obtain ⟨available, sub, amount⟩ :=
    ok_of_spec (Usize.sub_spec (x := Slice.len record) (y := start) (by scalar_tac))
  have availableVal : available.val = record.val.length - start.val := amount.1
  have logicalLength : ((bytes record).drop start.val).length = available.val := by
    simp [bytes, availableVal]
  by_cases empty : staged = []
  · subst staged
    have noBytes : alloc.vec.Vec.len rust.buffer = 0#usize := by simp at heldLength; scalar_tac
    by_cases haveHeader : 4 ≤ available.val
    · have headRoom : 4 ≤ ((bytes record).drop start.val).length := by omega
      obtain ⟨target, _, measure⟩ := ok_of_spec (wire_length record start (by omega))
      by_cases whole : target.val ≤ ((bytes record).drop start.val).length
      · obtain ⟨end_, read, pos, frame⟩ := direct rust record start held target.val measure whole
        rw [read]
        apply (WP.spec_ok _).mpr
        refine ⟨rfl, rfl, by omega, by omega, ?_⟩
        simpa only [List.nil_append, pos, Nat.add_sub_cancel_left] using frame
      · obtain ⟨after, read, kept⟩ :=
          first_partial rust record start held (by omega) target.val measure (by omega)
        rw [read]
        apply (WP.spec_ok _).mpr
        refine ⟨kept, ?_⟩
        intro n found
        change TlsEngine.frameLength ((bytes record).drop start.val) = some n at found
        rw [measure] at found
        cases found
        simpa only [List.nil_append] using Nat.lt_of_not_ge whole
    · have small : available.val < handshake.HEADER.val := by simp [handshake.HEADER]; omega
      simpa [handshake.Reassembly.next, Nat.not_lt.mpr inside, sub, noBytes, Nat.not_le.mpr small] using
        collect rust record start inside held
  · have noZero : alloc.vec.Vec.len rust.buffer ≠ 0#usize := by
      have len : 0 < rust.buffer.length := by
        rw [← heldLength]
        exact List.length_pos_iff.mpr empty
      scalar_tac
    have notReady : alloc.vec.Vec.len rust.buffer ≠ rust.target := by
      intro same
      have hv := congrArg UScalar.val same
      have lenEq : rust.buffer.length = rust.target.val := hv
      by_cases short : staged.length < 4
      · have zero := (ite_eq_left short) ▸ held.2
        exact empty (List.length_eq_zero_iff.mp (by omega))
      · have below := ((ite_eq_right short) ▸ held.2).2
        omega
    simpa [handshake.Reassembly.next, Nat.not_lt.mpr inside, sub, noZero, notReady] using
      collect rust record start inside held

private def malformedHello : Slice U8 :=
  Slice.from [2#u8, 0#u8, 0#u8, 1#u8, 7#u8, 8#u8] (by scalar_tac)

/-- The translated framer supplies a structurally short ServerHello body
to the decoder even when another byte follows it in the same record. -/
theorem direct_witness :
    ∃ rust end_,
      handshake.Reassembly.new (alloc.vec.Vec.new U8) = ok rust ∧
      handshake.Reassembly.next rust malformedHello 0#usize = ok (.Ok (.Direct end_), rust) ∧
      end_.val = 5 ∧ TlsEngine.Frame (bytes malformedHello) [2, 0, 0, 1, 7] [8] := by
  obtain ⟨rust, built, empty⟩ := ok_of_spec (starts (alloc.vec.Vec.new U8))
  obtain ⟨end_, framed, pos, related⟩ := direct rust malformedHello 0#usize empty 5
    (by decide +kernel) (by decide +kernel)
  have endVal : end_.val = 5 := by simpa using pos
  refine ⟨rust, end_, built, framed, endVal, ?_⟩
  rw [endVal] at related
  exact related

private def headerPrefix : Slice U8 := Slice.from [11#u8, 0#u8] (by scalar_tac)

private def completion : Slice U8 := Slice.from [0#u8, 1#u8, 7#u8, 8#u8] (by scalar_tac)

private theorem split_frames (initial : handshake.Reassembly) (empty : Held initial [])
    (headPart tailPart : Slice U8) (shortHeader : (bytes headPart).length < 4)
    (hasPrefix : bytes headPart ≠ []) (n : Nat)
    (measured : TlsEngine.frameLength (bytes headPart ++ bytes tailPart) = some n)
    (enough : n ≤ (bytes headPart ++ bytes tailPart).length) :
    ∃ (staging assembled : handshake.Reassembly) (end_ : Usize),
      handshake.Reassembly.next initial headPart 0#usize = ok (.Ok .Pending, staging) ∧
      Held staging (bytes headPart) ∧
      handshake.Reassembly.next staging tailPart 0#usize = ok (.Ok (.Assembled end_), assembled) ∧
      Control.vecBytes assembled.buffer = (bytes headPart ++ bytes tailPart).take n ∧
      end_.val + (bytes headPart).length = n := by
  obtain ⟨⟨status, staging⟩, first, proof⟩ :=
    ok_of_spec (next initial headPart 0#usize (by scalar_tac) empty)
  have tooShort (frame tail : Tls.Bytes) (framed : TlsEngine.Frame (bytes headPart) frame tail) :
      False := by
    have := (TlsEngine.Frame.four framed).2
    omega
  have firstRun : handshake.Reassembly.next initial headPart 0#usize =
      ok (.Ok .Pending, staging) ∧ Held staging (bytes headPart) := by
    cases status with
    | Err _ => exact proof.elim
    | Ok fragment =>
      cases fragment with
      | Direct _ => exact (tooShort _ _ proof.2.2.2.2).elim
      | Assembled _ => exact (tooShort _ _ proof.2.2).elim
      | Pending => exact ⟨first, proof.1⟩
  obtain ⟨⟨status, assembled⟩, second, proof⟩ :=
    ok_of_spec (next staging tailPart 0#usize (by scalar_tac) firstRun.2)
  cases status with
  | Err _ => exact proof.elim
  | Ok fragment =>
    cases fragment with
    | Direct _ => exact (hasPrefix proof.2.1).elim
    | Pending =>
      have short : (bytes headPart ++ bytes tailPart).length < n := proof.2 n measured
      omega
    | Assembled end_ =>
      have framed : TlsEngine.Frame (bytes headPart ++ bytes tailPart)
          (Control.vecBytes assembled.buffer) ((bytes tailPart).drop end_.val) := proof.2.2
      obtain ⟨joined, frameMeasure⟩ := framed
      have cover := keep_header (Control.vecBytes assembled.buffer) ((bytes tailPart).drop end_.val)
        (TlsEngine.frameLength_four frameMeasure).1
      rw [← joined, measured, frameMeasure] at cover
      have size := Option.some.inj cover
      have endBound : end_.val ≤ (bytes tailPart).length := by simpa [bytes] using proof.2.1
      have lengths := congrArg List.length joined
      simp only [List.length_append, List.length_drop] at lengths
      have extracted := congrArg (List.take n) joined
      have fits : n ≤ (Control.vecBytes assembled.buffer).length := Nat.le_of_eq size
      rw [List.take_append_of_le_length fits, size, List.take_length, ← size] at extracted
      exact ⟨staging, assembled, end_, firstRun.1, firstRun.2, second, extracted.symm, by omega⟩

/-- Pass a partial header, then the remaining header and body bytes through
the translated framer. The final byte stays outside the assembled frame. -/
theorem split_header_witness :
    ∃ (initial staging assembled : handshake.Reassembly) (end_ : Usize),
      handshake.Reassembly.new (alloc.vec.Vec.new U8) = ok initial ∧
      handshake.Reassembly.next initial headerPrefix 0#usize = ok (.Ok .Pending, staging) ∧
      handshake.Reassembly.next staging completion 0#usize = ok (.Ok (.Assembled end_), assembled) ∧
      Control.vecBytes assembled.buffer = [11, 0, 0, 1, 7] ∧ end_.val = 3 := by
  obtain ⟨initial, created, empty⟩ := ok_of_spec (starts (alloc.vec.Vec.new U8))
  obtain ⟨staging, assembled, end_, first, _, second, contents, position⟩ :=
    split_frames initial empty headerPrefix completion (by decide +kernel) (by decide +kernel)
      5 (by decide +kernel) (by decide +kernel)
  have width : (bytes headerPrefix).length = 2 := by decide +kernel
  exact ⟨initial, staging, assembled, end_, created, first, second, contents, by omega⟩

def Epoch.spec : handshake.Epoch → TlsEngine.Epoch
  | .Plaintext => .plaintext
  | .Early => .early
  | .Handshake => .handshake
  | .Application tag => .application tag

theorem epoch_agrees (a b : handshake.Epoch) :
    handshake.Epoch.same a b = ok (decide (Epoch.spec a = Epoch.spec b)) := by
  cases a <;> cases b <;> simp [handshake.Epoch.same, Epoch.spec]

/-- A continuation may use the current epoch exactly when the receiver has
no pending prefix or that prefix was buffered under the same epoch. -/
theorem accepts_epoch (rx : handshake.Receiver) (staged : Tls.Bytes)
    (held : Held rx.fragments staged) (epoch : handshake.Epoch) :
    handshake.Receiver.accepts_epoch rx epoch =
      ok (decide (staged = [] ∨ Epoch.spec rx.epoch = Epoch.spec epoch)) := by
  obtain ⟨visible, value⟩ := pending rx.fragments held
  have empty : (alloc.vec.Vec.deref rx.fragments.buffer).val = [] ↔ staged = [] := by
    rw [← value]
    exact List.map_eq_nil_iff.symm
  by_cases stagedEmpty : staged = [] <;>
    simp [handshake.Receiver.accepts_epoch, handshake.Receiver.pending, visible,
      core.slice.Slice.is_empty, Slice.length, empty, stagedEmpty, epoch_agrees]

private theorem incomplete_excludes_frame {whole frame rest : Tls.Bytes}
    (incomplete : TlsEngine.Incomplete whole) (split : TlsEngine.Frame whole frame rest) : False := by
  have header : 4 ≤ frame.length := by
    by_contra! short
    exact (Nat.lt_irrefl _ (short_incomplete frame short _ split.2))
  have measure : TlsEngine.frameLength whole = some frame.length :=
    split.1 ▸ (keep_header frame rest header).trans split.2
  have impossible := incomplete _ measure
  rw [split.1, List.length_append] at impossible
  omega

/-- The translated receiver retains a prefix exactly when no complete
message is available and the key epoch permits continuation. A declined
prefix leaves both the epoch and the buffer unchanged. -/
theorem retain_pending (rx : handshake.Receiver) (staged : Tls.Bytes) (record : Slice U8)
    (epoch : handshake.Epoch) (held : Held rx.fragments staged) :
    handshake.Receiver.retain_pending rx record epoch ⦃ out =>
      (out.1 = true ↔ (staged = [] ∨ Epoch.spec rx.epoch = Epoch.spec epoch) ∧
        TlsEngine.Incomplete (staged ++ bytes record)) ∧
      if out.1 then Held out.2.fragments (staged ++ bytes record) ∧ out.2.epoch = epoch
      else out.2 = rx ⦄ := by
  obtain ⟨checked, ran, classification⟩ := ok_of_spec (incomplete rx.fragments staged record held)
  have accepts : checked = true → ∃ after,
      handshake.Reassembly.next rx.fragments record 0#usize = ok (.Ok .Pending, after) ∧
      Held after (staged ++ bytes record) := by
    intro ready
    obtain ⟨⟨out, next⟩, ranNext, frames⟩ := ok_of_spec (next rx.fragments record 0#usize (by scalar_tac) held)
    cases out with
    | Err _ => exact frames.elim
    | Ok frame =>
      cases frame with
      | Pending => exact ⟨next, ranNext, by simpa [Frames] using frames.1⟩
      | Assembled _ => exact (incomplete_excludes_frame (classification.mp ready) (by simpa using frames.2.2)).elim
      | Direct _ => exact (incomplete_excludes_frame (classification.mp ready) (by simpa using frames.2.2.2.2)).elim
  have emptyBuffer : (alloc.vec.Vec.deref rx.fragments.buffer).val = [] ↔ staged = [] := by
    rw [← (pending rx.fragments held).2]
    exact List.map_eq_nil_iff.symm
  simp only [handshake.Receiver.retain_pending, handshake.Receiver.pending, (pending rx.fragments held).1,
    bind_ok, core.slice.Slice.is_empty, Slice.length, List.length_eq_zero_iff, emptyBuffer, decide_eq_true_eq,
    ran, epoch_agrees]
  by_cases allowed : staged = [] ∨ Epoch.spec rx.epoch = Epoch.spec epoch
  · cases checked with
    | false =>
      have complete : ¬ TlsEngine.Incomplete (staged ++ bytes record) := fun h => Bool.noConfusion (classification.mpr h)
      by_cases empty : staged = []
      · subst staged
        simp only [List.nil_append] at complete
        simp [complete]
      · simp [empty, allowed.resolve_left empty, complete]
    | true =>
      obtain ⟨after, buffered, preserved⟩ := accepts rfl
      have proper := classification.mp rfl
      by_cases empty : staged = []
      · subst staged
        simp only [List.nil_append] at preserved proper
        simp [buffered, preserved, proper]
      · simp [empty, allowed.resolve_left empty, buffered, preserved, proper]
  · have occupied : staged ≠ [] := fun h => allowed (.inl h)
    have changed : Epoch.spec rx.epoch ≠ Epoch.spec epoch := fun h => allowed (.inr h)
    simp [occupied, changed]

/-- A nonempty continuation under a different read key is rejected before
the framer sees or copies any of the new record's octets. -/
theorem epoch_rejects (rx : handshake.Receiver) (record : Slice U8) (start : Usize)
    (staged : Tls.Bytes) (held : Held rx.fragments staged) (nonempty : staged ≠ [])
    (epoch : handshake.Epoch) (different : Epoch.spec rx.epoch ≠ Epoch.spec epoch) :
    handshake.Receiver.next_message rx record start epoch =
      ok (.Ok (.Alert 10#u8), rx) := by
  obtain ⟨visible, value⟩ := pending rx.fragments held
  have notEmpty : (alloc.vec.Vec.deref rx.fragments.buffer).val ≠ [] := by
    intro empty
    apply nonempty
    rw [← value]
    simp [bytes, empty]
  simp [handshake.Receiver.next_message, handshake.Receiver.pending, visible,
    core.slice.Slice.is_empty, notEmpty, epoch_agrees, different]

/-- A complete frame takes exactly the staged prefix and this record's
octets through the stopping position. -/
def splitMessage (record : Slice U8) (start stop : Usize) (staged : Tls.Bytes)
    (frame : Slice U8) : Prop :=
  start.val ≤ stop.val ∧ stop.val ≤ record.length ∧
    TlsEngine.Frame (staged ++ (bytes record).drop start.val) (bytes frame) ((bytes record).drop stop.val)

/-- The receiver's same-epoch result and the exact slice used for decoding. -/
def Checked (rx : handshake.Receiver) (staged : Tls.Bytes) (record : Slice U8)
    (start : Usize) (epoch : handshake.Epoch)
    (out : core.result.Result MessageFragment handshake.Error × handshake.Receiver) : Prop :=
  match out.1 with
  | .Ok .Pending =>
    let whole := staged ++ (bytes record).drop start.val
    Held out.2.fragments whole ∧ TlsEngine.Incomplete whole ∧ out.2.epoch = epoch
  | .Ok (.Direct stop body) =>
    out.2 = rx ∧ staged = [] ∧ ∃ frame,
      frame.val = record.val.slice start.val stop.val ∧ splitMessage record start stop staged frame ∧
      decode_aligned frame (decide (stop = record.len)) = ok (.Ok body)
  | .Ok (.Assembled stop body) =>
    out.2.epoch = rx.epoch ∧ ∃ frame,
      frame = alloc.vec.Vec.deref out.2.fragments.buffer ∧ splitMessage record start stop staged frame ∧
      decode_aligned frame (decide (stop = record.len)) = ok (.Ok body)
  | .Ok (.Alert code) =>
    out.2.epoch = rx.epoch ∧ ∃ frame stop,
      splitMessage record start stop staged frame ∧
      decode_aligned frame (decide (stop = record.len)) = ok (.Err code)
  | .Err _ => False

/-- The public receiver gives the exact prefix or complete frame to the
handshake transition. Direct bodies refer to the original record; assembled
bodies refer to retained storage. Any alert on this same-epoch path is the
actual decoder's verdict on the complete frame. Decoder totality on those
frames is a separate premise. -/
theorem next_message (rx : handshake.Receiver) (staged : Tls.Bytes)
    (record : Slice U8) (start : Usize) (epoch : handshake.Epoch)
    (inside : start.val ≤ record.val.length) (held : Held rx.fragments staged)
    (same : staged = [] ∨ Epoch.spec rx.epoch = Epoch.spec epoch)
    (total : ∀ frame stop, splitMessage record start stop staged frame →
      ∃ verdict, decode_aligned frame (decide (stop = record.len)) = ok verdict) :
    handshake.Receiver.next_message rx record start epoch
      ⦃ out => Checked rx staged record start epoch out ⦄ := by
  obtain ⟨visible, view⟩ := pending rx.fragments held
  have empty : (alloc.vec.Vec.deref rx.fragments.buffer).val = [] ↔ staged = [] := by
    rw [← view, bytes, List.map_eq_nil_iff]
  have ready : handshake.Receiver.next_message rx record start epoch =
      handshake.Receiver.frame_message rx record start epoch := by
    by_cases h : staged = []
    · simp [handshake.Receiver.next_message, handshake.Receiver.pending, visible,
        core.slice.Slice.is_empty, empty.mpr h]
    · simp [handshake.Receiver.next_message, handshake.Receiver.pending, visible,
        core.slice.Slice.is_empty, epoch_agrees, same.resolve_left h]
  rw [ready]
  obtain ⟨⟨out, saved⟩, framed, spec⟩ := ok_of_spec (next rx.fragments record start inside held)
  cases out with
  | Err e => exact spec.elim
  | Ok fragment =>
    cases fragment with
    | Pending =>
      have ran : handshake.Receiver.frame_message rx record start epoch =
          ok (.Ok .Pending, ⟨saved, epoch⟩) := by
        simp [handshake.Receiver.frame_message, framed]
      rw [ran]
      exact (WP.spec_ok _).mpr ⟨spec.1, spec.2, rfl⟩
    | Direct stop =>
      obtain ⟨unchanged, none, lower, upper, chosen⟩ := spec
      let frame := Slice.from (record.val.slice start.val stop.val) (by scalar_tac)
      have index : core.slice.index.SliceIndexRangeUsizeSlice.index ⟨start, stop⟩ record = ok frame := by
        have fits : start ≤ stop ∧ stop.val ≤ record.length := ⟨by scalar_tac, upper⟩
        simp [core.slice.index.SliceIndexRangeUsizeSlice.index, fits, frame]
      have divided : splitMessage record start stop staged frame := by
        refine ⟨lower, upper, ?_⟩
        simpa [frame, bytes, List.slice, List.map_take, List.map_drop] using chosen
      obtain ⟨verdict, verified⟩ := total frame stop divided
      cases verdict with
      | Ok body =>
        have ran : handshake.Receiver.frame_message rx record start epoch =
            ok (.Ok (.Direct stop body), { rx with fragments := saved }) := by
          simp [handshake.Receiver.frame_message, framed, Slice.index_SliceIndexRangeUsizeSliceInst,
            index, verified]
        rw [ran]
        exact (WP.spec_ok _).mpr ⟨by cases rx; simp_all, none, frame, by simp [frame], divided, verified⟩
      | Err code =>
        have ran : handshake.Receiver.frame_message rx record start epoch =
            ok (.Ok (.Alert code), { rx with fragments := saved }) := by
          simp [handshake.Receiver.frame_message, framed, Slice.index_SliceIndexRangeUsizeSliceInst,
            index, verified]
        rw [ran]
        exact (WP.spec_ok _).mpr ⟨rfl, frame, stop, divided, verified⟩
    | Assembled stop =>
      obtain ⟨lower, upper, chosen⟩ := spec
      let frame := alloc.vec.Vec.deref saved.buffer
      have divided : splitMessage record start stop staged frame := by
        exact ⟨lower, upper, by simpa [frame, bytes, alloc.vec.Vec.deref, Control.vecBytes] using chosen⟩
      obtain ⟨verdict, verified⟩ := total frame stop divided
      cases verdict with
      | Ok body =>
        have ran : handshake.Receiver.frame_message rx record start epoch =
            ok (.Ok (.Assembled stop body), { rx with fragments := saved }) := by
          simp [handshake.Receiver.frame_message, framed, handshake.Receiver.pending,
            handshake.Reassembly.pending, show alloc.vec.Vec.deref saved.buffer = frame from rfl, verified]
        rw [ran]
        exact (WP.spec_ok _).mpr ⟨rfl, frame, rfl, divided, verified⟩
      | Err code =>
        have ran : handshake.Receiver.frame_message rx record start epoch =
            ok (.Ok (.Alert code), { rx with fragments := saved }) := by
          simp [handshake.Receiver.frame_message, framed, handshake.Receiver.pending,
            handshake.Reassembly.pending, show alloc.vec.Vec.deref saved.buffer = frame from rfl, verified]
        rw [ran]
        exact (WP.spec_ok _).mpr ⟨rfl, frame, stop, divided, verified⟩

#print axioms next_message

private def receiveSlice (l : List U8) (fits : l.length ≤ Usize.max) : Slice U8 := Slice.from l fits

private def recv : Result handshake.Receiver :=
  handshake.Receiver.new (alloc.vec.Vec.new U8)

private theorem recv_starts : ∃ rx, recv = ok rx ∧ Held rx.fragments [] := by
  obtain ⟨fragments, ran, held⟩ := ok_of_spec (starts (alloc.vec.Vec.new U8))
  exact ⟨⟨fragments, .Plaintext⟩, by simp [recv, handshake.Receiver.new, ran], held⟩

/-- A split Certificate header and its declared body length are retained
under one epoch. Presenting the final body octet preserves that prefix
for the complete-message path. -/
theorem retain_pending_witness :
    let width := receiveSlice [0#u8, 1#u8] (by scalar_tac)
    let body := receiveSlice [7#u8] (by scalar_tac)
    ∃ first second third : handshake.Receiver, recv = ok first ∧
      handshake.Receiver.retain_pending first headerPrefix .Handshake = ok (true, second) ∧
      handshake.Receiver.retain_pending second width .Handshake = ok (true, third) ∧
      Held third.fragments [11, 0, 0, 1] ∧
      handshake.Receiver.retain_pending third body .Handshake = ok (false, third) := by
  dsimp only
  let width := receiveSlice [0#u8, 1#u8] (by scalar_tac)
  let body := receiveSlice [7#u8] (by scalar_tac)
  have firstPrefix : TlsEngine.Incomplete ([] ++ bytes headerPrefix) := short_incomplete _ (by decide)
  have bodyPrefix : TlsEngine.Incomplete (bytes headerPrefix ++ bytes width) := by
    intro size measured
    change some 5 = some size at measured
    cases measured
    decide
  obtain ⟨first, built, starts⟩ := recv_starts
  obtain ⟨⟨taken, second⟩, firstCall, takes, secondHeld⟩ :=
    ok_of_spec (retain_pending first [] headerPrefix .Handshake starts)
  have takenEq : taken = true := takes.mpr ⟨.inl rfl, firstPrefix⟩
  subst taken
  obtain ⟨⟨taken, third⟩, secondCall, takes, thirdHeld⟩ :=
    ok_of_spec (retain_pending second (bytes headerPrefix) width .Handshake secondHeld.1)
  have takenEq : taken = true := takes.mpr ⟨.inr (congrArg Epoch.spec secondHeld.2), bodyPrefix⟩
  subst taken
  obtain ⟨⟨taken, last⟩, thirdCall, takes, stays⟩ :=
    ok_of_spec (retain_pending third (bytes headerPrefix ++ bytes width) body .Handshake thirdHeld.1)
  cases taken with
  | false => exact ⟨first, second, third, built, firstCall, secondCall, thirdHeld.1, by simpa using stays ▸ thirdCall⟩
  | true =>
    have wrong := (takes.mp rfl).2 5 (by decide)
    exact (Nat.lt_irrefl 5 wrong).elim

#print axioms retain_pending
#print axioms retain_pending_witness

/-- For any complete frame, report syntax errors before making the
record-boundary decision for a decoded body. -/
theorem alignment_after_body_decode (frame : Slice U8) (kind : U8) (aligned required : Bool)
    (hasHeader : handshake.HEADER.val ≤ frame.length)
    (tag : frame.val[0]? = some kind)
    (decoded : core.result.Result fictionet_proto_tls.body.Body fictionet_proto_tls.body.ErrorKind)
    (decode : fictionet_proto_tls.body.decode kind (frame.drop handshake.HEADER) = ok decoded)
    (requiresBoundary : handshake.ends_record kind = ok required) :
    handshake.decode_aligned frame aligned = ok (match decoded with
      | .Ok body => if !aligned && required then .Err 10#u8 else .Ok body
      | .Err .Malformed => .Err 50#u8
      | .Err .Unknown => .Err 10#u8) := by
  have first : frame.index_usize 0#usize = ok kind := by simp [Slice.index_usize, tag]
  cases decoded with
  | Ok body =>
    simp [handshake.decode_aligned, first, Slice.index_SliceIndexRangeFromUsizeSliceInst,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index, hasHeader, decode, requiresBoundary]
    split <;> rfl
  | Err error =>
    cases error <;>
      simp [handshake.decode_aligned, first, Slice.index_SliceIndexRangeFromUsizeSliceInst,
        core.slice.index.SliceIndexRangeFromUsizeSlice.index, hasHeader, decode]

private theorem eoed_alert (frame : Slice U8) (length : U8) (body : List U8)
    (shape : frame.val = [5#u8, 0#u8, 0#u8, length] ++ body) :
    handshake.decode_aligned frame false = ok (.Err (if body = [] then 10#u8 else 50#u8)) := by
  have tag : frame.index_usize 0#usize = ok 5#u8 := by
    simp [Slice.index_usize, shape]
  have h : handshake.HEADER.val ≤ frame.length := by simp [handshake.HEADER, Slice.length, shape]
  have bodyBytes : (frame.drop handshake.HEADER).val = body := by simp [handshake.HEADER, shape]
  have readBody : fictionet_proto_tls.body.decode 5#u8 (frame.drop handshake.HEADER) =
      (do
        let empty ← core.slice.Slice.is_empty (frame.drop handshake.HEADER)
        if empty then ok (.Ok .EndOfEarlyData) else ok (.Err .Malformed)) := rfl
  have aligned : handshake.ends_record 5#u8 = ok true := rfl
  by_cases empty : body = [] <;>
    simp [handshake.decode_aligned, tag, Slice.index_SliceIndexRangeFromUsizeSliceInst,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index, h, readBody, aligned,
      Slice.length, bodyBytes, empty]

private noncomputable def alertCode (out : core.result.Result MessageFragment handshake.Error) : U8 :=
  match out with | .Ok (.Alert code) => code | _ => 0#u8

private theorem receiver_on_empty (rx : handshake.Receiver) (held : Held rx.fragments [])
    (record : Slice U8) : handshake.Receiver.next_message rx record 0#usize .Early =
      handshake.Receiver.frame_message rx record 0#usize .Early := by
  have empty := List.map_eq_nil_iff.mp held.1
  simp [handshake.Receiver.next_message, handshake.Receiver.pending, handshake.Reassembly.pending,
    alloc.vec.Vec.deref, empty]

private noncomputable def run_direct_alert (record : Slice U8) : Result U8 := do
  let rx ← recv
  let (result, _) ← handshake.Receiver.next_message rx record 0#usize .Early
  ok (alertCode result)

private theorem run_direct_eoed (record : Slice U8) (length : U8) (content : List U8) (n : Nat)
    (measured : TlsEngine.frameLength (bytes record) = some n) (hasTail : n < record.length)
    (known : record.val.take n = [5#u8, 0#u8, 0#u8, length] ++ content) :
    run_direct_alert record = ok (if content = [] then 10#u8 else 50#u8) := by
  obtain ⟨rx, built, held⟩ := recv_starts
  obtain ⟨end_, located, pos, _⟩ := direct rx.fragments record 0#usize held n
    (by simpa using measured) (by simpa [bytes, Slice.length] using Nat.le_of_lt hasTail)
  have stop : end_.val = n := by simpa using pos
  have slice : 0#usize ≤ end_ ∧ end_.val ≤ record.length := by
    exact ⟨by scalar_tac, by omega⟩
  let frame := Slice.from (record.val.slice 0 end_.val) (by scalar_tac)
  have selected : core.slice.index.SliceIndexRangeUsizeSlice.index ⟨0#usize, end_⟩ record =
      ok frame := by simp [core.slice.index.SliceIndexRangeUsizeSlice.index, slice, frame]
  have body := eoed_alert frame length content (by simpa [frame, List.slice, stop] using known)
  have unaligned : end_ ≠ record.len := by scalar_tac
  simp [run_direct_alert, built, receiver_on_empty _ held, handshake.Receiver.frame_message,
    located, Slice.index_SliceIndexRangeUsizeSliceInst, selected, unaligned, body, alertCode]

/-- Whole malformed and misaligned EndOfEarlyData messages take different
alert paths through the same translated handshake receiver. -/
theorem alert_precedence_direct_witness :
    run_direct_alert (receiveSlice [5#u8, 0#u8, 0#u8, 1#u8, 7#u8, 8#u8] (by scalar_tac)) =
      ok 50#u8 ∧
    run_direct_alert (receiveSlice [5#u8, 0#u8, 0#u8, 0#u8, 8#u8] (by scalar_tac)) =
      ok 10#u8 := by
  constructor
  · exact run_direct_eoed _ 1#u8 [7#u8] 5 (by decide +kernel) (by decide +kernel) rfl
  · exact run_direct_eoed _ 0#u8 [] 4 (by decide +kernel) (by decide +kernel) rfl

private def earlyPrefix : Slice U8 := receiveSlice [5#u8, 0#u8] (by scalar_tac)

private noncomputable def run_split (tail : Slice U8) : Result U8 := do
  let rx ← recv
  let (first, waiting) ← handshake.Receiver.next_message rx earlyPrefix 0#usize .Early
  match first with
  | .Ok .Pending =>
    let (second, _) ← handshake.Receiver.next_message waiting tail 0#usize .Early
    ok (alertCode second)
  | _ => ok 0#u8

private theorem run_split_eoed (tail : Slice U8) (length : U8) (content : List U8) (n : Nat)
    (measured : TlsEngine.frameLength (bytes earlyPrefix ++ bytes tail) = some n)
    (hasTail : n < (bytes earlyPrefix ++ bytes tail).length)
    (known : (bytes earlyPrefix ++ bytes tail).take n =
      ([5#u8, 0#u8, 0#u8, length] ++ content).map byte) :
    run_split tail = ok (if content = [] then 10#u8 else 50#u8) := by
  obtain ⟨rx, built, held⟩ := recv_starts
  obtain ⟨stage, done_, end_, first, _, second, assembled, pos⟩ :=
    split_frames rx.fragments held earlyPrefix tail (by decide +kernel) (by decide +kernel)
      n measured (Nat.le_of_lt hasTail)
  have raw : done_.buffer.val = [5#u8, 0#u8, 0#u8, length] ++ content := by
    apply (List.map_inj_right (f := byte) (fun a b same => (UScalar.eq_equiv a b).mpr (by
      simpa using congrArg UInt8.toNat same))).mp
    exact assembled.trans known
  have body := eoed_alert (alloc.vec.Vec.deref done_.buffer) length content
    (by simpa [alloc.vec.Vec.deref] using raw)
  have unaligned : end_ ≠ tail.len := by
    have available : (bytes earlyPrefix).length + tail.length = (bytes earlyPrefix ++ bytes tail).length := by
      simp [bytes, Slice.length]
    scalar_tac
  let waiting : handshake.Receiver := ⟨stage, .Early⟩
  have firstStep : handshake.Receiver.next_message rx earlyPrefix 0#usize .Early =
      ok (.Ok .Pending, waiting) := by
    simp [receiver_on_empty _ held, handshake.Receiver.frame_message, first, waiting]
  have ready : handshake.Receiver.next_message waiting tail 0#usize .Early =
      handshake.Receiver.frame_message waiting tail 0#usize .Early := by
    simp [handshake.Receiver.next_message, handshake.Receiver.pending, handshake.Reassembly.pending,
      alloc.vec.Vec.deref, waiting, List.length_eq_zero_iff, handshake.Epoch.same]
  have visible : handshake.Receiver.pending { waiting with fragments := done_ } =
      ok (alloc.vec.Vec.deref done_.buffer) := rfl
  rw [run_split, built, bind_ok, firstStep, bind_ok]
  change (do
    let (result, _) ← handshake.Receiver.next_message waiting tail 0#usize .Early
    ok (alertCode result)) = _
  rw [ready]
  have next : handshake.Reassembly.next waiting.fragments tail 0#usize =
      ok (.Ok (.Assembled end_), done_) := second
  simp [handshake.Receiver.frame_message, next, visible, unaligned, body, alertCode]

/-- The same wire messages give the same alert codes with the header split
over two records. Both runs pass through the translated body decoder. -/
theorem alert_precedence_fragmented_witness :
    run_split (receiveSlice [0#u8, 1#u8, 7#u8, 8#u8] (by scalar_tac)) = ok 50#u8 ∧
    run_split (receiveSlice [0#u8, 0#u8, 8#u8] (by scalar_tac)) = ok 10#u8 := by
  constructor
  · exact run_split_eoed _ 1#u8 [7#u8] 5 (by decide +kernel) (by decide +kernel) rfl
  · exact run_split_eoed _ 0#u8 [] 4 (by decide +kernel) (by decide +kernel) rfl

end TlsRust.Reassembly

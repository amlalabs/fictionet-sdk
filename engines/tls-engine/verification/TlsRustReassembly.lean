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

/-- Pass a partial header, then the remaining header and body bytes through
the translated framer. The final byte stays outside the assembled frame. -/
theorem split_header_witness :
    ∃ (initial staging assembled : handshake.Reassembly) (end_ : Usize),
      handshake.Reassembly.new (alloc.vec.Vec.new U8) = ok initial ∧
      handshake.Reassembly.next initial headerPrefix 0#usize = ok (.Ok .Pending, staging) ∧
      handshake.Reassembly.next staging completion 0#usize = ok (.Ok (.Assembled end_), assembled) ∧
      Control.vecBytes assembled.buffer = [11, 0, 0, 1, 7] ∧ end_.val = 3 := by
  obtain ⟨initial, created, empty⟩ := ok_of_spec (starts (alloc.vec.Vec.new U8))
  obtain ⟨⟨status, staging⟩, first, proof⟩ :=
    ok_of_spec (next initial headerPrefix 0#usize (by scalar_tac) empty)
  have tooShort (frame tail : Tls.Bytes) (framed : TlsEngine.Frame (bytes headerPrefix) frame tail) :
      False := by
    have := (TlsEngine.Frame.four framed).2
    have size : (bytes headerPrefix).length = 2 := by decide +kernel
    omega
  have firstRun : handshake.Reassembly.next initial headerPrefix 0#usize =
      ok (.Ok .Pending, staging) ∧ Held staging (bytes headerPrefix) := by
    cases status with
    | Err _ => exact proof.elim
    | Ok fragment =>
      cases fragment with
      | Direct _ => exact (tooShort _ _ proof.2.2.2.2).elim
      | Assembled _ => exact (tooShort _ _ proof.2.2).elim
      | Pending => exact ⟨first, proof.1⟩
  obtain ⟨⟨status, assembled⟩, second, proof⟩ :=
    ok_of_spec (next staging completion 0#usize (by scalar_tac) firstRun.2)
  have headerSize : TlsEngine.frameLength (bytes headerPrefix ++ bytes completion) = some 5 := by
    decide +kernel
  have wholeSize : (bytes headerPrefix ++ bytes completion).length = 6 := by decide +kernel
  cases status with
  | Err _ => exact proof.elim
  | Ok fragment =>
    cases fragment with
    | Direct _ =>
      have nonempty : bytes headerPrefix ≠ [] := by decide +kernel
      exact (nonempty proof.2.1).elim
    | Pending =>
      have short : (bytes headerPrefix ++ bytes completion).length < 5 := proof.2 5 headerSize
      omega
    | Assembled end_ =>
      have framed : TlsEngine.Frame (bytes headerPrefix ++ bytes completion)
          (Control.vecBytes assembled.buffer) ((bytes completion).drop end_.val) := proof.2.2
      obtain ⟨joined, measured⟩ := framed
      have cover := keep_header (Control.vecBytes assembled.buffer) ((bytes completion).drop end_.val)
        (TlsEngine.frameLength_four measured).1
      rw [← joined, headerSize, measured] at cover
      have size := Option.some.inj cover
      have endBound : end_.val ≤ (bytes completion).length := proof.2.1
      have width : (bytes completion).length = 4 := by decide +kernel
      have lengths := congrArg List.length joined
      simp only [List.length_append, List.length_drop] at lengths
      rw [← List.length_append, wholeSize] at lengths
      have position : end_.val = 3 := by omega
      have extracted := congrArg (List.take 5) joined
      have reduced : (bytes headerPrefix ++ bytes completion).take 5 = [11, 0, 0, 1, 7] := by
        decide +kernel
      have fits : 5 ≤ (Control.vecBytes assembled.buffer).length := Nat.le_of_eq size
      rw [reduced, List.take_append_of_le_length fits, size, List.take_length] at extracted
      exact ⟨initial, staging, assembled, end_, created, firstRun.1, second, extracted.symm, position⟩

end TlsRust.Reassembly

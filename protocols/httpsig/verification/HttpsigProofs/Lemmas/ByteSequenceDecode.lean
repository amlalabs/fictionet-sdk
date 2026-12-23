module

public import HttpsigProofs.Lemmas.Lexical
import all HttpsigProofs.Lemmas.ByteSequence
public import HttpsigProofs.Lemmas.Arena
public import FictionetProtoHttpsig.Groups.sf_Span_of
public import FictionetProtoHttpsig.Groups.sf_payload_decode_payload
import all FictionetProtoHttpsig.Groups.sf_payload_decode_base64_loop
import all FictionetProtoHttpsig.Groups.sf_payload_decode_payload

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

private def toByte (octet : U8) : UInt8 := UInt8.ofNat octet.val

private theorem shifted_or (buffer digit : U8) (left right : I32)
    (leftBounds : 0 ≤ left.val ∧ left.val < 8) (rightBounds : 0 ≤ right.val ∧ right.val < 8)
    (width : Nat) (shifted : (buffer.val <<< left.toNat) % 256 = (buffer.val % width) <<< left.toNat)
    (small : digit.val >>> right.toNat < 2^left.toNat) :
    ∃ octet, (do
      let high ← buffer <<< left
      let low ← digit >>> right
      lift (high ||| low)) = .ok octet ∧
      octet.val = (buffer.val % width) <<< left.toNat + (digit.val >>> right.toNat) := by
  obtain ⟨high, runHigh, highVal, _⟩ := returns
    (U8.ShiftLeft_IScalar_spec buffer left leftBounds.1 leftBounds.2)
  obtain ⟨low, runLow, lowVal, _⟩ := returns
    (U8.ShiftRight_IScalar_spec digit right rightBounds.1 rightBounds.2)
  refine ⟨high ||| low, by simp [runHigh, runLow, lift], ?_⟩
  have hi : high.val = (buffer.val <<< left.toNat) % 256 := by simpa [U8.size, U8.numBits] using highVal
  rw [UScalar.val_or, hi, shifted, lowVal, Nat.shiftLeft_add_eq_or_of_lt small]

private theorem next_buffer (buffer digit : U8) (bound : digit.val < 64) :
    ∃ next, (do
      let high ← buffer <<< 6#i32
      lift (high ||| digit)) = .ok next ∧ next.val % 64 = digit.val := by
  obtain ⟨high, run, highVal, _⟩ := returns
    (U8.ShiftLeft_IScalar_spec buffer 6#i32 (by decide) (by decide))
  have hi : high.val = (buffer.val <<< 6) % 256 := by simpa [U8.size, U8.numBits] using highVal
  have shifted : (buffer.val <<< 6) % 256 = (buffer.val % 4) <<< 6 := by
    simp only [Nat.shiftLeft_eq, show 2 ^ 6 = 64 by decide]
    omega
  refine ⟨high ||| digit, by simp [run, lift], ?_⟩
  have small : digit.val < 2 ^ 6 := bound
  rw [UScalar.val_or, hi, shifted, ← Nat.shiftLeft_add_eq_or_of_lt small]
  simp only [Nat.shiftLeft_eq, show 2 ^ 6 = 64 by decide]
  omega

private theorem emit_octet_two (buffer digit : U8) (bound : digit.val < 64) :
    ∃ octet, (do
      let high ← buffer <<< 2#i32
      let low ← digit >>> 4#i32
      lift (high ||| low)) = .ok octet ∧
      toByte octet = StructuredFields.byte1 (buffer.val % 64) digit.val := by
  have shifted : (buffer.val <<< 2) % 256 = (buffer.val % 64) <<< 2 := by
    simp only [Nat.shiftLeft_eq, show 2 ^ 2 = 4 by decide]
    omega
  have small : digit.val >>> 4 < 2 ^ 2 := by
    simp only [Nat.shiftRight_eq_div_pow, show 2 ^ 4 = 16 by decide,
      show 2 ^ 2 = 4 by decide]
    omega
  obtain ⟨octet, run, value⟩ :=
    shifted_or buffer digit 2#i32 4#i32 (by decide) (by decide) 64 shifted small
  refine ⟨octet, run, ?_⟩
  have octetVal : octet.val = (buffer.val % 64) <<< 2 + (digit.val >>> 4) := value
  simp [toByte, StructuredFields.byte1, octetVal, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Nat.mul_comm]

private theorem emit_octet_four (buffer digit : U8) (bound : digit.val < 64) :
    ∃ octet, (do
      let high ← buffer <<< 4#i32
      let low ← digit >>> 2#i32
      lift (high ||| low)) = .ok octet ∧
      toByte octet = StructuredFields.byte2 buffer.val digit.val := by
  have shifted : (buffer.val <<< 4) % 256 = (buffer.val % 16) <<< 4 := by
    simp only [Nat.shiftLeft_eq, show 2 ^ 4 = 16 by decide]
    omega
  have small : digit.val >>> 2 < 2 ^ 4 := by
    simp only [Nat.shiftRight_eq_div_pow, show 2 ^ 2 = 4 by decide,
      show 2 ^ 4 = 16 by decide]
    omega
  obtain ⟨octet, run, value⟩ :=
    shifted_or buffer digit 4#i32 2#i32 (by decide) (by decide) 16 shifted small
  refine ⟨octet, run, ?_⟩
  have octetVal : octet.val = (buffer.val % 16) <<< 4 + (digit.val >>> 2) := value
  simp [toByte, StructuredFields.byte2, octetVal, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Nat.mul_comm]

private theorem emit_octet_six (buffer digit : U8) (bound : digit.val < 64) :
    ∃ octet, (do
      let high ← buffer <<< 6#i32
      let low ← digit >>> 0#i32
      lift (high ||| low)) = .ok octet ∧
      toByte octet = StructuredFields.byte3 buffer.val digit.val := by
  have shifted : (buffer.val <<< 6) % 256 = (buffer.val % 4) <<< 6 := by
    simp only [Nat.shiftLeft_eq, show 2 ^ 6 = 64 by decide]
    omega
  have small : digit.val >>> 0 < 2 ^ 6 := by
    simp only [Nat.shiftRight_eq_div_pow, show 2 ^ 0 = 1 by decide,
      show 2 ^ 6 = 64 by decide]
    omega
  obtain ⟨octet, run, value⟩ :=
    shifted_or buffer digit 6#i32 0#i32 (by decide) (by decide) 4 shifted small
  refine ⟨octet, run, ?_⟩
  have octetVal : octet.val = (buffer.val % 4) <<< 6 + (digit.val >>> 0) := value
  simp [toByte, StructuredFields.byte3, octetVal, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Nat.mul_comm]

private inductive DecodePhase
  | first | second | third | fourth

private def DecodePhase.bits : DecodePhase → I32
  | .first => 0#i32
  | .second => 6#i32
  | .third => 4#i32
  | .fourth => 2#i32

private def DecodePhase.advance : DecodePhase → DecodePhase
  | .first => .second
  | .second => .third
  | .third => .fourth
  | .fourth => .first

private def DecodePhase.octet (previous digit : Nat) : DecodePhase → Option UInt8
  | .first => none
  | .second => some (StructuredFields.byte1 previous digit)
  | .third => some (StructuredFields.byte2 previous digit)
  | .fourth => some (StructuredFields.byte3 previous digit)

private theorem add_i32 (a b c : I32) (eq : a.val + b.val = c.val) :
    (a + b) = Aeneas.Std.Result.ok c := by
  obtain ⟨sum, run, val⟩ := returns (I32.add_spec (x := a) (y := b) (by scalar_tac) (by scalar_tac))
  have same : sum = c := by apply IScalar.eq_imp; exact val.trans eq
  simpa only [same] using run

private theorem sub_i32 (a b c : I32) (eq : a.val - b.val = c.val) :
    (a - b) = Aeneas.Std.Result.ok c := by
  obtain ⟨diff, run, val⟩ := returns (I32.sub_spec (x := a) (y := b) (by scalar_tac) (by scalar_tac))
  have same : diff = c := by apply IScalar.eq_imp; exact val.trans eq
  simpa only [same] using run

private theorem emit_witness (buffer digit octet : U8) (left right : I32)
    (leftBounds : 0 ≤ left.val ∧ left.val < 8) (rightBounds : 0 ≤ right.val ∧ right.val < 8)
    (emitted : (do let high ← buffer <<< left; let low ← digit >>> right; lift (high ||| low)) = .ok octet) :
    ∃ high low, (buffer <<< left) = Aeneas.Std.Result.ok high ∧
      (digit >>> right) = Aeneas.Std.Result.ok low ∧ high ||| low = octet := by
  obtain ⟨high, runHigh, _⟩ := returns
    (U8.ShiftLeft_IScalar_spec buffer left leftBounds.1 leftBounds.2)
  obtain ⟨low, runLow, _⟩ := returns
    (U8.ShiftRight_IScalar_spec digit right rightBounds.1 rightBounds.2)
  exact ⟨high, low, runHigh, runLow, by simpa [runHigh, runLow, lift] using emitted⟩

private def push_decode (bytes output : Slice U8) (finish cursor : Usize)
    (writer : sf.payload.Writer) (bits : I32) (buffer octet : U8) :
    Result (core.result.Result Usize sf.Error × Slice U8) := do
  let (result, nextWriter, nextOutput) ← sf.payload.Writer.push writer output octet
  let cf ← core.result.Result.Insts.CoreOpsTry.branch result
  match cf with
  | .Continue _ => sf.payload.decode_base64_loop bytes nextOutput finish nextWriter cursor bits buffer
  | .Break residual =>
    let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Usize (core.convert.FromSame sf.Error) residual
    .ok (err, nextOutput)

private theorem decode_loop_step (bytes output : Slice U8) (finish cursor next : Usize)
    (writer : sf.payload.Writer) (phase : DecodePhase) (buffer raw digit : U8)
    (active : cursor < finish) (read : Slice.index_usize bytes cursor = .ok raw)
    (sextet : sf.payload.sextet raw = .ok digit) (bound : digit.val < 64)
    (step : (cursor + 1#usize) = Aeneas.Std.Result.ok next) :
    ∃ carry, carry.val % 64 = digit.val ∧
      match phase.octet (buffer.val % 64) digit.val with
      | none =>
        sf.payload.decode_base64_loop bytes output finish writer cursor phase.bits buffer =
          sf.payload.decode_base64_loop bytes output finish writer next phase.advance.bits carry
      | some value =>
        ∃ octet, toByte octet = value ∧
          sf.payload.decode_base64_loop bytes output finish writer cursor phase.bits buffer =
            push_decode bytes output finish next writer phase.advance.bits carry octet := by
  obtain ⟨carry, packed, carryEq⟩ := next_buffer buffer digit bound
  refine ⟨carry, carryEq, ?_⟩
  obtain ⟨high, shiftCarry, _⟩ := returns
    (U8.ShiftLeft_IScalar_spec buffer 6#i32 (by decide) (by decide))
  have combine : high ||| digit = carry := by simpa [shiftCarry, lift] using packed
  cases phase with
  | first =>
    simp only [DecodePhase.octet, DecodePhase.bits, DecodePhase.advance]
    rw [sf.payload.decode_base64_loop]
    simp [active, read, sextet, step, add_i32 0#i32 6#i32 6#i32 rfl, shiftCarry, lift, combine]
  | second =>
    obtain ⟨octet, emitted, octetEq⟩ := emit_octet_two buffer digit bound
    obtain ⟨hi, lo, shiftHi, shiftLo, combineOctet⟩ :=
      emit_witness buffer digit octet 2#i32 4#i32 (by decide) (by decide) emitted
    refine ⟨octet, octetEq, ?_⟩
    rw [sf.payload.decode_base64_loop]
    simp [active, read, sextet, step, DecodePhase.bits, DecodePhase.advance,
      add_i32 6#i32 6#i32 12#i32 rfl, sub_i32 12#i32 8#i32 4#i32 rfl,
      sub_i32 6#i32 4#i32 2#i32 rfl, shiftHi, shiftLo, lift, combineOctet,
      push_decode, shiftCarry, combine]
    rfl
  | third =>
    obtain ⟨octet, emitted, octetEq⟩ := emit_octet_four buffer digit bound
    obtain ⟨hi, lo, shiftHi, shiftLo, combineOctet⟩ :=
      emit_witness buffer digit octet 4#i32 2#i32 (by decide) (by decide) emitted
    have previous : (buffer.val % 64) % 16 = buffer.val % 16 := by omega
    refine ⟨octet, by simpa [DecodePhase.octet, StructuredFields.byte2, previous] using octetEq, ?_⟩
    rw [sf.payload.decode_base64_loop]
    simp [active, read, sextet, step, DecodePhase.bits, DecodePhase.advance,
      add_i32 4#i32 6#i32 10#i32 rfl, sub_i32 10#i32 8#i32 2#i32 rfl,
      sub_i32 6#i32 2#i32 4#i32 rfl, shiftHi, shiftLo, lift, combineOctet,
      push_decode, shiftCarry, combine]
    rfl
  | fourth =>
    obtain ⟨octet, emitted, octetEq⟩ := emit_octet_six buffer digit bound
    obtain ⟨hi, lo, shiftHi, shiftLo, combineOctet⟩ :=
      emit_witness buffer digit octet 6#i32 0#i32 (by decide) (by decide) emitted
    have same : hi = high := Result.ok_injective (shiftHi.symm.trans shiftCarry)
    have shiftedBuffer : hi ||| digit = carry := same ▸ combine
    have previous : (buffer.val % 64) % 4 = buffer.val % 4 := by omega
    refine ⟨octet, by simpa [DecodePhase.octet, StructuredFields.byte3, previous] using octetEq, ?_⟩
    rw [sf.payload.decode_base64_loop]
    simp [active, read, sextet, step, DecodePhase.bits, DecodePhase.advance,
      add_i32 2#i32 6#i32 8#i32 rfl, sub_i32 8#i32 8#i32 0#i32 rfl,
      sub_i32 6#i32 0#i32 6#i32 rfl, shiftHi, shiftLo, lift, combineOctet,
      push_decode, shiftedBuffer]
    rfl

private def phaseOctets : List Nat → DecodePhase → Nat → List UInt8
  | [], _, _ => []
  | digit :: more, phase, previous =>
    (phase.octet previous digit).toList ++ phaseOctets more phase.advance digit

private def writeOctets : List UInt8 → Nat → List UInt8 → List UInt8
  | [], _, output => output
  | octet :: more, cursor, output => writeOctets more (cursor + 1) (output.set cursor octet)

private theorem writeOctets_full (values output : List UInt8) (cursor : Nat)
    (full : output.length ≤ cursor) :
    writeOctets values cursor output = output := by
  induction values generalizing cursor with
  | nil => rfl
  | cons octet more ih =>
    rw [writeOctets, List.set_eq_of_length_le full]
    exact ih (cursor + 1) (by omega)

private theorem push_branch_ok :
    core.result.Result.Insts.CoreOpsTry.branch (E := sf.Error) (.Ok ()) =
      .ok (.Continue ()) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := sf.Error) ())
  exact run

private theorem push_branch_full :
    core.result.Result.Insts.CoreOpsTry.branch (T := Unit) (.Err sf.Error.Capacity) =
      .ok (.Break (.Err sf.Error.Capacity)) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry.branch_Err.spec (T := Unit) sf.Error.Capacity)
  exact run

private theorem push_residual_full :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Usize (core.convert.FromSame sf.Error) (.Err .Capacity) = .ok (.Err .Capacity) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
      Usize (core.convert.FromSame sf.Error) .Capacity .Capacity rfl)
  exact run

private def MatchesDigit (octet digit : U8) : Prop :=
  sf.payload.sextet octet = .ok digit ∧ digit.val < 64

private def StoresDigits
    (out : Slice U8) (writer : sf.payload.Writer) (values : List UInt8)
    (run : Result (core.result.Result Usize sf.Error × Slice U8)) : Prop :=
  ∃ status after, run = .ok (status, after) ∧ after.val.length = out.val.length ∧
    after.val.map toByte = writeOctets values writer.at.val (out.val.map toByte) ∧
    if writer.at.val + values.length ≤ out.val.length then
      ∃ count, status = .Ok count ∧ count.val = writer.at.val + values.length
    else status = .Err .Capacity

private theorem decode_loop_stores
    (bytes output : Slice U8) (finish cursor : Usize) (writer : sf.payload.Writer)
    (phase : DecodePhase) (buffer : U8) (wire rest digits : List U8)
    (matched : List.Forall₂ MatchesDigit wire digits)
    (remaining : bytes.val.drop cursor.val = wire ++ rest)
    (extent : cursor.val + wire.length = finish.val) (within : finish.val ≤ bytes.val.length)
    (writerBound : writer.at.val ≤ output.val.length) :
    StoresDigits output writer (phaseOctets (digits.map UScalar.val) phase (buffer.val % 64))
      (sf.payload.decode_base64_loop bytes output finish writer cursor phase.bits buffer) := by
  induction matched generalizing cursor output writer phase buffer with
  | nil =>
    have stopped : ¬cursor < finish := by
      rw [UScalar.lt_equiv]
      simp at extent
      omega
    refine ⟨.Ok writer.at, output, ?_, rfl, rfl, ?_⟩
    · rw [sf.payload.decode_base64_loop]
      simp [stopped]
    · simp [phaseOctets, writerBound]
  | @cons raw digit wire digits head _ ih =>
    have atBeforeEnd : cursor.val < finish.val := by simp at extent; omega
    have active : cursor < finish := (UScalar.lt_equiv _ _).mpr atBeforeEnd
    have inside : cursor.val < bytes.val.length := by omega
    obtain ⟨seen, read, seenEq⟩ := returns (Slice.index_usize_spec bytes cursor inside)
    have current : seen = raw :=
      seenEq.trans (List.cons.inj ((List.drop_eq_getElem_cons inside).symm.trans remaining)).1
    rw [current] at read
    have cap := Slice.length_ineq bytes
    obtain ⟨next, step, value⟩ := returns
      (Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac))
    have nextPos : next.val = cursor.val + 1 := value
    have suffix : bytes.val.drop next.val = wire ++ rest := by
      rw [nextPos]
      exact (List.cons.inj ((List.drop_eq_getElem_cons inside).symm.trans remaining)).2
    have nextExtent : next.val + wire.length = finish.val := by simp at extent; omega
    obtain ⟨carry, carryEq, transitioned⟩ :=
      decode_loop_step bytes output finish cursor next writer phase buffer raw digit active
        read head.1 head.2 step
    cases produces : phase.octet (buffer.val % 64) digit.val with
    | none =>
      simp only [produces] at transitioned
      rw [transitioned, List.map_cons, phaseOctets, produces]
      simpa only [carryEq, Option.toList_none, List.nil_append] using
        ih output next writer phase.advance carry suffix nextExtent writerBound
    | some first =>
      simp only [produces] at transitioned
      obtain ⟨octet, octetEq, transitioned⟩ := transitioned
      rw [transitioned, List.map_cons, phaseOctets, produces]
      simp only [Option.toList_some, List.cons_append, List.nil_append]
      have write := write_byte_capacity writer output octet
      by_cases room : writer.at.val < output.val.length
      · rw [ite_eq_left room] at write
        obtain ⟨nextWriter, nextOutput, written, writerStep, _, outputLen, outputEq⟩ := write
        have nextBound : nextWriter.at.val ≤ nextOutput.val.length := by omega
        obtain ⟨status, after, continued, resultLen, resultBytes, resultStatus⟩ :=
          ih nextOutput next nextWriter phase.advance carry suffix nextExtent nextBound
        refine ⟨status, after, ?_, resultLen.trans outputLen, ?_, ?_⟩
        · simp [push_decode, written, push_branch_ok, continued]
        · simp [writeOctets, resultBytes, carryEq, outputEq, writerStep, octetEq]
        · simp only [carryEq, outputLen, writerStep] at resultStatus
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using resultStatus
      · rw [ite_eq_right room] at write
        refine ⟨.Err .Capacity, output, ?_, rfl, ?_, ?_⟩
        · simp [push_decode, write, push_branch_full, push_residual_full]
        · symm
          apply writeOctets_full
          simp only [List.length_map]
          omega
        · simp
          omega

private theorem first_phase_independent (digits : List Nat) (a b : Nat) :
    phaseOctets digits .first a = phaseOctets digits .first b := by
  cases digits <;> rfl

private theorem decode64_phase (wire : List Char) :
    ∀ value, StructuredFields.decode64 wire = some value →
      phaseOctets (wire.filterMap StructuredFields.sextet) .first 0 = value := by
  fun_induction StructuredFields.decode64 wire
  case case1 =>
    intro value parsed
    simpa [phaseOctets] using parsed
  case case2 a b =>
    intro value parsed
    cases ha : StructuredFields.sextet a <;> cases hb : StructuredFields.sextet b <;>
      simp [ha, hb, phaseOctets, DecodePhase.octet, DecodePhase.advance] at parsed ⊢;
      assumption
  case case3 a b =>
    intro value parsed
    cases ha : StructuredFields.sextet a <;> cases hb : StructuredFields.sextet b <;>
      simp [ha, hb, phaseOctets, DecodePhase.octet, DecodePhase.advance,
        show StructuredFields.sextet '=' = none from rfl] at parsed ⊢; assumption
  case case4 a b =>
    intro value parsed
    cases ha : StructuredFields.sextet a <;> cases hb : StructuredFields.sextet b <;>
      simp [ha, hb, phaseOctets, DecodePhase.octet, DecodePhase.advance,
        show StructuredFields.sextet '=' = none from rfl] at parsed ⊢; assumption
  case case5 a b c _ =>
    intro value parsed
    cases ha : StructuredFields.sextet a <;> cases hb : StructuredFields.sextet b <;>
      cases hc : StructuredFields.sextet c <;>
      simp [ha, hb, hc, phaseOctets, DecodePhase.octet, DecodePhase.advance] at parsed ⊢;
      assumption
  case case6 a b c _ =>
    intro value parsed
    cases ha : StructuredFields.sextet a <;> cases hb : StructuredFields.sextet b <;>
      cases hc : StructuredFields.sextet c <;>
      simp [ha, hb, hc, phaseOctets, DecodePhase.octet, DecodePhase.advance,
        show StructuredFields.sextet '=' = none from rfl] at parsed ⊢; assumption
  case case7 a b c d rest _ _ ih =>
    intro value parsed
    cases ha : StructuredFields.sextet a <;> cases hb : StructuredFields.sextet b <;>
      cases hc : StructuredFields.sextet c <;> cases hd : StructuredFields.sextet d <;>
      simp [ha, hb, hc, hd, phaseOctets, DecodePhase.octet, DecodePhase.advance] at parsed ⊢
    cases decode : StructuredFields.decode64 rest with
    | none => simp [decode] at parsed
    | some values =>
      simp [decode] at parsed
      subst value
      rw [first_phase_independent _ _ 0, ih values decode]
  case case8 =>
    intro value impossible
    cases impossible

private theorem sextet_value (octet : U8) (value : Nat)
    (decoded : StructuredFields.sextet (charOf octet) = some value) :
    ∃ digit, MatchesDigit octet digit ∧ digit.val = value := by
  let byte (i : Fin 256) : U8 := U8.ofNatCore i.val i.isLt
  have checked : ∀ i : Fin 256,
      sextetValue (byte i) = (StructuredFields.sextet (charOf (byte i))).getD 64 ∧
      ((StructuredFields.sextet (charOf (byte i))).isSome = true →
        (StructuredFields.sextet (charOf (byte i))).getD 64 < 64) := by decide +kernel
  let i : Fin 256 := ⟨octet.val, by scalar_tac⟩
  have eq : byte i = octet := by
    apply UScalar.eq_imp
    simp [byte, i]
  have cert := checked i
  simp only [eq, decoded, Option.getD_some, Option.isSome_some] at cert
  obtain ⟨digit, run, implementation⟩ := sextet_translation octet
  have correct : digit.val = value := implementation.trans cert.1
  exact ⟨digit, ⟨run, correct ▸ cert.2 trivial⟩, correct⟩

private theorem translated_digits (wire : List U8) (all : (wire.map charOf).all digit64 = true) :
    ∃ digits, List.Forall₂ MatchesDigit wire digits ∧
      digits.map UScalar.val = (wire.map charOf).filterMap StructuredFields.sextet := by
  induction wire with
  | nil => exact ⟨[], .nil, rfl⟩
  | cons octet rest ih =>
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at all
    cases decoded : StructuredFields.sextet (charOf octet) with
    | none => simp [digit64, decoded] at all
    | some value =>
      obtain ⟨digit, run, correct⟩ := sextet_value octet value decoded
      obtain ⟨digits, matched, eq⟩ := ih all.2
      exact ⟨digit :: digits, .cons run matched, by simp [decoded, correct, eq]⟩

private theorem erase_padding (pads : List Char) (all : pads.all pad64 = true) :
    pads.filterMap StructuredFields.sextet = [] := by
  induction pads with
  | nil => rfl
  | cons c pads ih =>
    simp only [List.all_cons, Bool.and_eq_true] at all
    have eq : c = '=' := by simpa [pad64] using all.1
    subst c
    simp [show StructuredFields.sextet '=' = none from rfl, ih all.2]

private theorem writeOctets_skip (values : List UInt8) (cursor : Nat) (first : UInt8)
    (tail : List UInt8) :
    writeOctets values (cursor + 1) (first :: tail) =
      first :: writeOctets values cursor tail := by
  induction values generalizing cursor tail with
  | nil => rfl
  | cons octet more ih =>
    simp only [writeOctets, List.set_cons_succ]
    rw [ih]

private theorem writeOctets_zero (values output : List UInt8) :
    writeOctets values 0 output = values.take output.length ++ output.drop values.length := by
  induction values generalizing output with
  | nil => simp [writeOctets]
  | cons octet more ih =>
    cases output with
    | nil => simp [writeOctets_full]
    | cons first tail =>
      simp only [writeOctets, List.set_cons_zero, List.length_cons, List.take_succ_cons,
        List.drop_succ_cons, List.cons_append]
      rw [writeOctets_skip, ih]

/-- Result of decoding the model's Base64 value into fixed caller storage.
    A short output slice contains the prefix that fits and reports capacity. -/
def StoresByteSequence (encoded : List U8) (out : Slice U8)
    (run : Result (core.result.Result Usize sf.Error × Slice U8)) : Prop :=
  match StructuredFields.decode64 (encoded.map charOf) with
  | none => run = .ok (.Err .Syntax, out)
  | some value =>
    ∃ status after, run = .ok (status, after) ∧ after.val.length = out.val.length ∧
      after.val.map (fun octet => UInt8.ofNat octet.val) = value.take out.val.length ++ (out.val.map (fun octet => UInt8.ofNat octet.val)).drop value.length ∧
      if value.length ≤ out.val.length then
        ∃ count, status = .Ok count ∧ count.val = value.length
      else status = .Err .Capacity

private theorem base64_decode_stores (input out : Slice U8) :
    StoresByteSequence input.val out (sf.payload.decode_base64 input out) := by
  obtain ⟨status, validated, count⟩ := base64_digits_refines input
  unfold StoresByteSequence
  cases decoded : StructuredFields.decode64 (input.val.map charOf) with
  | none =>
    rw [decoded] at count
    change status = .Err .Syntax at count
    subst status
    simp [sf.payload.decode_base64, validated, branch_syntax, residual_syntax]
  | some value =>
    rw [decoded] at count
    obtain ⟨finish, rfl, finishLength, within⟩ := count
    have digitsScan := scan64_facts (StructuredFields.takeWhile_sound digit64 (input.val.map charOf))
    rcases splitDigits : StructuredFields.takeWhile digit64 (input.val.map charOf) with
      ⟨expected, pads⟩
    rw [splitDigits] at digitsScan
    have model := (decode64_shape (input.val.map charOf)).mp (by simp [decoded])
    unfold WellPadded64 at model
    rw [splitDigits] at model
    have padsErased := erase_padding pads model.1
    change finish.val = (StructuredFields.takeWhile digit64 (input.val.map charOf)).1.length
      at finishLength
    rw [splitDigits] at finishLength
    let wire := input.val.take finish.val
    let rest := input.val.drop finish.val
    have decomposition : input.val = wire ++ rest := (List.take_append_drop _ _).symm
    have mapped : wire.map charOf = expected := by
      change (input.val.take finish.val).map charOf = expected
      rw [List.map_take, finishLength, digitsScan.1, List.take_left]
    obtain ⟨digits, matched, digitVals⟩ := translated_digits wire (by simpa [mapped] using digitsScan.2)
    have digitLength : wire.length = finish.val := by
      simp [wire, Nat.min_eq_left within]
    have values : phaseOctets (digits.map UScalar.val) .first 0 = value := by
      rw [digitVals, mapped]
      have result := decode64_phase (input.val.map charOf) value decoded
      rw [digitsScan.1, List.filterMap_append, padsErased, List.append_nil] at result
      exact result
    have read := decode_loop_stores input out finish 0#usize ⟨0#usize⟩ .first 0#u8
      wire rest digits matched (by simpa using decomposition)
      (by simpa using digitLength) within (by simp)
    change StoresDigits out ⟨0#usize⟩ (phaseOctets (digits.map UScalar.val) .first 0)
      (sf.payload.decode_base64_loop input out finish ⟨0#usize⟩ 0#usize 0#i32 0#u8) at read
    rw [values] at read
    obtain ⟨status, after, result, afterLen, afterBytes, count⟩ := read
    refine ⟨status, after, ?_, afterLen, ?_, ?_⟩
    · simp [sf.payload.decode_base64, validated, branch_ok, result]
    · unfold toByte at afterBytes
      simpa [writeOctets_zero] using afterBytes
    · simpa using count

/-- For every Byte Sequence span, the translated public payload decoder
    returns the RFC octets and preserves the unused portion of caller storage.
    Invalid spans and malformed bodies fail before writing. -/
theorem byte_sequence_decode_refines (input out : Slice U8) (span : sf.Span) :
    if span.start.val ≤ span.end.val ∧ span.end.val ≤ input.val.length then
      StoresByteSequence (input.val.slice span.start.val span.end.val) out
        (sf.payload.decode_payload input (.Bytes span) out)
    else sf.payload.decode_payload input (.Bytes span) out = .ok (.Err .Syntax, out) := by
  have access := span_bounds span input
  by_cases valid : span.start.val ≤ span.end.val ∧ span.end.val ≤ input.val.length
  · rw [ite_eq_left valid] at access ⊢
    obtain ⟨encoded, sliced, wire, _⟩ := access
    rw [← wire]
    simpa [sf.payload.decode_payload, sliced, branch_ok] using base64_decode_stores encoded out
  · rw [ite_eq_right valid] at access ⊢
    simp [sf.payload.decode_payload, access, branch_syntax, residual_syntax]

theorem decode_payload_string (input out : Slice U8) (span : sf.Span) (encoded : Slice U8)
    (sliced : sf.Span.of span input = .ok (.Ok encoded)) :
    sf.payload.decode_payload input (.String span) out = sf.payload.decode_string encoded out := by
  simp [sf.payload.decode_payload, sliced, branch_ok]

theorem decode_payload_display (input out : Slice U8) (span : sf.Span) (encoded : Slice U8)
    (sliced : sf.Span.of span input = .ok (.Ok encoded)) :
    sf.payload.decode_payload input (.Display span) out = sf.payload.decode_display encoded out := by
  simp [sf.payload.decode_payload, sliced, branch_ok]

end HttpsigInterface

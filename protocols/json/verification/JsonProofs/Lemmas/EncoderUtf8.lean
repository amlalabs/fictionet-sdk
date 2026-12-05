module

public import FictionetProtoJson.Groups.encode_utf8_loop
public import FictionetProtoJson.Groups.encode_control_escape
public import JsonProofs.Lemmas.EncoderWriter

public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result
open fictionet_proto_json

private def octet (value : Nat) : U8 := U8.ofNatCore (value % 256) (by
  change value % 256 < 256
  omega)

private theorem octet_value {value : Nat} (fits : value < 256) : (octet value).val = value := by
  simp [octet, Nat.mod_eq_of_lt fits, U8.ofNatCore_val_eq]

private theorem and_value {ty : UScalarTy} (left right : UScalar ty) :
    (left &&& right).val = left.val &&& right.val := by
  change (left.bv &&& right.bv).toNat = _
  simp

private theorem or_value {ty : UScalarTy} (left right : UScalar ty) :
    (left ||| right).val = left.val ||| right.val := by
  change (left.bv ||| right.bv).toNat = _
  simp

private def continuation (scalar shift : Nat) : U8 :=
  octet (128 + (scalar / 2 ^ shift) % 64)

private def continuations (scalar : Nat) : Nat → List U8
  | 0 => []
  | count + 1 => continuation scalar (6 * count) :: continuations scalar count

private theorem continuations_length (scalar count : Nat) :
    (continuations scalar count).length = count := by
  induction count <;> simp_all [continuations]

private theorem continuation_spec (scalar shift : U32) (inRange : shift.val < 32) :
    (do
      let shifted ← scalar >>> shift
      let low ← lift (shifted &&& 63#u32)
      let byte ← lift (UScalar.cast .U8 low)
      lift (128#u8 ||| byte)) = ok (continuation scalar.val shift.val) := by
  obtain ⟨shifted, computed, shiftedVal, _⟩ := ok_value (U32.ShiftRight_spec scalar shift inRange)
  have low : (shifted &&& 63#u32).val = (scalar.val / 2 ^ shift.val) % 64 := by
    rw [and_value, shiftedVal, Nat.shiftRight_eq_div_pow]
    exact Nat.and_two_pow_sub_one_eq_mod _ 6
  have bound : (shifted &&& 63#u32).val ≤ UScalar.max .U8 := by
    rw [low, UScalar.max_UScalarTy_U8_eq, U8.max_eq]
    omega
  have byteVal := (WP.spec_ok _).mp (UScalar.cast_inBounds_spec .U8 (shifted &&& 63#u32) bound)
  simp only [computed, bind_ok, lift]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [or_value, byteVal, low, continuation, octet_value (by omega)]
  change 128 ||| ((scalar.val / 2 ^ shift.val) % 64) = _
  rw [Nat.or_comm, Nat.or_two_pow_eq_add_of_lt (n := 7) (by omega), Nat.add_comm]

private theorem utf8_loop_emission (scalar shift : U32) (count : Nat)
    (shiftVal : shift.val = 6 * count) (bounded : count ≤ 3)
    (original writer : encode.Writer) (back : encode.Writer → Slice U8)
    (limit : writer.position.val + count ≤ writer.bytes_max.val)
    (room : writer.position.val + count ≤ writer.output.length) :
    ∃ next, encode.utf8_loop original back scalar writer shift =
      ok (.Ok (), next, fun replacement => { original with output := back (writerRestore writer replacement) }) ∧
      WriterEmission writer next (continuations scalar.val count) := by
  induction count generalizing shift writer back with
  | zero =>
    have zero : shift = 0#u32 := UScalar.eq_of_val_eq (by simpa using shiftVal)
    exact ⟨writer, by rw [encode.utf8_loop]; simp [zero, writerRestore], WriterEmission.empty writer⟩
  | succ count ih =>
    have positive : shift ≠ 0#u32 := by intro zero; subst shift; simp at shiftVal
    obtain ⟨nextShift, subtract, subVal⟩ := ok_value
      (U32.sub_spec (x := shift) (y := 6#u32) (by scalar_tac))
    have nextVal : nextShift.val = 6 * count := by scalar_tac
    have computed := continuation_spec scalar nextShift (by omega)
    simp only [← Aeneas.Std.bind_assoc] at computed
    obtain ⟨written, wrote, bytes⟩ :=
      put_emission writer (continuation scalar.val nextShift.val) (by omega) (by omega)
    have ⟨position, length, maximum, _⟩ := bytes
    simp only [List.length_cons, List.length_nil, Nat.zero_add] at position
    obtain ⟨next, finished, suffix⟩ := ih nextShift nextVal (by omega) written
      (fun w => back (writerRestore writer w)) (by rw [maximum]; omega) (by omega)
    refine ⟨next, ?_, ?_⟩
    · rw [encode.utf8_loop]
      simp only [positive, ite_false, subtract, bind_ok]
      rw [← Aeneas.Std.bind_assoc, ← Aeneas.Std.bind_assoc, ← Aeneas.Std.bind_assoc, computed]
      simpa [wrote, core.result.Result.Insts.CoreOpsTry.branch, writerRestore] using finished
    · rw [nextVal] at bytes
      exact bytes.append suffix

private theorem utf8_form_emission (scalar : U32) :
    encode.utf8_form scalar = ok (if scalar.val ≤ 127 then (1#u32, 0#u8)
      else if scalar.val ≤ 2047 then (2#u32, 192#u8)
      else if scalar.val ≤ 65535 then (3#u32, 224#u8) else (4#u32, 240#u8)) := by
  have nonnegative : 0#u32 ≤ scalar := by scalar_tac
  rw [encode.utf8_form, ite_eq_left nonnegative]
  simp only [UScalar.le_equiv,
    show (127#u32).val = 127 from rfl, show (128#u32).val = 128 from rfl,
    show (2047#u32).val = 2047 from rfl, show (2048#u32).val = 2048 from rfl,
    show (65535#u32).val = 65535 from rfl]
  repeat' (split <;> try simp_all)
  all_goals omega

private theorem leading_spec (scalar shift : U32) (lead : U8) (bits prefixBits : Nat)
    (shiftBound : shift.val < 32)
    (lowBound : scalar.val / 2 ^ shift.val < 2 ^ bits)
    (castBound : scalar.val / 2 ^ shift.val < 256)
    (prefixed : lead.val = 2 ^ bits * prefixBits)
    (byteBound : lead.val + scalar.val / 2 ^ shift.val < 256) :
    (do
      let shifted ← scalar >>> shift
      let byte ← lift (UScalar.cast .U8 shifted)
      lift (lead ||| byte)) = ok (octet (lead.val + scalar.val / 2 ^ shift.val)) := by
  obtain ⟨shifted, computed, shiftedVal, _⟩ := ok_value (U32.ShiftRight_spec scalar shift shiftBound)
  rw [Nat.shiftRight_eq_div_pow] at shiftedVal
  have bound : shifted.val ≤ UScalar.max .U8 := by
    rw [UScalar.max_UScalarTy_U8_eq, U8.max_eq]
    omega
  have byteVal := (WP.spec_ok _).mp (UScalar.cast_inBounds_spec .U8 shifted bound)
  simp only [computed, bind_ok, lift]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [or_value, byteVal, shiftedVal, octet_value byteBound, prefixed]
  exact (Nat.two_pow_add_eq_or_of_lt lowBound prefixBits).symm

private theorem utf8_with_form (scalar width : U32) (lead : U8) (count bits prefixBits : Nat)
    (form : encode.utf8_form scalar = ok (width, lead))
    (widthVal : width.val = count + 1) (countBound : count ≤ 3)
    (lowBound : scalar.val / 2 ^ (6 * count) < 2 ^ bits)
    (castBound : scalar.val / 2 ^ (6 * count) < 256)
    (prefixed : lead.val = 2 ^ bits * prefixBits)
    (byteBound : lead.val + scalar.val / 2 ^ (6 * count) < 256) :
    Emits (encode.utf8 scalar)
      (octet (lead.val + scalar.val / 2 ^ (6 * count)) :: continuations scalar.val count) := by
  intro writer limit room
  simp only [List.length_cons, continuations_length] at limit room
  obtain ⟨widthTail, subtracted, subVal⟩ := ok_value
    (U32.sub_spec (x := width) (y := 1#u32) (by scalar_tac))
  have widthTailVal : widthTail.val = count := by scalar_tac
  obtain ⟨shift, multiplied, mulVal⟩ := ok_value
    (U32.mul_spec (x := widthTail) (y := 6#u32) (by scalar_tac))
  have shiftVal : shift.val = 6 * count := by scalar_tac
  have leading := leading_spec scalar shift lead bits prefixBits (by omega)
    (by rwa [shiftVal]) (by rwa [shiftVal]) prefixed (by rwa [shiftVal])
  rw [shiftVal] at leading
  simp only [← Aeneas.Std.bind_assoc] at leading
  obtain ⟨written, wrote, bytes⟩ := put_emission writer
    (octet (lead.val + scalar.val / 2 ^ (6 * count))) (by omega) (by omega)
  have ⟨position, length, maximum, _⟩ := bytes
  simp only [List.length_cons, List.length_nil, Nat.zero_add] at position
  let back := fun w => (writerRestore writer w).output
  obtain ⟨next, finished, suffix⟩ := utf8_loop_emission scalar shift count shiftVal countBound
    writer written back (by rw [maximum]; omega) (by omega)
  refine ⟨next, ?_, bytes.append suffix⟩
  have entered : encode.utf8 scalar writer = encode.utf8_loop writer back scalar written shift := by
    simp only [encode.utf8, form, bind_ok]
    dsimp only [uncurry]
    simp only [subtracted, bind_ok, multiplied]
    rw [← Aeneas.Std.bind_assoc, ← Aeneas.Std.bind_assoc, leading]
    simp [wrote, core.result.Result.Insts.CoreOpsTry.branch, back]
  rw [entered, finished]
  rfl

/-- UTF-8 payload for a scalar value, using the leading byte and six-bit
continuation groups in descending order of significance. -/
def utf8Bytes (scalar : Nat) : List U8 :=
  if scalar ≤ 127 then [octet scalar]
  else if scalar ≤ 2047 then octet (192 + scalar / 64) :: continuations scalar 1
  else if scalar ≤ 65535 then octet (224 + scalar / 4096) :: continuations scalar 2
  else octet (240 + scalar / 262144) :: continuations scalar 3

/-- Each translated UTF-8 emission agrees with the scalar's UTF-8 byte formula. -/
theorem utf8_emission (scalar : U32) (bound : scalar.val < 0x110000) :
    Emits (encode.utf8 scalar) (utf8Bytes scalar.val) := by
  have form := utf8_form_emission scalar
  by_cases ascii : scalar.val ≤ 127
  · simp only [utf8Bytes, ascii, ite_true]
    have result := utf8_with_form scalar 1#u32 0#u8 0 7 0 (by simpa [ascii] using form)
      (by decide) (by decide) (by simpa using Nat.lt_succ_of_le ascii)
      (by simpa using (show scalar.val < 256 by omega)) (by decide)
      (by simpa using (show scalar.val < 256 by omega))
    simpa [continuations] using result
  · simp only [utf8Bytes, ascii, ite_false]
    by_cases two : scalar.val ≤ 2047
    · rw [ite_eq_left two]
      exact utf8_with_form scalar 2#u32 192#u8 1 5 6 (by simpa [ascii, two] using form)
        (by decide) (by decide) (by change scalar.val / 64 < 32; omega)
        (by change scalar.val / 64 < 256; omega) (by decide)
        (by change 192 + scalar.val / 64 < 256; omega)
    · rw [ite_eq_right two]
      by_cases three : scalar.val ≤ 65535
      · rw [ite_eq_left three]
        exact utf8_with_form scalar 3#u32 224#u8 2 4 14 (by simpa [ascii, two, three] using form)
          (by decide) (by decide) (by change scalar.val / 4096 < 16; omega)
          (by change scalar.val / 4096 < 256; omega) (by decide)
          (by change 224 + scalar.val / 4096 < 256; omega)
      · rw [ite_eq_right three]
        exact utf8_with_form scalar 4#u32 240#u8 3 3 30 (by simpa [ascii, two, three] using form)
          (by decide) (by decide) (by change scalar.val / 262144 < 8; omega)
          (by change scalar.val / 262144 < 256; omega) (by decide)
          (by change 240 + scalar.val / 262144 < 256; omega)

/-- On Unicode scalars the byte formula is the UTF-8 encoding used by the
independent renderer. -/
theorem utf8Bytes_agrees (scalar : Char) :
    (utf8Bytes scalar.toNat).map (fun byte => UInt8.ofNat byte.val) =
      String.utf8EncodeChar scalar := by
  let code := scalar.toNat
  have valid : code.isValidChar := scalar.valid
  have bounded : code < 0x110000 := by rcases valid with h | ⟨_, h⟩ <;> omega
  change (utf8Bytes code).map _ = String.utf8EncodeChar scalar
  unfold String.utf8EncodeChar
  change (utf8Bytes code).map _ = (if code ≤ 127 then _ else if code ≤ 2047 then _ else _)
  have byte (value : Nat) : UInt8.ofNat (octet value).val = UInt8.ofNat value := by
    rw [octet, U8.ofNatCore_val_eq]
    exact UInt8.ofNat_mod_size
  by_cases ascii : code ≤ 127
  · dsimp only [code] at ascii ⊢
    simp [utf8Bytes, ascii, byte]
  · by_cases two : code ≤ 2047
    · have lead : code / 64 % 32 = code / 64 := Nat.mod_eq_of_lt (by omega)
      dsimp only [code] at ascii two lead ⊢
      simp [utf8Bytes, ascii, two, continuations, continuation, byte, lead, Nat.add_comm]
    · by_cases three : code ≤ 65535
      · have lead : code / 4096 % 16 = code / 4096 := Nat.mod_eq_of_lt (by omega)
        dsimp only [code] at ascii two three lead ⊢
        simp [utf8Bytes, ascii, two, three, continuations, continuation, byte, lead, Nat.add_comm]
      · have lead : code / 262144 % 8 = code / 262144 := Nat.mod_eq_of_lt (by omega)
        dsimp only [code] at ascii two three lead ⊢
        simp [utf8Bytes, ascii, two, three, continuations, continuation, byte, lead, Nat.add_comm]

private def hexOctet (digit : Nat) : U8 :=
  octet (if digit < 10 then 48 + digit else 87 + digit)

private def hexTable : Std.Array U8 16#usize :=
  Std.Array.make 16#usize [48#u8, 49#u8, 50#u8, 51#u8, 52#u8, 53#u8, 54#u8, 55#u8,
    56#u8, 57#u8, 97#u8, 98#u8, 99#u8, 100#u8, 101#u8, 102#u8]

private theorem hex_table : hexTable.val = (List.range 16).map hexOctet := by decide +kernel

private theorem hex_read (digit : U32) (within : digit.val < 16) :
    (do
      let index ← lift (UScalar.cast .Usize digit)
      Std.Array.index_usize hexTable index) = ok (hexOctet digit.val) := by
  obtain ⟨index, cast, value⟩ := ok_value
    (UScalar.cast_inBounds_spec .Usize digit (by scalar_tac))
  have inside : index.val < hexTable.val.length := by rw [hex_table, List.length_map, List.length_range, value]; exact within
  obtain ⟨byte, read, equal⟩ := ok_value (Std.Array.index_usize_spec hexTable index inside)
  have nth := congrArg (fun xs : List U8 => xs[index.val]?) hex_table
  simp only [List.getElem?_eq_getElem inside, List.getElem?_map, List.getElem?_range,
    show index.val < 16 by rwa [value], Option.map_some, Option.some.injEq] at nth
  rw [cast, bind_ok, read, equal, nth, value]

/-- A canonical long escape writes four lowercase hexadecimal digits, with
two leading zeroes for the JSON control range. -/
def controlEscapeBytes (scalar : Nat) : List U8 :=
  [92#u8, 117#u8, 48#u8, 48#u8, hexOctet (scalar / 16), hexOctet (scalar % 16)]

theorem controlEscapeBytes_values (scalar : Nat) (control : scalar < 32) :
    (controlEscapeBytes scalar).map (·.val) =
      [92, 117, 48, 48, 48 + scalar / 16,
        if scalar % 16 < 10 then 48 + scalar % 16 else 87 + scalar % 16] := by
  have high : scalar / 16 < 10 := by omega
  simp only [controlEscapeBytes, hexOctet, high, ite_true, List.map_cons, List.map_nil,
    show (92#u8).val = 92 from rfl, show (117#u8).val = 117 from rfl,
    show (48#u8).val = 48 from rfl]
  rw [octet_value (by omega), octet_value (by split <;> omega)]

theorem control_escape_emission (scalar : U32) (control : scalar.val < 32) :
    Emits (encode.control_escape scalar) (controlEscapeBytes scalar.val) := by
  intro writer limit room
  simp only [controlEscapeBytes, List.length_cons, List.length_nil] at limit room
  obtain ⟨shifted, shiftedByFour, shiftedVal, _⟩ := ok_value
    (U32.ShiftRight_IScalar_spec scalar (4#i32) (by decide) (by decide))
  have highVal : shifted.val = scalar.val / 16 := by
    rw [shiftedVal, Nat.shiftRight_eq_div_pow]
    rfl
  have lowVal : (scalar &&& 15#u32).val = scalar.val % 16 := by
    rw [and_value]
    exact Nat.and_two_pow_sub_one_eq_mod _ 4
  have high := hex_read shifted (by omega)
  have low := hex_read (scalar &&& 15#u32) (by omega)
  rw [highVal] at high
  rw [lowVal] at low
  obtain ⟨w1, put1, bytes1⟩ := put_emission writer 92#u8 (by omega) (by omega)
  have ⟨pos1, len1, max1, _⟩ := bytes1
  simp only [List.length_cons, List.length_nil, Nat.zero_add] at pos1
  obtain ⟨w2, put2, bytes2⟩ := put_emission w1 117#u8 (by rw [max1]; omega) (by omega)
  have ⟨pos2, len2, max2, _⟩ := bytes2
  simp only [List.length_cons, List.length_nil, Nat.zero_add] at pos2
  obtain ⟨w3, put3, bytes3⟩ := put_emission w2 48#u8 (by rw [max2, max1]; omega) (by omega)
  have ⟨pos3, len3, max3, _⟩ := bytes3
  simp only [List.length_cons, List.length_nil, Nat.zero_add] at pos3
  obtain ⟨w4, put4, bytes4⟩ := put_emission w3 48#u8 (by rw [max3, max2, max1]; omega) (by omega)
  have ⟨pos4, len4, max4, _⟩ := bytes4
  simp only [List.length_cons, List.length_nil, Nat.zero_add] at pos4
  obtain ⟨w5, put5, bytes5⟩ := put_emission w4 (hexOctet (scalar.val / 16))
    (by rw [max4, max3, max2, max1]; omega) (by omega)
  have ⟨pos5, len5, max5, _⟩ := bytes5
  simp only [List.length_cons, List.length_nil, Nat.zero_add] at pos5
  obtain ⟨next, put6, bytes6⟩ := put_emission w5 (hexOctet (scalar.val % 16))
    (by rw [max5, max4, max3, max2, max1]; omega) (by omega)
  refine ⟨next, ?_, ((((bytes1.append bytes2).append bytes3).append bytes4).append bytes5).append bytes6⟩
  simp [encode.control_escape, put1, put2, put3, put4, shiftedByFour,
    core.result.Result.Insts.CoreOpsTry.branch]
  simp only [lift, bind_ok, hexTable] at high low
  simp [lift, high, put5, low, put6, writerRestore]
  rfl

end JsonProtoSpec.Runtime

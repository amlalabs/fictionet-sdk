import Modbus.Witnesses.Fixtures
import Modbus.Facts.RoundTrip

open Wire

namespace ModbusReadSpec

def maskFields (data : Bytes) : Except Modbus.RequestError Modbus.Request :=
  match data with
  | [a1, a0, n1, n0, o1, o0] =>
      .ok (.maskWriteRegister (Modbus.be16 a1 a0) (Modbus.be16 n1 n0)
        (Modbus.be16 o1 o0))
  | _ => .error .lengthMismatch

def maskWrite (data : Bytes) : Except Modbus.RequestError Modbus.Request :=
  if 252 < data.length then .error .pduTooLong else maskFields data

theorem decode_mask_write (data : Bytes) :
    Modbus.decodeRequest (Wire.byte 22 :: data) = maskWrite data := by
  have heq : Modbus.decodeRequest (Wire.byte 22 :: data) =
      (match (if data.length + 1 > 253 then .error .pduTooLong
        else maskFields data : Except Modbus.RequestError Modbus.Request) with
      | .error e => .error e
      | .ok req => if req.staticAddressOk then .ok req else .error .addressOutOfRange) := by
    rfl
  rw [heq]
  by_cases hl : 252 < data.length
  · simp [maskWrite, hl, show 253 < data.length + 1 by omega]
  · simp only [maskWrite, hl, show ¬253 < data.length + 1 by omega, ↓reduceIte]
    match data with
    | [_, _, _, _, _, _] => rfl
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
      | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => rfl

#print axioms decode_mask_write

def request (fc : Nat) (address quantity : Nat) : Modbus.Request :=
  match fc with
  | 1 => .readCoils address quantity
  | 2 => .readDiscreteInputs address quantity
  | 3 => .readHoldingRegisters address quantity
  | _ => .readInputRegisters address quantity

def fields (fc : Nat) (address quantity : Nat) : Except Modbus.RequestError Modbus.Request :=
  if quantity = 0 then .error .quantityOutOfRange
  else if quantity > (if fc ≤ 2 then 2000 else 125) then .error .quantityOutOfRange
  else if address + quantity > 65536 then .error .addressOutOfRange
  else .ok (request fc address quantity)

theorem normal_address (fc address quantity : Nat) (pdu data : Bytes)
    (hfc : fc = 1 ∨ fc = 2 ∨ fc = 3 ∨ fc = 4) :
    Modbus.decodeNormal (request fc address quantity) pdu data =
      Modbus.decodeNormal (request fc 0 quantity) pdu data := by
  rcases hfc with rfl | rfl | rfl | rfl
  all_goals
    cases data with
    | nil => rfl
    | cons bc vals =>
      simp [Modbus.decodeNormal, request]
      all_goals split_ifs <;> try rfl
      all_goals cases h : Modbus.regsOf vals <;> simp

#print axioms normal_address

def singleFields (fc : Nat) (data : Bytes) : Except Modbus.RequestError Modbus.Request :=
  match data with
  | [a1, a0, v1, v0] =>
      let address := Modbus.be16 a1 a0
      let value := Modbus.be16 v1 v0
      if fc = 5 then
        if value = 65280 then .ok (.writeSingleCoil address true)
        else if value = 0 then .ok (.writeSingleCoil address false)
        else .error .illegalCoilValue
      else .ok (.writeSingleRegister address value)
  | _ => .error .lengthMismatch

def single (fc : Nat) (data : Bytes) : Except Modbus.RequestError Modbus.Request :=
  if 252 < data.length then .error .pduTooLong else singleFields fc data

theorem decode_single (fc : Nat) (hfc : fc = 5 ∨ fc = 6) (data : Bytes) :
    Modbus.decodeRequest (Wire.byte fc :: data) = single fc data := by
  have heq : Modbus.decodeRequest (Wire.byte fc :: data) =
      (match (if data.length + 1 > 253 then .error .pduTooLong
        else singleFields fc data : Except Modbus.RequestError Modbus.Request) with
      | .error e => .error e
      | .ok req => if req.staticAddressOk then .ok req else .error .addressOutOfRange) := by
    rcases hfc with rfl | rfl <;> rfl
  rw [heq]
  by_cases hl : 252 < data.length
  · simp [single, hl, show 253 < data.length + 1 by omega]
  · simp only [single, hl, show ¬253 < data.length + 1 by omega, ↓reduceIte]
    match data with
    | [a1, a0, v1, v0] =>
      simp [singleFields, Modbus.Request.staticAddressOk]
      split_ifs <;> rfl
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      simp [singleFields]

#print axioms decode_single

def emptyRequest (fc : Nat) : Modbus.Request :=
  match fc with
  | 7 => .readExceptionStatus
  | 11 => .getCommEventCounter
  | 12 => .getCommEventLog
  | _ => .reportServerId

def emptyFields (fc : Nat) (data : Bytes) : Except Modbus.RequestError Modbus.Request :=
  if data = [] then .ok (emptyRequest fc) else .error .lengthMismatch

def empty (fc : Nat) (data : Bytes) : Except Modbus.RequestError Modbus.Request :=
  if 252 < data.length then .error .pduTooLong else emptyFields fc data

theorem decode_empty (fc : Nat)
    (hfc : fc = 7 ∨ fc = 11 ∨ fc = 12 ∨ fc = 17) (data : Bytes) :
    Modbus.decodeRequest (Wire.byte fc :: data) = empty fc data := by
  have heq : Modbus.decodeRequest (Wire.byte fc :: data) =
      (match (if data.length + 1 > 253 then .error .pduTooLong
        else emptyFields fc data : Except Modbus.RequestError Modbus.Request) with
      | .error e => .error e
      | .ok req => if req.staticAddressOk then .ok req else .error .addressOutOfRange) := by
    rcases hfc with rfl | rfl | rfl | rfl <;> rfl
  rw [heq]
  rcases hfc with rfl | rfl | rfl | rfl
  all_goals
    by_cases hl : 252 < data.length
    · simp [empty, hl, show 253 < data.length + 1 by omega]
    · simp only [empty, hl, show ¬253 < data.length + 1 by omega, ↓reduceIte]
      by_cases hz : data = []
      · simp [emptyFields, hz, emptyRequest, Modbus.Request.staticAddressOk]
      · simp [emptyFields, hz]

#print axioms decode_empty

def fifoFields (data : Bytes) : Except Modbus.RequestError Modbus.Request :=
  match data with
  | [p1, p0] => .ok (.readFifoQueue (Modbus.be16 p1 p0))
  | _ => .error .lengthMismatch

def fifo (data : Bytes) : Except Modbus.RequestError Modbus.Request :=
  if 252 < data.length then .error .pduTooLong else fifoFields data

theorem decode_fifo (data : Bytes) :
    Modbus.decodeRequest (Wire.byte 24 :: data) = fifo data := by
  have heq : Modbus.decodeRequest (Wire.byte 24 :: data) =
      (match (if data.length + 1 > 253 then .error .pduTooLong
        else fifoFields data : Except Modbus.RequestError Modbus.Request) with
      | .error e => .error e
      | .ok req => if req.staticAddressOk then .ok req else .error .addressOutOfRange) := by
    rfl
  rw [heq]
  by_cases hl : 252 < data.length
  · simp [fifo, hl, show 253 < data.length + 1 by omega]
  · simp only [fifo, hl, show ¬253 < data.length + 1 by omega, ↓reduceIte]
    match data with
    | [p1, p0] => simp [fifoFields, Modbus.Request.staticAddressOk]
    | [] | [_] | [_, _, _] | _ :: _ :: _ :: _ :: _ => simp [fifoFields]

#print axioms decode_fifo

def meiFields (data : Bytes) : Except Modbus.RequestError Modbus.Request :=
  match data with
  | mei :: rest =>
      if mei.val = 13 then .ok (.canopenGeneralReference rest)
      else if mei.val = 14 then
        match rest with
        | [code, obj] =>
            match Modbus.ReadDevIdCode.ofNat? code.val with
            | some c => .ok (.readDeviceIdentification c obj.val)
            | none => .error .illegalReadDevIdCode
        | _ => .error .devIdLengthMismatch
      else .error .reservedMeiType
  | [] => .error .lengthMismatch

def mei (data : Bytes) : Except Modbus.RequestError Modbus.Request :=
  if 252 < data.length then .error .pduTooLong else meiFields data

theorem decode_mei (data : Bytes) :
    Modbus.decodeRequest (Wire.byte 43 :: data) = mei data := by
  have heq : Modbus.decodeRequest (Wire.byte 43 :: data) =
      (match (if data.length + 1 > 253 then .error .pduTooLong
        else meiFields data : Except Modbus.RequestError Modbus.Request) with
      | .error e => .error e
      | .ok req => if req.staticAddressOk then .ok req else .error .addressOutOfRange) := by
    rfl
  rw [heq]
  by_cases hl : 252 < data.length
  · simp [mei, hl, show 253 < data.length + 1 by omega]
  · simp only [mei, hl, show ¬253 < data.length + 1 by omega, ↓reduceIte]
    cases data with
    | nil => simp [meiFields]
    | cons b rest =>
      simp only [meiFields]
      split_ifs <;> try simp [Modbus.Request.staticAddressOk]
      match rest with
      | [code, obj] =>
        simp only
        cases Modbus.ReadDevIdCode.ofNat? code.val <;> simp
      | [] | [_] | _ :: _ :: _ :: _ => simp

#print axioms decode_mei

def diagnosticFields (data : Bytes) : Except Modbus.RequestError Modbus.Request :=
  match data with
  | s1 :: s0 :: rest =>
      match Modbus.DiagSub.ofCode? (Modbus.be16 s1 s0) with
      | none => .error .reservedSubfunction
      | some sub =>
          match Modbus.decodeDiagData sub rest with
          | some request => .ok (.diagnostics request)
          | none => .error (.illegalDiagnosticData sub)
  | _ => .error .lengthMismatch

def diagnostic (data : Bytes) : Except Modbus.RequestError Modbus.Request :=
  if 252 < data.length then .error .pduTooLong else diagnosticFields data

theorem decode_diagnostic (data : Bytes) :
    Modbus.decodeRequest (Wire.byte 8 :: data) = diagnostic data := by
  have heq : Modbus.decodeRequest (Wire.byte 8 :: data) =
      (match (if data.length + 1 > 253 then .error .pduTooLong
        else diagnosticFields data : Except Modbus.RequestError Modbus.Request) with
      | .error e => .error e
      | .ok req => if req.staticAddressOk then .ok req else .error .addressOutOfRange) := by
    rfl
  rw [heq]
  by_cases hl : 252 < data.length
  · simp [diagnostic, hl, show 253 < data.length + 1 by omega]
  · simp only [diagnostic, hl, show ¬253 < data.length + 1 by omega, ↓reduceIte]
    match data with
    | s1 :: s0 :: rest =>
      simp only [diagnosticFields]
      cases Modbus.DiagSub.ofCode? (Modbus.be16 s1 s0) with
      | none => rfl
      | some sub =>
        cases hdata : Modbus.decodeDiagData sub rest <;>
          simp [hdata, Modbus.Request.staticAddressOk]
    | [] | [_] => rfl

#print axioms decode_diagnostic

def read (fc : Nat) (data : Bytes) : Except Modbus.RequestError Modbus.Request :=
  if data.length > 252 then .error .pduTooLong
  else match data with
  | [a1, a0, q1, q0] => fields fc (Modbus.be16 a1 a0) (Modbus.be16 q1 q0)
  | _ => .error .lengthMismatch

theorem decode_read (fc : Wire.Byte) (hfc : fc.val = 1 ∨ fc.val = 2 ∨ fc.val = 3 ∨ fc.val = 4)
    (data : Bytes) : Modbus.decodeRequest (fc :: data) = read fc.val data := by
  have heq : Modbus.decodeRequest (fc :: data) =
      (match (if data.length + 1 > 253 then .error .pduTooLong
        else match data with
        | [a1, a0, q1, q0] =>
            if 1 ≤ Modbus.be16 q1 q0 ∧ Modbus.be16 q1 q0 ≤ (if fc.val ≤ 2 then 2000 else 125)
            then .ok (request fc.val (Modbus.be16 a1 a0) (Modbus.be16 q1 q0))
            else .error .quantityOutOfRange
        | _ => .error .lengthMismatch : Except Modbus.RequestError Modbus.Request) with
      | .error e => .error e
      | .ok q => if q.staticAddressOk then .ok q else .error .addressOutOfRange) := by
    have hb : fc = Wire.byte fc.val := (Wire.byte_val_self fc).symm
    rcases hfc with hfc | hfc | hfc | hfc
    all_goals rw [hfc] at hb; rw [hb]; rfl
  rw [heq]
  by_cases hl : 252 < data.length
  · simp [show 253 < data.length + 1 by omega, read, hl]
  · simp only [show ¬253 < data.length + 1 by omega, ↓reduceIte]
    match data with
    | [a1, a0, q1, q0] =>
        rcases hfc with hfc | hfc | hfc | hfc
        all_goals
          simp only [hfc]
          simp only [read, fields, request, Modbus.Request.staticAddressOk,
            List.length_cons, List.length_nil]
          split_ifs <;> simp_all; try omega
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
        simp only [read, hl, ↓reduceIte]

#print axioms decode_read

theorem fields_result {fc a q : Nat} {r : Modbus.Request} (h : fields fc a q = .ok r) :
    r = request fc a q := by
  unfold fields at h
  split_ifs at h <;> cases h <;> rfl

theorem fields_bounds {fc a q : Nat} {r : Modbus.Request} (h : fields fc a q = .ok r) :
    a < 65536 ∧ q < 65536 := by
  unfold fields at h
  split_ifs at h <;> omega

theorem canonical (fc a q : Nat) (hfc : fc = 1 ∨ fc = 2 ∨ fc = 3 ∨ fc = 4) :
    Modbus.encodeRequest (request fc a q) = Wire.byte fc :: (beBytes 2 a ++ beBytes 2 q) := by
  rcases hfc with rfl | rfl | rfl | rfl <;> rfl

theorem read_encoded (fc a q : Nat) (ha : a < 65536) (hq : q < 65536) :
    read fc (beBytes 2 a ++ beBytes 2 q) = fields fc a q := by
  unfold read
  simp only [List.length_append, length_beBytes, show ¬(2 + 2 > 252) by omega, ↓reduceIte]
  change fields fc (beNat (beBytes 2 a)) (beNat (beBytes 2 q)) = _
  rw [beNat_beBytes, beNat_beBytes,
    Nat.mod_eq_of_lt (by simpa using ha), Nat.mod_eq_of_lt (by simpa using hq)]

theorem decode_encoded (fc a q : Nat) (hfc : fc = 1 ∨ fc = 2 ∨ fc = 3 ∨ fc = 4)
    (ha : a < 65536) (hq : q < 65536) :
    Modbus.decodeRequest (Modbus.encodeRequest (request fc a q)) = fields fc a q := by
  have hb : (Wire.byte fc).val = fc := by
    rw [byte_val]; exact Nat.mod_eq_of_lt (by rcases hfc with rfl | rfl | rfl | rfl <;> decide)
  rw [canonical fc a q hfc, decode_read _ (by simpa only [hb] using hfc), hb]
  exact read_encoded fc a q ha hq

theorem fields_complete (fc a q : Nat) (hfc : fc = 1 ∨ fc = 2 ∨ fc = 3 ∨ fc = 4)
    (h : ∃ bytes, Modbus.EncodesRequest (request fc a q) bytes) :
    fields fc a q = .ok (request fc a q) := by
  obtain ⟨bytes, h⟩ := h
  rcases hfc with rfl | rfl | rfl | rfl
  · have hv := Modbus.RoundTrip.decodeRequest_valid (q := .readCoils a q) h
    obtain ⟨⟨_, hmin, hmax⟩, haddr⟩ := hv
    simp only [Modbus.Request.staticAddressOk, decide_eq_true_eq] at haddr
    simp [fields, show q ≠ 0 by omega, show ¬2000 < q by omega,
      show ¬65536 < a + q by omega]
  · have hv := Modbus.RoundTrip.decodeRequest_valid (q := .readDiscreteInputs a q) h
    obtain ⟨⟨_, hmin, hmax⟩, haddr⟩ := hv
    simp only [Modbus.Request.staticAddressOk, decide_eq_true_eq] at haddr
    simp [fields, show q ≠ 0 by omega, show ¬2000 < q by omega,
      show ¬65536 < a + q by omega]
  · have hv := Modbus.RoundTrip.decodeRequest_valid (q := .readHoldingRegisters a q) h
    obtain ⟨⟨_, hmin, hmax⟩, haddr⟩ := hv
    simp only [Modbus.Request.staticAddressOk, decide_eq_true_eq] at haddr
    simp [fields, show q ≠ 0 by omega, show ¬125 < q by omega,
      show ¬65536 < a + q by omega]
  · have hv := Modbus.RoundTrip.decodeRequest_valid (q := .readInputRegisters a q) h
    obtain ⟨⟨_, hmin, hmax⟩, haddr⟩ := hv
    simp only [Modbus.Request.staticAddressOk, decide_eq_true_eq] at haddr
    simp [fields, show q ≠ 0 by omega, show ¬125 < q by omega,
      show ¬65536 < a + q by omega]

open Modbus

private theorem tail_bits (b : Modbus.Byte) (r : Nat) (hr : 1 ≤ r ∧ r ≤ 8) :
    ((bitsOfByte b).drop r).all (· == false) =
      (if r % 8 = 0 then true else decide (b.val / 2 ^ (r % 8) = 0)) := by
  rcases hr with ⟨hlo, hhi⟩
  have hb := Wire.val_lt b
  have cases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;>
    subst r <;> simp [bitsOfByte, bitOf, List.range, List.range.loop] <;>
      apply Bool.eq_iff_iff.mpr <;>
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] <;>
      simp <;> omega

private theorem unpack_length (bs : Modbus.Bytes) : (unpackBits bs).length = 8 * bs.length := by
  induction bs with
  | nil => simp [unpackBits]
  | cons b bs ih =>
      simp [unpackBits, bitsOfByte] at ih ⊢
      omega

private theorem padding_last (pre : Modbus.Bytes) (last : Modbus.Byte) (r : Nat)
    (hr : 1 ≤ r ∧ r ≤ 8) :
    paddingZero (pre ++ [last]) (8 * pre.length + r) =
      (if r % 8 = 0 then true else decide (last.val / 2 ^ (r % 8) = 0)) := by
  rw [paddingZero, unpackBits, List.flatMap_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [← unpackBits]
  rw [← unpack_length pre]
  simp only [List.drop_append, Nat.add_sub_cancel_left]
  rw [List.drop_eq_nil_of_le (by omega)]
  simp only [List.nil_append]
  exact tail_bits last r hr

theorem padding_equiv (vals : Modbus.Bytes) (quantity : Nat)
    (hlen : vals.length = (quantity + 7) / 8) (hpositive : quantity > 0) :
    paddingZero vals quantity =
      (if quantity % 8 = 0 then true else
        match vals.getLast? with
        | none => true
        | some last => decide (last.val / 2 ^ (quantity % 8) = 0)) := by
  have hnonempty : vals ≠ [] := by
    intro hempty
    simp [hempty] at hlen
    omega
  let pre := vals.dropLast
  let last := vals.getLast hnonempty
  have hsplit : pre ++ [last] = vals := List.dropLast_concat_getLast hnonempty
  have hpre : pre.length + 1 = vals.length := by
    dsimp [pre]
    simp [List.length_dropLast]
    omega
  let r := quantity - 8 * pre.length
  have hr : 1 ≤ r ∧ r ≤ 8 := by
    dsimp [r]
    omega
  have hq : quantity = 8 * pre.length + r := by
    dsimp [r]
    omega
  have hmod : r % 8 = quantity % 8 := by omega
  have hlast : vals.getLast? = some last := by
    rw [← hsplit]
    exact List.getLast?_concat
  calc
    paddingZero vals quantity = paddingZero (pre ++ [last]) (8 * pre.length + r) := by rw [hsplit, hq]
    _ = if r % 8 = 0 then true else decide (last.val / 2 ^ (r % 8) = 0) := padding_last pre last r hr
    _ = if quantity % 8 = 0 then true else
          match vals.getLast? with
          | none => true
          | some final => decide (final.val / 2 ^ (quantity % 8) = 0) := by
            rw [hmod, hlast]

theorem regs_words : (vals : Modbus.Bytes) → vals.length % 2 = 0 →
    regsOf vals = some (Wire.words16 vals)
  | [], _ => by rfl
  | [a], heven => by simp at heven
  | a :: b :: rest, heven => by
      have hrest : rest.length % 2 = 0 := by simp at heven; omega
      simp [regsOf, Wire.words16, regs_words rest hrest, be16, Wire.beNat]

theorem getLast_drop_two (vals : Modbus.Bytes) (hne : vals.drop 2 ≠ []) :
    vals.getLast? = (vals.drop 2).getLast? := by
  conv_lhs => rw [← List.take_append_drop 2 vals]
  exact List.getLast?_append_of_ne_nil _ hne

theorem bit_padding_match (q : Nat) (fc bc : Modbus.Byte) (vals : Modbus.Bytes)
    (hlen : vals.length = (q + 7) / 8) :
    (if q % 8 = 0 then true else
      match (fc :: bc :: vals).getLast? with
      | none => true
      | some last => decide (last.val / 2 ^ (q % 8) = 0)) =
      Modbus.paddingZero vals q := by
  by_cases hq : q = 0
  · have hv : vals = [] := by
      have hz : vals.length = 0 := by simpa [hq] using hlen
      exact List.length_eq_zero_iff.mp hz
    simp [hq, hv, Modbus.paddingZero, Modbus.unpackBits]
  · have hp := padding_equiv vals q hlen (by omega)
    rw [hp]
    by_cases hm : q % 8 = 0
    · simp [hm]
    · have hv : vals ≠ [] := by
        intro he
        simp [he] at hlen
        omega
      have hl := getLast_drop_two (fc :: bc :: vals) (by simpa using hv)
      simp only [hm, ↓reduceIte]
      rw [hl]
      rfl

#print axioms decode_encoded
#print axioms fields_complete

end ModbusReadSpec

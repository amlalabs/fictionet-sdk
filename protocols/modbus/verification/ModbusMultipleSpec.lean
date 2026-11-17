import ModbusReadSpec

open Wire

/-! Write Multiple Coils (15) and Write Multiple Registers (16) requests
([APP] 6.11, 6.12): the request decoder's rules for these two functions,
restated in the order the translated reader checks them. Spec-only. -/

namespace ModbusMultipleSpec

/-- The largest quantity: 0x07B0 coils, 0x007B registers. -/
def limit (fc : Nat) : Nat := if fc = 15 then 1968 else 123

/-- The byte count a quantity implies: N packed bits, or 2 x N bytes. -/
def count (fc q : Nat) : Nat := if fc = 15 then Modbus.ceil8 q else 2 * q

/-- The request the data carries once every check has passed. -/
def request (fc a q : Nat) (vals : Bytes) : Modbus.Request :=
  if fc = 15 then .writeMultipleCoils a ((Modbus.unpackBits vals).take q)
  else .writeMultipleRegisters a (Wire.words16 vals)

/-- The checks in reader order: PDU limit, field presence, quantity, byte
count, implied length, address span. -/
def multiple (fc : Nat) (data : Bytes) : Except Modbus.RequestError Modbus.Request :=
  if 252 < data.length then .error .pduTooLong else
  match data with
  | a1 :: a0 :: q1 :: q0 :: bc :: vals =>
      let a := Modbus.be16 a1 a0
      let q := Modbus.be16 q1 q0
      if q = 0 then .error .quantityOutOfRange
      else if q > limit fc then .error .quantityOutOfRange
      else if bc.val ≠ count fc q then .error .byteCountMismatch
      else if data.length ≠ 5 + bc.val then .error .lengthMismatch
      else if a + q > 65536 then .error .addressOutOfRange
      else .ok (request fc a q vals)
  | _ => .error .lengthMismatch

/-- The two branches of `decodeRequestFields`, verbatim. -/
def coilFields (data : Bytes) : Except Modbus.RequestError Modbus.Request :=
  match data with
  | a1 :: a0 :: q1 :: q0 :: bc :: vals =>
      let q := Modbus.be16 q1 q0
      if ¬ (1 ≤ q ∧ q ≤ 0x07B0) then .error .quantityOutOfRange
      else if bc.val ≠ Modbus.ceil8 q then .error .byteCountMismatch
      else if vals.length ≠ bc.val then .error .lengthMismatch
      else .ok (.writeMultipleCoils (Modbus.be16 a1 a0) ((Modbus.unpackBits vals).take q))
  | _ => .error .lengthMismatch

def registerFields (data : Bytes) : Except Modbus.RequestError Modbus.Request :=
  match data with
  | a1 :: a0 :: q1 :: q0 :: bc :: vals =>
      let q := Modbus.be16 q1 q0
      if ¬ (1 ≤ q ∧ q ≤ 0x007B) then .error .quantityOutOfRange
      else if bc.val ≠ 2 * q then .error .byteCountMismatch
      else if vals.length ≠ bc.val then .error .lengthMismatch
      else match Modbus.regsOf vals with
        | some vs => .ok (.writeMultipleRegisters (Modbus.be16 a1 a0) vs)
        | none => .error .lengthMismatch
  | _ => .error .lengthMismatch

private def after (r : Except Modbus.RequestError Modbus.Request) :
    Except Modbus.RequestError Modbus.Request :=
  match r with
  | .error e => .error e
  | .ok req => if req.staticAddressOk then .ok req else .error .addressOutOfRange

private theorem unpack_length (bs : Bytes) : (Modbus.unpackBits bs).length = 8 * bs.length := by
  induction bs with
  | nil => simp [Modbus.unpackBits]
  | cons b bs ih =>
      simp [Modbus.unpackBits, Modbus.bitsOfByte] at ih ⊢
      omega

private theorem words_length : (vals : Bytes) → (Wire.words16 vals).length = (vals.length + 1) / 2
  | [] => rfl
  | [_] => by simp [Wire.words16]
  | _ :: _ :: rest => by
      simp only [Wire.words16, List.length_cons, words_length rest]
      omega

theorem decode_multiple (fc : Nat) (hfc : fc = 15 ∨ fc = 16) (data : Bytes) :
    Modbus.decodeRequest (Wire.byte fc :: data) = multiple fc data := by
  have heq : Modbus.decodeRequest (Wire.byte fc :: data) =
      after (if data.length + 1 > 253 then .error .pduTooLong
        else if fc = 15 then coilFields data else registerFields data) := by
    rcases hfc with rfl | rfl <;> rfl
  rw [heq]
  by_cases hl : 252 < data.length
  · simp [after, multiple, hl, show 253 < data.length + 1 by omega]
  · simp only [multiple, hl, show ¬253 < data.length + 1 by omega, ↓reduceIte]
    match data with
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] =>
        rcases hfc with rfl | rfl <;> rfl
    | a1 :: a0 :: q1 :: q0 :: bc :: vals =>
        simp only [List.length_cons]
        rcases hfc with rfl | rfl
        · simp only [↓reduceIte, coilFields, limit, count]
          by_cases hq0 : Modbus.be16 q1 q0 = 0
          · simp [after, hq0]
          by_cases hq : Modbus.be16 q1 q0 > 1968
          · simp [after, hq0, hq, show ¬ Modbus.be16 q1 q0 ≤ 1968 by omega]
          by_cases hc : bc.val ≠ Modbus.ceil8 (Modbus.be16 q1 q0)
          · simp [after, hq0, hq, hc, show 1 ≤ Modbus.be16 q1 q0 by omega,
              show Modbus.be16 q1 q0 ≤ 1968 by omega]
          by_cases hn : vals.length ≠ bc.val
          · simp [after, hq0, hq, hc, hn, show 1 ≤ Modbus.be16 q1 q0 by omega,
              show Modbus.be16 q1 q0 ≤ 1968 by omega, show vals.length + 5 ≠ 5 + bc.val by omega]
          have htake : ((Modbus.unpackBits vals).take (Modbus.be16 q1 q0)).length =
              Modbus.be16 q1 q0 := by
            rw [List.length_take, unpack_length]
            simp only [Modbus.ceil8] at hc
            omega
          simp [after, hq0, hq, hc, hn, show 1 ≤ Modbus.be16 q1 q0 by omega,
            show Modbus.be16 q1 q0 ≤ 1968 by omega, show vals.length + 5 = 5 + bc.val by omega,
            Modbus.Request.staticAddressOk, htake, request]
          split_ifs <;> first | rfl | omega
        · simp only [show ¬ (16 = 15) by decide, ↓reduceIte, registerFields, limit, count]
          by_cases hq0 : Modbus.be16 q1 q0 = 0
          · simp [after, hq0]
          by_cases hq : Modbus.be16 q1 q0 > 123
          · simp [after, hq0, hq, show ¬ Modbus.be16 q1 q0 ≤ 123 by omega]
          by_cases hc : bc.val ≠ 2 * Modbus.be16 q1 q0
          · simp [after, hq0, hq, hc, show 1 ≤ Modbus.be16 q1 q0 by omega,
              show Modbus.be16 q1 q0 ≤ 123 by omega]
          by_cases hn : vals.length ≠ bc.val
          · simp [after, hq0, hq, hc, hn, show 1 ≤ Modbus.be16 q1 q0 by omega,
              show Modbus.be16 q1 q0 ≤ 123 by omega, show vals.length + 5 ≠ 5 + bc.val by omega]
          have hregs := ModbusReadSpec.regs_words vals (by omega)
          have hwl : (Wire.words16 vals).length = Modbus.be16 q1 q0 := by
            rw [words_length]; omega
          simp [after, hq0, hq, hc, hn, show 1 ≤ Modbus.be16 q1 q0 by omega,
            show Modbus.be16 q1 q0 ≤ 123 by omega, show vals.length + 5 = 5 + bc.val by omega,
            hregs, Modbus.Request.staticAddressOk, hwl, request]
          split_ifs <;> first | rfl | omega

#print axioms decode_multiple

end ModbusMultipleSpec

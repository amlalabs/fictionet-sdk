import ModbusProtoSpec

open Wire

namespace ModbusReadSpec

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

end ModbusReadSpec

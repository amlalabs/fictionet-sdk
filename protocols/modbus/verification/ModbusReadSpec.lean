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
  · have hv := Modbus.Interface.decodeRequest_valid h (q := Spec.Request.readCoils a q) rfl
    obtain ⟨⟨_, hmin, hmax⟩, haddr⟩ := hv
    simp only [Spec.Request.staticAddressOk] at haddr
    simp [fields, show q ≠ 0 by omega, show ¬2000 < q by omega,
      show ¬65536 < a + q by omega]
  · have hv := Modbus.Interface.decodeRequest_valid h (q := Spec.Request.readDiscreteInputs a q) rfl
    obtain ⟨⟨_, hmin, hmax⟩, haddr⟩ := hv
    simp only [Spec.Request.staticAddressOk] at haddr
    simp [fields, show q ≠ 0 by omega, show ¬2000 < q by omega,
      show ¬65536 < a + q by omega]
  · have hv := Modbus.Interface.decodeRequest_valid h (q := Spec.Request.readHoldingRegisters a q) rfl
    obtain ⟨⟨_, hmin, hmax⟩, haddr⟩ := hv
    simp only [Spec.Request.staticAddressOk] at haddr
    simp [fields, show q ≠ 0 by omega, show ¬125 < q by omega,
      show ¬65536 < a + q by omega]
  · have hv := Modbus.Interface.decodeRequest_valid h (q := Spec.Request.readInputRegisters a q) rfl
    obtain ⟨⟨_, hmin, hmax⟩, haddr⟩ := hv
    simp only [Spec.Request.staticAddressOk] at haddr
    simp [fields, show q ≠ 0 by omega, show ¬125 < q by omega,
      show ¬65536 < a + q by omega]

#print axioms decode_encoded
#print axioms fields_complete

end ModbusReadSpec

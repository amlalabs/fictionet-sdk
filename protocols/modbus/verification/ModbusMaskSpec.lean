import ModbusReadSpec

open Wire


namespace ModbusMaskSpec

def request (a n o : Nat) : Modbus.Request := .maskWriteRegister a n o
def response (a n o : Nat) : Modbus.Response := .normal (.maskWriteRegister a n o)

theorem canonical (a n o : Nat) :
    Modbus.encodeRequest (request a n o) =
      byte 22 :: (beBytes 2 a ++ (beBytes 2 n ++ beBytes 2 o)) := rfl

theorem decoded (a n o : Nat) (ha : a < 65536) (hn : n < 65536) (ho : o < 65536) :
    Modbus.EncodesRequest (request a n o) (Modbus.encodeRequest (request a n o)) := by
  unfold Modbus.EncodesRequest
  rw [show Modbus.encodeRequest (request a n o) =
    byte 22 :: (beBytes 2 a ++ beBytes 2 n ++ beBytes 2 o) from rfl,
    ModbusReadSpec.decode_mask_write]
  unfold ModbusReadSpec.maskWrite
  simp only [List.length_append, length_beBytes, show ¬252 < 2 + 2 + 2 by omega, ↓reduceIte]
  change Except.ok (Modbus.Request.maskWriteRegister (beNat (beBytes 2 a))
    (beNat (beBytes 2 n)) (beNat (beBytes 2 o))) = _
  rw [beNat_beBytes, beNat_beBytes, beNat_beBytes,
    Nat.mod_eq_of_lt (by simpa using ha), Nat.mod_eq_of_lt (by simpa using hn),
    Nat.mod_eq_of_lt (by simpa using ho)]
  rfl

theorem request_bounds (a n o : Nat)
    (h : ∃ b, Modbus.EncodesRequest (request a n o) b) :
    a < 65536 ∧ n < 65536 ∧ o < 65536 := by
  obtain ⟨b, h⟩ := h
  exact (Modbus.Interface.decodeRequest_valid h
    (q := Spec.Request.maskWriteRegister a n o) rfl).1

theorem padding (a n o : Nat) :
    Modbus.RequestPaddingZero (Modbus.encodeRequest (request a n o)) := by
  change (byte 22).val = 15 → _
  intro h
  change 22 = 15 at h
  omega

theorem normal_decoded (a n o : Nat) (ha : a < 65536) (hn : n < 65536) (ho : o < 65536) :
    Modbus.EncodesResponse (request a n o) (response a n o)
      (Modbus.encodeRequest (request a n o)) := by
  have hd := decoded a n o ha hn ho
  unfold Modbus.EncodesRequest at hd
  unfold Modbus.EncodesResponse
  refine ⟨?_, trivial⟩
  unfold Modbus.decodeResponse
  rw [hd]
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  change (if 7 > 253 then _ else if (byte 22).val = 22 then _ else _) = _
  simp only [show ¬7 > 253 by decide, show (byte 22).val = 22 from rfl, ↓reduceIte]
  change (Except.map Modbus.Response.normal
    (if Modbus.encodeRequest (request a n o) = Modbus.encodeRequest (request a n o)
      then Except.ok (Modbus.NormalResponse.maskWriteRegister a n o)
      else Except.error Modbus.ResponseError.echoMismatch)) = _
  simp only [↓reduceIte]
  rfl

private theorem normal_mask_only (q : Modbus.Request) (a n o : Nat) (b d : Bytes)
    (h : Modbus.decodeNormal q b d = .ok (.maskWriteRegister a n o)) :
    q = request a n o ∧ b = Modbus.encodeRequest q := by
  cases q <;> simp only [Modbus.decodeNormal] at h
  all_goals repeat' split at h
  all_goals simp_all [request]
  unfold Modbus.decodeDiagResponse at h
  repeat' split at h
  all_goals simp_all

theorem normal_only (q : Modbus.Request) (a n o : Nat) (b : Bytes)
    (h : Modbus.EncodesResponse q (response a n o) b) :
    q = request a n o ∧ b = Modbus.encodeRequest q := by
  replace h := h.1
  unfold Modbus.decodeResponse at h
  cases hd : Modbus.decodeRequest (Modbus.encodeRequest q) with
  | error e => simp [hd] at h
  | ok decoded =>
    simp only [hd] at h
    by_cases hq : decoded = q
    · simp only [hq, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases b with
      | nil => cases h
      | cons fc data =>
        by_cases hl : (fc :: data).length > Modbus.maxPduLength
        · simp only [hl, ↓reduceIte] at h
          cases h
        simp only [hl, ↓reduceIte] at h
        by_cases hf : fc.val = q.functionCode
        · simp only [hf, ↓reduceIte] at h
          have hn : Modbus.decodeNormal q (fc :: data) data =
              .ok (.maskWriteRegister a n o) := by
            cases he : Modbus.decodeNormal q (fc :: data) data <;>
              simp_all [Except.map, response]
          exact normal_mask_only q a n o _ _ hn
        · simp only [hf, ↓reduceIte] at h
          repeat' split at h
          all_goals simp_all [response]
    · simp [hq] at h

theorem normal_bounds (q : Modbus.Request) (a n o : Nat) (b : Bytes)
    (h : Modbus.EncodesResponse q (response a n o) b) :
    a < 65536 ∧ n < 65536 ∧ o < 65536 := by
  obtain ⟨rfl, _⟩ := normal_only q a n o b h
  replace h := h.1
  unfold Modbus.decodeResponse at h
  cases hd : Modbus.decodeRequest (Modbus.encodeRequest (request a n o)) with
  | error e => simp [hd] at h
  | ok decoded =>
    by_cases hq : decoded = request a n o
    · exact request_bounds a n o ⟨_, hd.trans (congrArg Except.ok hq)⟩
    · simp [hd, hq] at h

theorem normal_sound (a n o : Nat) (ha : a < 65536) (hn : n < 65536) (ho : o < 65536) :
    (∃ q, Modbus.EncodesResponse q (response a n o)
      (Modbus.encodeRequest (request a n o))) ∧
    ∀ q, (∃ b, Modbus.EncodesResponse q (response a n o) b) →
      Modbus.EncodesResponse q (response a n o) (Modbus.encodeRequest (request a n o)) := by
  refine ⟨⟨_, normal_decoded a n o ha hn ho⟩, ?_⟩
  rintro q ⟨b, hb⟩
  obtain ⟨rfl, _⟩ := normal_only q a n o b hb
  exact normal_decoded a n o ha hn ho

#print axioms decoded
#print axioms canonical
#print axioms request_bounds
#print axioms padding
#print axioms normal_decoded
#print axioms normal_only
#print axioms normal_bounds
#print axioms normal_sound

end ModbusMaskSpec

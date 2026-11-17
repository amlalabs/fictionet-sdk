module

import all ModbusReadSpec

@[expose] public section

open Wire

namespace ModbusMaskSpec

def request (a n o : Nat) : Modbus.Request := .maskWriteRegister a n o
def response (a n o : Nat) : Modbus.Response := .normal (.maskWriteRegister a n o)

theorem decoded (a n o : Nat) (ha : a < 65536) (hn : n < 65536) (ho : o < 65536) :
    Modbus.EncodesRequest (request a n o) (Modbus.encodeRequest (request a n o)) := by
  unfold Modbus.EncodesRequest
  rw [show Modbus.encodeRequest (request a n o) =
    byte 22 :: (beBytes 2 a ++ beBytes 2 n ++ beBytes 2 o) from rfl,
    ModbusReadSpec.decode_mask_write]
  unfold ModbusReadSpec.maskWrite
  simp only [List.length_append, length_beBytes, show ¬252 < 2 + 2 + 2 by omega, ↓reduceIte]
  change Except.ok (.maskWriteRegister (beNat (beBytes 2 a))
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
  simp [Modbus.RequestPaddingZero, Modbus.encodeRequest, request, beBytes]

theorem normal_decoded (a n o : Nat) (ha : a < 65536) (hn : n < 65536) (ho : o < 65536) :
    Modbus.EncodesResponse (request a n o) (response a n o)
      (Modbus.encodeRequest (request a n o)) := by
  have hd := decoded a n o ha hn ho
  unfold Modbus.EncodesRequest at hd
  simp [Modbus.EncodesResponse, Modbus.decodeResponse, hd, request, response,
    Modbus.encodeRequest, Modbus.Request.functionCode, length_beBytes,
    Modbus.decodeNormal]

theorem normal_only (q : Modbus.Request) (a n o : Nat) (b : Bytes)
    (h : Modbus.EncodesResponse q (response a n o) b) :
    q = request a n o ∧ b = Modbus.encodeRequest q := by
  unfold Modbus.EncodesResponse Modbus.decodeResponse at h
  split at h
  · cases h
  · cases b with
    | nil => cases h
    | cons fc data =>
      split at h
      · cases h
      · split at h
        · have hn : Modbus.decodeNormal q (fc :: data) data =
              .ok (.maskWriteRegister a n o) := by
            cases he : Modbus.decodeNormal q (fc :: data) data <;>
              simp_all [Except.map, response]
          cases q <;> simp only [Modbus.decodeNormal] at hn
          all_goals repeat' split at hn
          all_goals simp_all [request]
        · split at h
          · split at h <;> simp_all [response]
            all_goals split at h <;> simp_all [response]
          · cases h

theorem normal_bounds (q : Modbus.Request) (a n o : Nat) (b : Bytes)
    (h : Modbus.EncodesResponse q (response a n o) b) :
    a < 65536 ∧ n < 65536 ∧ o < 65536 := by
  obtain ⟨rfl, _⟩ := normal_only q a n o b h
  unfold Modbus.EncodesResponse Modbus.decodeResponse at h
  split at h
  · cases h
  · rename_i valid
    have hd : Modbus.decodeRequest (Modbus.encodeRequest (request a n o)) =
        .ok (request a n o) := by
      cases he : Modbus.decodeRequest (Modbus.encodeRequest (request a n o)) with
      | error e => simp [he] at valid
      | ok q =>
        simp only [he, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq] at valid
        exact congrArg Except.ok valid
    exact request_bounds a n o ⟨_, hd⟩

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
#print axioms request_bounds
#print axioms padding
#print axioms normal_decoded
#print axioms normal_only
#print axioms normal_bounds
#print axioms normal_sound

end ModbusMaskSpec

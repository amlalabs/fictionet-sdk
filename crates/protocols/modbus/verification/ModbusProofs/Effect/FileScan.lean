import ModbusProofs.Effect.Constants

/-! # Effect lemma for `FileReadScan::account` -/

open Aeneas Aeneas.Std Result
open fictionet_proto_modbus

namespace ModbusEffect

/-- Postcondition of `FileReadScan::account s sub`. -/
structure AccountResult (s : modbus.FileReadScan) (sub : modbus.FileReadSub)
    (t : modbus.FileReadScan) : Prop where
  run : modbus.FileReadScan.account s sub = ok t
  response_left : t.response_left.val =
    if s.response_left.val < 2 + 2 * (core.num.U16.from_be_bytes sub.quantity).val
    then s.response_left.val
    else s.response_left.val - (2 + 2 * (core.num.U16.from_be_bytes sub.quantity).val)
  response_too_long : t.response_too_long =
    if s.response_left.val < 2 + 2 * (core.num.U16.from_be_bytes sub.quantity).val
    then true else s.response_too_long
  address_ok : t.address_ok =
    ((((s.address_ok && (sub.reference = 6#u8)) &&
      ((core.num.U16.from_be_bytes sub.file) != 0#u16)) &&
      ((core.num.U16.from_be_bytes sub.record) <= 9999#u16)) &&
      decide ((core.num.U16.from_be_bytes sub.record).val +
        (core.num.U16.from_be_bytes sub.quantity).val ≤ 10000))

theorem account_effect (s : modbus.FileReadScan) (sub : modbus.FileReadSub) :
    ∃ t, AccountResult s sub t := by
  obtain ⟨twice, htwice, hv⟩ := Library.ok_of_spec (U32.mul_spec
    (x := 2#u32) (y := UScalar.cast .U32 (core.num.U16.from_be_bytes sub.quantity)) (by scalar_tac))
  have htwicev : twice.val = 2 * (core.num.U16.from_be_bytes sub.quantity).val := by simpa using hv
  obtain ⟨response, hresponse, hrv⟩ := Library.ok_of_spec (U32.add_spec
    (x := 2#u32) (y := twice) (by rw [htwicev]; scalar_tac))
  have hresponsev : response.val = 2 + 2 * (core.num.U16.from_be_bytes sub.quantity).val := by
    simpa only [UScalar.ofNatCore_val_eq, htwicev] using hrv
  obtain ⟨last, hlast, hlv⟩ := Library.ok_of_spec (U32.add_spec
    (x := UScalar.cast .U32 (core.num.U16.from_be_bytes sub.record))
    (y := UScalar.cast .U32 (core.num.U16.from_be_bytes sub.quantity))
    (by scalar_tac))
  have hlastv : last.val = (core.num.U16.from_be_bytes sub.record).val +
      (core.num.U16.from_be_bytes sub.quantity).val := by simpa using hlv
  by_cases h : s.response_left.val < 2 + 2 * (core.num.U16.from_be_bytes sub.quantity).val
  · have hr : response > UScalar.cast .U32 s.response_left := by
      simpa only [UScalar.lt_equiv, U16.cast_U32_val_eq, hresponsev] using h
    have hacc : modbus.FileReadScan.account s sub = ok
        { s with
          response_too_long := true
          address_ok := ((((s.address_ok && (sub.reference = 6#u8)) &&
            ((core.num.U16.from_be_bytes sub.file) != 0#u16)) &&
            ((core.num.U16.from_be_bytes sub.record) <= 9999#u16)) &&
            (last <= 10000#u32)) } := by
      unfold modbus.FileReadScan.account
      simp only [u16_get_eq, lift, bind_ok, htwice, hresponse, hr, ↓reduceIte, hlast]
      rfl
    refine ⟨_, { run := hacc, response_left := ?_, response_too_long := ?_, address_ok := ?_ }⟩
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]
    · simp only [UScalar.le_equiv, UScalar.ofNatCore_val_eq, hlastv]
  · have hr : ¬ response > UScalar.cast .U32 s.response_left := by
      simpa only [UScalar.lt_equiv, U16.cast_U32_val_eq, hresponsev] using h
    have hc : (UScalar.cast .U16 response).val = response.val := by
      apply UScalar.cast_val_mod_pow_of_inBounds_eq
      have := s.response_left.hmax
      rw [hresponsev]
      scalar_tac
    obtain ⟨left, hleft, hleftv⟩ := Library.ok_of_spec (U16.sub_spec
      (x := s.response_left) (y := UScalar.cast .U16 response)
      (by rw [hc, hresponsev]; omega))
    have hacc : modbus.FileReadScan.account s sub = ok
        { s with
          response_left := left
          address_ok := ((((s.address_ok && (sub.reference = 6#u8)) &&
            ((core.num.U16.from_be_bytes sub.file) != 0#u16)) &&
            ((core.num.U16.from_be_bytes sub.record) <= 9999#u16)) &&
            (last <= 10000#u32)) } := by
      unfold modbus.FileReadScan.account
      simp only [u16_get_eq, lift, bind_ok, htwice, hresponse, hr, ↓reduceIte, hleft, hlast]
      rfl
    refine ⟨_, { run := hacc, response_left := ?_, response_too_long := ?_, address_ok := ?_ }⟩
    · simp only [h, ↓reduceIte]
      simpa only [hc, hresponsev] using hleftv.1
    · simp only [h, ↓reduceIte]
    · simp only [UScalar.le_equiv, UScalar.ofNatCore_val_eq, hlastv]

end ModbusEffect

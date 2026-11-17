module

public import FictionetProtoModbus.Groups.modbus_FileReadScan
import all FictionetProtoModbus.Groups.modbus_FileReadScan
public import Library

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_modbus

namespace ModbusFileScan

/-- Accounting one complete file sub-request returns for every native
state. The budget is reduced exactly when that sub-response fits; once
overflow has been seen it remains recorded. -/
theorem account_spec (s : modbus.FileReadScan) (sub : modbus.FileReadSub) :
    ∃ t, modbus.FileReadScan.account s sub = ok t ∧
      t.part = s.part ∧ t.left = s.left ∧ t.layout_ok = s.layout_ok ∧
      t.response_left.val =
        (if s.response_left.val < 2 + 2 * sub.quantity.val then s.response_left.val
         else s.response_left.val - (2 + 2 * sub.quantity.val)) ∧
      t.response_too_long =
        (if s.response_left.val < 2 + 2 * sub.quantity.val then true
         else s.response_too_long) ∧
      t.address_ok = ((((s.address_ok && (sub.reference = 6#u8)) &&
        (sub.file != 0#u16)) && (sub.record <= 9999#u16)) &&
        decide (sub.record.val + sub.quantity.val ≤ 10000)) := by
  obtain ⟨twice, htwice, hv⟩ := Library.ok_of_spec (U32.mul_spec
    (x := 2#u32) (y := UScalar.cast .U32 sub.quantity) (by scalar_tac))
  have htwicev : twice.val = 2 * sub.quantity.val := by simpa using hv
  obtain ⟨response, hresponse, hrv⟩ := Library.ok_of_spec (U32.add_spec
    (x := 2#u32) (y := twice) (by rw [htwicev]; scalar_tac))
  have hresponsev : response.val = 2 + 2 * sub.quantity.val := by
    simpa only [UScalar.ofNatCore_val_eq, htwicev] using hrv
  obtain ⟨last, hlast, hlv⟩ := Library.ok_of_spec (U32.add_spec
    (x := UScalar.cast .U32 sub.record) (y := UScalar.cast .U32 sub.quantity)
    (by scalar_tac))
  have hlastv : last.val = sub.record.val + sub.quantity.val := by simpa using hlv
  unfold modbus.FileReadScan.account
  simp only [lift, bind_ok, htwice, hresponse]
  by_cases h : s.response_left.val < 2 + 2 * sub.quantity.val
  · have hr : response > UScalar.cast .U32 s.response_left := by
      simpa only [UScalar.lt_equiv, U16.cast_U32_val_eq, hresponsev] using h
    simp only [hr, h, ↓reduceIte, bind_ok, hlast]
    refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    simp only [UScalar.le_equiv, UScalar.ofNatCore_val_eq, hlastv]
  · have hr : ¬response > UScalar.cast .U32 s.response_left := by
      simpa only [UScalar.lt_equiv, U16.cast_U32_val_eq, hresponsev] using h
    have hc : (UScalar.cast .U16 response).val = response.val := by
      apply UScalar.cast_val_mod_pow_of_inBounds_eq
      have := s.response_left.hmax
      rw [hresponsev]
      scalar_tac
    obtain ⟨left, hleft, hleftv⟩ := Library.ok_of_spec (U16.sub_spec
      (x := s.response_left) (y := UScalar.cast .U16 response)
      (by rw [hc, hresponsev]; omega))
    simp only [hr, h, ↓reduceIte, bind_ok, hleft, hlast]
    refine ⟨_, rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩
    · simpa only [hc, hresponsev] using hleftv.1
    · simp only [UScalar.le_equiv, UScalar.ofNatCore_val_eq, hlastv]

theorem full_spec (s : modbus.FileReadScan) :
    modbus.FileReadScan.Insts.Fictionet_codecParseBytewise.full s =
      ok (decide (s.left = 0#usize)) := rfl

#print axioms account_spec
#print axioms full_spec

end ModbusFileScan

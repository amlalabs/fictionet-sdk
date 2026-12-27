import ModbusProofs.Lemmas.FileLayout
import ModbusProofs.Lemmas.FileScan
import ModbusProofs.Lemmas.FileSpec
import ModbusProofs.Effect.FileRead

/-! # Function 20's sub-requests, read whole

Budget and static address facts for `FileReadScan::account` over the
sub-requests parsed by `Modbus.parseReadSubs`. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning CodecInputProofs Wire

namespace ModbusFileRead

/-- The number a big-endian 16-bit field holds: what `U16::get` gives. -/
local notation "num " x => core.num.U16.from_be_bytes x

abbrev Budget := ModbusEffect.FileReadBudget

theorem account_budget (s : modbus.FileReadScan) (sub : modbus.FileReadSub)
    (used : Nat) (hs : Budget s used) :
    ∃ t, modbus.FileReadScan.account s sub = ok t ∧
      Budget t (used + (2 + 2 * (num sub.quantity).val)) := by
  obtain ⟨t, hacc⟩ := ModbusFileScan.account_spec s sub
  refine ⟨t, hacc.run, ?_, ?_⟩
  · rw [hacc.response_too_long]
    by_cases hc : s.response_left.val < 2 + 2 * (num sub.quantity).val
    · simp only [hc, ↓reduceIte]
      symm
      apply decide_eq_true
      by_cases hu : used ≤ 245
      · have := hs.2 hu; omega
      · omega
    · simp only [hc, ↓reduceIte, hs.1]
      congr 1
      apply propext
      constructor
      · omega
      · intro h
        by_contra hu
        have := hs.2 (by omega)
        omega
  · intro h
    have hu : used ≤ 245 := by omega
    have hrem := hs.2 hu
    have hc : ¬ s.response_left.val < 2 + 2 * (num sub.quantity).val := by omega
    have hl := hacc.response_left
    simp only [hc, ↓reduceIte] at hl
    omega

theorem parsed_fields (r f1 f0 a1 a0 n1 n0 : U8) :
    let sub := ModbusFileLayout.parsed [r, f1, f0, a1, a0, n1, n0]
    sub.reference = r ∧ (num sub.file).val = Modbus.be16 f1 f0 ∧
      (num sub.record).val = Modbus.be16 a1 a0 ∧ (num sub.quantity).val = Modbus.be16 n1 n0 := by
  have hf := ModbusEffect.fileSubParsed_fields [r, f1, f0, a1, a0, n1, n0]
  refine ⟨by simpa using hf.reference, ?_, ?_, ?_⟩
  · rw [hf.file_eq]; simp [ModbusEffect.arr2, Pz.be16_val, beNat, Modbus.be16]
  · rw [hf.record_eq]; simp [ModbusEffect.arr2, Pz.be16_val, beNat, Modbus.be16]
  · rw [hf.quantity_eq]; simp [ModbusEffect.arr2, Pz.be16_val, beNat, Modbus.be16]

def subView (sub : modbus.FileReadSub) : Modbus.FileReadSub :=
  ⟨sub.reference, (num sub.file).val, (num sub.record).val, (num sub.quantity).val⟩

theorem account_address (s : modbus.FileReadScan) (sub : modbus.FileReadSub) :
    ∃ t, modbus.FileReadScan.account s sub = ok t ∧
      t.address_ok = (s.address_ok &&
        (Modbus.Request.readFileRecord [subView sub]).staticAddressOk) := by
  obtain ⟨t, hacc⟩ := ModbusFileScan.account_spec s sub
  refine ⟨t, hacc.run, ?_⟩
  rw [hacc.address_ok]
  have hfile : ((num sub.file) = 0#u16) ↔ (num sub.file).val = 0 :=
    ⟨fun h => congrArg UScalar.val h, fun h => UScalar.eq_of_val_eq h⟩
  have href : (sub.reference = 6#u8) ↔ sub.reference = Wire.byte 6 := Iff.rfl
  have hf : (num sub.file).val < 65536 := by have := (num sub.file).hmax; scalar_tac
  apply Bool.eq_iff_iff.mpr
  simp only [Modbus.Request.staticAddressOk, List.all_cons, List.all_nil,
    Bool.and_eq_true, decide_eq_true_eq, and_true,
    bne_iff_ne, ne_eq, hfile, href, UScalar.le_equiv, subView,
    show (9999#u16).val = 9999 from rfl]
  change _ ↔ (s.address_ok = true ∧
    (((sub.reference = Wire.byte 6 ∧ 1 ≤ (num sub.file).val) ∧ (num sub.file).val ≤ 65535) ∧
      (num sub.record).val ≤ 9999) ∧ (num sub.record).val + (num sub.quantity).val ≤ 10000)
  constructor
  · rintro ⟨⟨⟨⟨hs, hr⟩, hf0⟩, ha⟩, hn⟩
    exact ⟨hs, ⟨⟨⟨hr, by omega⟩, by omega⟩, ha⟩, hn⟩
  · rintro ⟨hs, ⟨⟨⟨hr, hfmin⟩, _⟩, ha⟩, hn⟩
    exact ⟨⟨⟨⟨hs, hr⟩, by omega⟩, ha⟩, hn⟩

theorem subView_parsed (r f1 f0 a1 a0 n1 n0 : U8) :
    subView (ModbusFileLayout.parsed [r, f1, f0, a1, a0, n1, n0]) =
      ⟨r, Modbus.be16 f1 f0, Modbus.be16 a1 a0, Modbus.be16 n1 n0⟩ := by
  obtain ⟨hr, hf, ha, hn⟩ := parsed_fields r f1 f0 a1 a0 n1 n0
  simp only [subView, hr, hf, ha, hn]

#print axioms account_budget
#print axioms parsed_fields
#print axioms account_address

end ModbusFileRead

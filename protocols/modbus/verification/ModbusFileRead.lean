import ModbusFileLayout
import ModbusFileScan
import ModbusFileSpec
import CodecMeaning.Pull

/-! # Function 20's sub-requests, read whole

`read_file_request` reads each seven-byte sub-request with the record's
slice read (`ModbusFileLayout.file_read_sub_read_eq`) and accounts it. These
are the loop's facts: the response budget and the static address check over
the sub-requests the spec parses (`Modbus.parseReadSubs`). -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning CodecInputProofs Wire

namespace ModbusFileRead

def Budget (s : modbus.FileReadScan) (used : Nat) : Prop :=
  s.response_too_long = decide (245 < used) ∧
    (used ≤ 245 → s.response_left.val = 245 - used)

theorem account_budget (s : modbus.FileReadScan) (sub : modbus.FileReadSub)
    (used : Nat) (hs : Budget s used) :
    ∃ t, modbus.FileReadScan.account s sub = ok t ∧
      Budget t (used + (2 + 2 * sub.quantity.val)) := by
  obtain ⟨t, ht, hleft, hover, -⟩ := ModbusFileScan.account_spec s sub
  refine ⟨t, ht, ?_, ?_⟩
  · rw [hover]
    by_cases hc : s.response_left.val < 2 + 2 * sub.quantity.val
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
    have hc : ¬s.response_left.val < 2 + 2 * sub.quantity.val := by omega
    simp only [hc, ↓reduceIte] at hleft
    omega

theorem parsed_fields (r f1 f0 a1 a0 n1 n0 : U8) :
    let sub := ModbusFileLayout.parsed [r, f1, f0, a1, a0, n1, n0]
    sub.reference = r ∧ sub.file.val = Modbus.be16 f1 f0 ∧
      sub.record.val = Modbus.be16 a1 a0 ∧ sub.quantity.val = Modbus.be16 n1 n0 := by
  dsimp only [ModbusFileLayout.parsed]
  constructor
  · apply UScalar.eq_of_val_eq
    simp only [uintOf_val, beNat, List.take_succ_cons, List.take_zero,
      List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add]
    exact Nat.mod_eq_of_lt r.hmax
  · simp only [ModbusHeader.field16_val, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, and_self]

def subView (sub : modbus.FileReadSub) : Modbus.FileReadSub :=
  ⟨sub.reference, sub.file.val, sub.record.val, sub.quantity.val⟩

theorem account_address (s : modbus.FileReadScan) (sub : modbus.FileReadSub) :
    ∃ t, modbus.FileReadScan.account s sub = ok t ∧
      t.address_ok = (s.address_ok &&
        (Modbus.Request.readFileRecord [subView sub]).staticAddressOk) := by
  obtain ⟨t, ht, -, -, ha⟩ := ModbusFileScan.account_spec s sub
  refine ⟨t, ht, ?_⟩
  rw [ha]
  have hfile : (sub.file = 0#u16) ↔ sub.file.val = 0 :=
    ⟨fun h => congrArg UScalar.val h, fun h => UScalar.eq_of_val_eq h⟩
  have href : (sub.reference = 6#u8) ↔ sub.reference = Wire.byte 6 := Iff.rfl
  have hf : sub.file.val < 65536 := by have := sub.file.hmax; scalar_tac
  apply Bool.eq_iff_iff.mpr
  simp only [Modbus.Request.staticAddressOk, List.all_cons, List.all_nil,
    Bool.and_eq_true, decide_eq_true_eq, and_true,
    bne_iff_ne, ne_eq, hfile, href, UScalar.le_equiv, subView,
    show (9999#u16).val = 9999 from rfl]
  change _ ↔ (s.address_ok = true ∧
    (((sub.reference = Wire.byte 6 ∧ 1 ≤ sub.file.val) ∧ sub.file.val ≤ 65535) ∧
      sub.record.val ≤ 9999) ∧ sub.record.val + sub.quantity.val ≤ 10000)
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


/-- The slice read on a whole sub-request gives the spec's fields. -/
theorem parsed_cons (r f1 f0 a1 a0 n1 n0 : U8) (rest : Bytes) :
    ModbusFileLayout.parsed (r :: f1 :: f0 :: a1 :: a0 :: n1 :: n0 :: rest) =
      ModbusFileLayout.parsed [r, f1, f0, a1, a0, n1, n0] := by
  simp [ModbusFileLayout.parsed, ModbusHeader.field16]

/-- The loop from the byte `at` on, when the bytes there are the whole
sub-requests `subs`: it reads each once, in order, keeps the budget and
the static address check over them, and ends with every byte read. -/
theorem loop_subs (sl : Slice U8) (bs : Bytes) : ∀ subs,
    Modbus.parseReadSubs bs = some subs →
    ∀ (s : modbus.FileReadScan) (at_ : Usize) (used : Nat),
      sl.val.drop at_.val = bs → Budget s used →
      ∃ t, modbus.read_file_request_loop sl s at_ true = ok (t, true) ∧
        Budget t (used + ModbusFileSpec.charge subs) ∧
        t.address_ok = (s.address_ok &&
          (Modbus.Request.readFileRecord subs).staticAddressOk) := by
  fun_induction Modbus.parseReadSubs bs with
  | case1 r f1 f0 a1 a0 n1 n0 rest ih =>
    intro subs h s at_ used hat hbudget
    obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    have hlen : at_.val + 7 ≤ sl.val.length := by
      have hl := congrArg List.length hat
      simp only [List.length_drop, List.length_cons] at hl
      omega
    rw [modbus.read_file_request_loop]
    have hlt : at_ < Slice.len sl := (show at_.val < sl.val.length by omega)
    simp only [hlt, ↓reduceIte]
    obtain ⟨rs, hrs, hrsv⟩ := rest_spec sl at_
    rw [← hrsv] at hat
    have h7 : 7 ≤ rs.val.length := by rw [hat]; simp
    have hr := ModbusFileLayout.file_read_sub_read_eq rs h7
    generalize hn7 : (7#usize) = n7 at hr
    have hn7v : n7.val = 7 := by rw [← hn7]; rfl
    rw [hrs, bind_ok, hr, bind_ok]
    let sub := ModbusFileLayout.parsed [r, f1, f0, a1, a0, n1, n0]
    have hsub : ModbusFileLayout.parsed rs.val = sub := by rw [hat, parsed_cons]
    obtain ⟨t1, hacc, hbud⟩ := account_budget s sub used hbudget
    obtain ⟨t1', hacc', haddr⟩ := account_address s sub
    have he : t1' = t1 := by simpa only [ok.injEq] using hacc'.symm.trans hacc
    subst t1'
    obtain ⟨next, hnext, hnextv⟩ := Library.ok_of_spec (Usize.add_spec (x := at_)
      (y := n7) (by scalar_tac))
    split
    case h_1 o heq => simp at heq
    rename_i p heq
    simp only [Option.some.injEq] at heq
    subst heq
    change ∃ t, (do
        let scan1 ← s.account (ModbusFileLayout.parsed rs.val)
        let at1 ← at_ + n7
        modbus.read_file_request_loop sl scan1 at1 true) = ok (t, true) ∧ _
    rw [hsub, hacc, bind_ok, hnext, bind_ok]
    have hdrop : sl.val.drop next.val = rest := by
      have hv : next.val = at_.val + 7 := by rw [← hn7v]; simpa using hnextv
      rw [hv, ← List.drop_drop, ← hrsv, hat]
      simp
    obtain ⟨t, hloop, hb, ha⟩ := ih tail ht t1 next (used + (2 + 2 * sub.quantity.val))
      hdrop hbud
    refine ⟨t, hloop, ?_, ?_⟩
    · have hqty : sub.quantity.val = Modbus.be16 n1 n0 := (parsed_fields r f1 f0 a1 a0 n1 n0).2.2.2
      have hsum : used + (2 + 2 * sub.quantity.val) + ModbusFileSpec.charge tail =
          used + ModbusFileSpec.charge
            (⟨r, Modbus.be16 f1 f0, Modbus.be16 a1 a0, Modbus.be16 n1 n0⟩ :: tail) := by
        simp only [ModbusFileSpec.charge, List.map_cons, List.sum_cons, hqty]
        omega
      rw [hsum] at hb
      exact hb
    · rw [ha, haddr]
      simp only [sub, subView_parsed, Modbus.Request.staticAddressOk,
        List.all_cons, List.all_nil, Bool.true_and, Bool.and_assoc]
  | case2 =>
    intro subs h s at_ used hat hbudget
    cases h
    rw [modbus.read_file_request_loop]
    have hge : ¬at_ < Slice.len sl := by
      have hl := congrArg List.length hat
      simp only [List.length_drop, List.length_nil] at hl
      exact (show ¬at_.val < sl.val.length by omega)
    simp only [hge, ↓reduceIte]
    refine ⟨s, rfl, ?_, ?_⟩
    · simpa only [ModbusFileSpec.charge, List.map_nil, List.sum_nil, Nat.add_zero] using hbudget
    · simp only [Modbus.Request.staticAddressOk, List.all_nil, Bool.and_true]
  | case3 => intro subs h; cases h

#print axioms account_budget
#print axioms parsed_fields
#print axioms account_address
#print axioms loop_subs

end ModbusFileRead

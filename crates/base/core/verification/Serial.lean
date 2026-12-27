module

public import FictionetCore
public import Table
public import SerialArithmetic
public import SerialFacts
import all FictionetCore.Groups.serial_add
import all FictionetCore.Groups.serial_compare
import all FictionetCore.Groups.serial_decode_next
import all FictionetCore.Groups.serial_distance
import all FictionetCore.Groups.serial_in_window
import all FictionetCore.Groups.serial_modulus
import all FictionetCore.Groups.serial_packet_window
import all FictionetCore.Groups.serial_quic_decode
import all FictionetCore.Groups.serial_quic_truncate
import all FictionetCore.Groups.serial_signed_distance
import all FictionetCore.Groups.serial_wrap_add

@[expose] public section

/-! Every translated serial function is connected to the unchanged mathematical
specification. Operand validity is checked by the code, never assumed here.
The final theorem supplies every field of `SerialArithmetic.Implementation`
at each supported width; `invalid_width_spec` covers all other widths.
Callers use their callees' theorems. Pure mathematical bounds are in
`SerialFacts`, which imports no translation. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace SerialProofs

/-- `u128::from` on a `u64` is the zero-extending cast `as u128`. -/
theorem from_u64 (x : U64) : core.convert.num.FromU128U64.from x = UScalar.cast .U128 x := rfl

/-- Convert the translated enum without interpreting its arithmetic. -/
def comparison : serial.Comparison → SerialArithmetic.Comparison
  | .Less => .less
  | .Equal => .equal
  | .Greater => .greater
  | .Undefined => .undefined

theorem modulus_spec (bits : U32) :
    if 0 < bits.val ∧ bits.val ≤ 64 then
      ∃ n, serial.modulus bits = ok (some n) ∧ n.val = SerialArithmetic.modulus bits.val
    else serial.modulus bits = ok none := by
  by_cases hb : 0 < bits.val ∧ bits.val ≤ 64
  · simp only [hb]
    have h0 : bits ≠ 0#u32 := by scalar_tac
    have h64 : ¬bits > 64#u32 := by scalar_tac
    obtain ⟨n, hn, hv, _⟩ := TableProofs.ok_of_spec
      (U128.ShiftLeft_spec 1#u128 bits (by scalar_tac))
    refine ⟨n, by simp only [serial.modulus, h0, h64, ↓reduceIte, hn, bind_ok], ?_⟩
    rw [hv]
    simp only [show (1#u128).val = 1 from rfl, Nat.shiftLeft_eq,
      Nat.one_mul, show U128.size = 2 ^ 128 from by simp [U128.size, U128.numBits]]
    change (2 ^ bits.val) % (2 ^ 128) = 2 ^ bits.val
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  · simp only [hb, ↓reduceIte]
    have invalid : bits = 0#u32 ∨ bits > 64#u32 := by scalar_tac
    rcases invalid with h | h
    · simp [serial.modulus, h]
    · have h0 : bits ≠ 0#u32 := by scalar_tac
      simp [serial.modulus, h0, h]

theorem wrap_add_spec (bits : U32) (hb : 0 < bits.val ∧ bits.val ≤ 64)
    (value increment : U64) :
    ∃ r, serial.wrap_add bits value increment = ok r ∧
      r.map (·.val) = SerialArithmetic.wrapAdd bits.val value.val increment.val := by
  obtain ⟨size, hs, hsv⟩ := (ite_eq_left hb ▸ modulus_spec bits)
  obtain ⟨hp, hmax⟩ := SerialFacts.modulus_bounds bits.val hb.2
  unfold serial.wrap_add
  simp only [hs, bind_ok, lift, from_u64]
  split
  · rename_i h
    have invalid : ¬ value.val < SerialArithmetic.modulus bits.val := by scalar_tac
    exact ⟨none, rfl, by simp [SerialArithmetic.wrapAdd, SerialArithmetic.Valid, invalid]⟩
  · rename_i h
    have valid : SerialArithmetic.Valid bits.val value.val := ⟨hb.1, by scalar_tac⟩
    obtain ⟨sum, hsum, hsumv⟩ := TableProofs.ok_of_spec
      (U128.add_spec (x := UScalar.cast .U128 value) (y := UScalar.cast .U128 increment)
        (by scalar_tac))
    obtain ⟨res, hres, hresv⟩ := TableProofs.ok_of_spec
      (U128.rem_spec sum (y := size) (by omega))
    refine ⟨some (UScalar.cast .U64 res), by simp only [hsum, bind_ok, hres], ?_⟩
    have hr : res.val < 2 ^ 64 := by
      rw [hresv]
      exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)
    simp only [Option.map_some, SerialArithmetic.wrapAdd, valid, ↓reduceIte,
      UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt hr]
    congr 1
    simpa [hsumv, hsv] using hresv

theorem add_spec (bits : U32) (hb : 0 < bits.val ∧ bits.val ≤ 64)
    (value increment : U64) :
    ∃ r, serial.add bits value increment = ok r ∧
      r.map (·.val) = SerialArithmetic.add bits.val value.val increment.val := by
  obtain ⟨size, hs, hsv⟩ := (ite_eq_left hb ▸ modulus_spec bits)
  obtain ⟨half, hh, hhv⟩ := TableProofs.ok_of_spec (U128.div_spec size (y := 2#u128) (by decide))
  unfold serial.add
  simp only [hs, bind_ok, lift, from_u64, hh]
  split
  · rename_i h
    have bad : ¬ increment.val < SerialArithmetic.half bits.val := by
      simp only [SerialArithmetic.half] at *
      scalar_tac
    exact ⟨none, rfl, by simp [SerialArithmetic.add, bad]⟩
  · rename_i h
    have good : increment.val < SerialArithmetic.half bits.val := by
      simp only [SerialArithmetic.half] at *
      scalar_tac
    obtain ⟨r, hr, hv⟩ := wrap_add_spec bits hb value increment
    exact ⟨r, hr, by simpa only [SerialArithmetic.add, good, ↓reduceIte] using hv⟩

theorem distance_spec (bits : U32) (hb : 0 < bits.val ∧ bits.val ≤ 64)
    (first last : U64) :
    ∃ r, serial.distance bits first last = ok r ∧
      r.map (·.val) = SerialArithmetic.distance bits.val first.val last.val := by
  obtain ⟨size, hs, hsv⟩ := (ite_eq_left hb ▸ modulus_spec bits)
  obtain ⟨hp, hmax⟩ := SerialFacts.modulus_bounds bits.val hb.2
  unfold serial.distance
  simp only [hs, bind_ok, lift, from_u64]
  split
  · rename_i h
    have invalid : ¬ first.val < SerialArithmetic.modulus bits.val := by scalar_tac
    exact ⟨none, rfl, by simp [SerialArithmetic.distance, SerialArithmetic.Valid, invalid]⟩
  · rename_i hfirst
    have vf : SerialArithmetic.Valid bits.val first.val := ⟨hb.1, by scalar_tac⟩
    split
    · rename_i h
      have invalid : ¬ last.val < SerialArithmetic.modulus bits.val := by scalar_tac
      exact ⟨none, rfl, by simp [SerialArithmetic.distance, SerialArithmetic.Valid, invalid]⟩
    · rename_i hlast
      have vl : SerialArithmetic.Valid bits.val last.val := ⟨hb.1, by scalar_tac⟩
      obtain ⟨sum, hsum, hsumv⟩ := TableProofs.ok_of_spec
        (U128.add_spec (x := UScalar.cast .U128 last) (y := size) (by scalar_tac))
      obtain ⟨diff, hdiff, hdiffv, _⟩ := TableProofs.ok_of_spec
        (U128.sub_spec (x := sum) (y := UScalar.cast .U128 first) (by scalar_tac))
      obtain ⟨res, hres, hresv⟩ := TableProofs.ok_of_spec
        (U128.rem_spec diff (y := size) (by omega))
      refine ⟨some (UScalar.cast .U64 res), by simp only [hsum, bind_ok, hdiff, hres], ?_⟩
      have hr : res.val < 2 ^ 64 := by
        rw [hresv]
        exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)
      simp only [Option.map_some, SerialArithmetic.distance, vf, vl, and_self, ↓reduceIte,
        UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt hr]
      congr 1
      simpa [hdiffv, hsumv, hsv] using hresv

theorem compare_spec (bits : U32) (hb : 0 < bits.val ∧ bits.val ≤ 64)
    (first last : U64) :
    ∃ r, serial.compare bits first last = ok r ∧
      r.map comparison = SerialArithmetic.classify bits.val first.val last.val := by
  obtain ⟨size, hs, hsv⟩ := (ite_eq_left hb ▸ modulus_spec bits)
  unfold serial.compare
  simp only [hs, bind_ok, lift, from_u64]
  split
  · rename_i h
    have invalid : ¬ first.val < SerialArithmetic.modulus bits.val := by scalar_tac
    exact ⟨none, rfl, by simp [SerialArithmetic.classify, SerialArithmetic.Valid, invalid]⟩
  · rename_i hfirst
    have vf : SerialArithmetic.Valid bits.val first.val := ⟨hb.1, by scalar_tac⟩
    split
    · rename_i h
      have invalid : ¬ last.val < SerialArithmetic.modulus bits.val := by scalar_tac
      exact ⟨none, rfl, by simp [SerialArithmetic.classify, SerialArithmetic.Valid, invalid]⟩
    · rename_i hlast
      have vl : SerialArithmetic.Valid bits.val last.val := ⟨hb.1, by scalar_tac⟩
      split
      · rename_i he
        have he' : first.val = last.val := by scalar_tac
        exact ⟨some .Equal, rfl, by simp [comparison, SerialArithmetic.classify, vl, he']⟩
      · rename_i he
        have he' : first.val ≠ last.val := by scalar_tac
        obtain ⟨half, hh, hhv⟩ := TableProofs.ok_of_spec (U128.div_spec size (y := 2#u128) (by decide))
        have hv : half.val = SerialArithmetic.half bits.val := by simpa [SerialArithmetic.half, hsv] using hhv
        simp only [hh, bind_ok]
        split
        · rename_i hfl
          have fl : first.val < last.val := by scalar_tac
          have lf : ¬ last.val < first.val := by omega
          obtain ⟨gap, hg, hgv, _⟩ := TableProofs.ok_of_spec (U64.sub_spec (x := last) (y := first) (by omega))
          simp only [hg, bind_ok]
          split
          · rename_i h
            have below : last.val - first.val < SerialArithmetic.half bits.val := by scalar_tac
            exact ⟨some .Less, rfl, by simp [comparison, SerialArithmetic.classify, vf, vl, he', fl, lf, below]⟩
          · rename_i h
            have below : ¬ last.val - first.val < SerialArithmetic.half bits.val := by scalar_tac
            split
            · rename_i h
              have above : SerialArithmetic.half bits.val < last.val - first.val := by scalar_tac
              exact ⟨some .Greater, rfl, by simp [comparison, SerialArithmetic.classify, vf, vl, he', fl, lf, below, above]⟩
            · rename_i h
              have above : ¬ SerialArithmetic.half bits.val < last.val - first.val := by scalar_tac
              exact ⟨some .Undefined, rfl, by simp [comparison, SerialArithmetic.classify, vf, vl, he', fl, lf, below, above]⟩
        · rename_i hfl
          have fl : ¬ first.val < last.val := by scalar_tac
          have lf : last.val < first.val := by omega
          obtain ⟨gap, hg, hgv, _⟩ := TableProofs.ok_of_spec (U64.sub_spec (x := first) (y := last) (by omega))
          simp only [hg, bind_ok]
          split
          · rename_i h
            have above : SerialArithmetic.half bits.val < first.val - last.val := by scalar_tac
            exact ⟨some .Less, rfl, by simp [comparison, SerialArithmetic.classify, vf, vl, he', fl, lf, above]⟩
          · rename_i h
            have above : ¬ SerialArithmetic.half bits.val < first.val - last.val := by scalar_tac
            split
            · rename_i h
              have below : first.val - last.val < SerialArithmetic.half bits.val := by scalar_tac
              exact ⟨some .Greater, rfl, by simp [comparison, SerialArithmetic.classify, vf, vl, he', fl, lf, above, below]⟩
            · rename_i h
              have below : ¬ first.val - last.val < SerialArithmetic.half bits.val := by scalar_tac
              exact ⟨some .Undefined, rfl, by simp [comparison, SerialArithmetic.classify, vf, vl, he', fl, lf, above, below]⟩

theorem signed_distance_spec (bits : U32) (hb : 0 < bits.val ∧ bits.val ≤ 64)
    (first last : U64) :
    ∃ r, serial.signed_distance bits first last = ok r ∧
      r.map (·.val) = SerialArithmetic.signedDistance bits.val first.val last.val := by
  obtain ⟨size, hs, hsv⟩ := (ite_eq_left hb ▸ modulus_spec bits)
  obtain ⟨hp, hmax⟩ := SerialFacts.modulus_bounds bits.val hb.2
  obtain ⟨offset, ho, hov⟩ := distance_spec bits hb first last
  unfold serial.signed_distance
  simp only [hs, ho, bind_ok]
  cases offset with
  | none => exact ⟨none, rfl, by simp [SerialArithmetic.signedDistance, ← hov]⟩
  | some d =>
    obtain ⟨half, hh, hhv⟩ := TableProofs.ok_of_spec (U128.div_spec size (y := 2#u128) (by decide))
    have hv : half.val = SerialArithmetic.half bits.val := by simpa [SerialArithmetic.half, hsv] using hhv
    have dc : (UScalar.cast .U128 d).val = d.val := by simp
    obtain ⟨positive, hpositive, hpv⟩ := TableProofs.ok_of_spec
      (UScalar.hcast_inBounds_spec .I128 (UScalar.cast .U128 d) (by scalar_tac))
    obtain ⟨cycle, hcycle, hcv⟩ := TableProofs.ok_of_spec
      (UScalar.hcast_inBounds_spec .I128 size (by scalar_tac))
    simp only [lift, Result.ok.injEq] at hpositive hcycle
    simp only [lift, from_u64, hh, bind_ok]
    split
    · rename_i h
      have below : d.val < SerialArithmetic.half bits.val := by scalar_tac
      refine ⟨some positive, by rw [hpositive], ?_⟩
      simp only [SerialArithmetic.signedDistance, ← hov, Option.map_some, below, ↓reduceIte]
      congr 1
    · rename_i h
      have below : ¬ d.val < SerialArithmetic.half bits.val := by scalar_tac
      split
      · rename_i h
        have above : SerialArithmetic.half bits.val < d.val := by scalar_tac
        have hd : d.val ≤ 18446744073709551615 := by scalar_tac
        obtain ⟨negative, hn, hnv⟩ := TableProofs.ok_of_spec
          (I128.sub_spec (x := positive) (y := cycle)
            (by simp only [I128.min_eq, hpv, dc, hcv, hsv]; omega)
            (by simp only [I128.max_eq, hpv, dc, hcv, hsv]; omega))
        refine ⟨some negative, by simp only [hpositive, hcycle, hn, bind_ok], ?_⟩
        simp only [SerialArithmetic.signedDistance, ← hov, Option.map_some, below, above, ↓reduceIte]
        congr 1
        change negative.val = (d.val : Int) - (SerialArithmetic.modulus bits.val : Int)
        simpa only [hpv, dc, hcv, hsv] using hnv
      · rename_i h
        have above : ¬ SerialArithmetic.half bits.val < d.val := by scalar_tac
        exact ⟨none, rfl, by simp [SerialArithmetic.signedDistance, ← hov, below, above]⟩

theorem in_window_spec (bits : U32) (hb : 0 < bits.val ∧ bits.val ≤ 64)
    (start length value : U64) :
    serial.in_window bits start length value =
      ok (SerialArithmetic.inWindow bits.val start.val length.val value.val) := by
  obtain ⟨size, hs, hsv⟩ := (ite_eq_left hb ▸ modulus_spec bits)
  obtain ⟨offset, ho, hov⟩ := distance_spec bits hb start value
  unfold serial.in_window
  simp only [hs, bind_ok, lift, from_u64]
  split
  · rename_i h
    have tooLarge : ¬ length.val ≤ SerialArithmetic.modulus bits.val := by scalar_tac
    cases offset <;> simp [SerialArithmetic.inWindow, ← hov, tooLarge]
  · rename_i h
    have fits : length.val ≤ SerialArithmetic.modulus bits.val := by scalar_tac
    simp only [ho, bind_ok]
    cases offset <;> simp [SerialArithmetic.inWindow, ← hov, fits, UScalar.lt_equiv]

theorem packet_window_spec (octets : U64) :
    if SerialArithmetic.Quic.FieldLength octets.val then
      ∃ n, serial.packet_window octets = ok (some n) ∧
        n.val = SerialArithmetic.Quic.window octets.val
    else serial.packet_window octets = ok none := by
  by_cases hw : SerialArithmetic.Quic.FieldLength octets.val
  · simp only [hw]
    have h0 : octets ≠ 0#u64 := by have := hw.1; scalar_tac
    have h4 : ¬octets > 4#u64 := by have := hw.2; scalar_tac
    obtain ⟨bits, hb, hbv⟩ := TableProofs.ok_of_spec
      (U64.mul_spec (x := 8#u64) (y := octets) (by have := hw.2; scalar_tac))
    obtain ⟨n, hn, hnv, _⟩ := TableProofs.ok_of_spec
      (U64.ShiftLeft_spec 1#u64 bits (by have := hw.2; scalar_tac))
    refine ⟨n, by simp only [serial.packet_window, h0, h4, ↓reduceIte, hb, bind_ok, hn], ?_⟩
    rw [hnv]
    simp only [show (1#u64).val = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul,
      show U64.size = 2 ^ 64 from by simp [U64.size, U64.numBits]]
    have he : bits.val = 8 * octets.val := by simpa using hbv
    rw [he, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by have := hw.2; omega))]
    rfl
  · simp only [hw, ↓reduceIte]
    have invalid : octets = 0#u64 ∨ octets > 4#u64 := by
      unfold SerialArithmetic.Quic.FieldLength at hw
      scalar_tac
    rcases invalid with h | h
    · simp [serial.packet_window, h]
    · have h0 : octets ≠ 0#u64 := by scalar_tac
      simp [serial.packet_window, h0, h]

theorem limit_shift_spec : (1#u64 <<< 62#i32) = ok 4611686018427387904#u64 := by
  obtain ⟨r, hr, hrv, _⟩ := TableProofs.ok_of_spec
    (U64.ShiftLeft_IScalar_spec 1#u64 62#i32 (by decide) (by decide))
  have he : r = 4611686018427387904#u64 := by
    apply UScalar.eq_of_val_eq
    simpa [U64.size, U64.numBits] using hrv
  simpa only [he] using hr

theorem quic_truncate_spec (number octets : U64) :
    ∃ r, serial.quic_truncate number octets = ok r ∧
      r.map (·.val) = SerialArithmetic.Quic.truncate number.val octets.val := by
  unfold serial.quic_truncate
  simp only [limit_shift_spec, bind_ok]
  split
  · rename_i h
    have bad : ¬ number.val < SerialArithmetic.Quic.quicLimit := by
      unfold SerialArithmetic.Quic.quicLimit
      scalar_tac
    exact ⟨none, rfl, by simp [SerialArithmetic.Quic.truncate, bad]⟩
  · rename_i h
    have good : number.val < SerialArithmetic.Quic.quicLimit := by
      unfold SerialArithmetic.Quic.quicLimit
      scalar_tac
    by_cases hw : SerialArithmetic.Quic.FieldLength octets.val
    · obtain ⟨window, hwcall, hwv⟩ := (ite_eq_left hw ▸ packet_window_spec octets)
      obtain ⟨wp, _⟩ := SerialFacts.window_bounds octets.val hw
      obtain ⟨r, hr, hrv⟩ := TableProofs.ok_of_spec (U64.rem_spec number (y := window) (by omega))
      exact ⟨some r, by simp only [hwcall, bind_ok, hr],
        by simpa [SerialArithmetic.Quic.truncate, good, hw, hwv] using hrv⟩
    · have hn := (ite_eq_right hw ▸ packet_window_spec octets)
      exact ⟨none, by simp only [hn, bind_ok], by simp [SerialArithmetic.Quic.truncate, hw]⟩

theorem decode_next_spec (next octets truncated : U64) :
    ∃ r, serial.decode_next next octets truncated = ok r ∧
      r.map (·.val) =
        if next.val ≤ SerialArithmetic.Quic.quicLimit ∧
            SerialArithmetic.Quic.FieldLength octets.val ∧
            truncated.val < SerialArithmetic.Quic.window octets.val then
          let c := SerialArithmetic.Quic.appendixCandidate next.val octets.val truncated.val
          if c < SerialArithmetic.Quic.quicLimit then some c else none
        else none := by
  unfold serial.decode_next
  simp only [limit_shift_spec, bind_ok]
  split
  · rename_i h
    have bad : ¬ next.val ≤ SerialArithmetic.Quic.quicLimit := by
      unfold SerialArithmetic.Quic.quicLimit
      scalar_tac
    exact ⟨none, rfl, by simp [bad]⟩
  · rename_i h
    have bound : next.val ≤ SerialArithmetic.Quic.quicLimit := by
      unfold SerialArithmetic.Quic.quicLimit
      scalar_tac
    by_cases hw : SerialArithmetic.Quic.FieldLength octets.val
    · obtain ⟨window, hwcall, hwv⟩ := (ite_eq_left hw ▸ packet_window_spec octets)
      obtain ⟨wp, wm⟩ := SerialFacts.window_bounds octets.val hw
      simp only [hwcall, bind_ok]
      split
      · rename_i h
        have bad : ¬ truncated.val < SerialArithmetic.Quic.window octets.val := by scalar_tac
        exact ⟨none, rfl, by simp [bad]⟩
      · rename_i h
        have small : truncated.val < window.val := by scalar_tac
        have good : truncated.val < SerialArithmetic.Quic.window octets.val := by omega
        obtain ⟨quotient, hq, hqv⟩ := TableProofs.ok_of_spec (U64.div_spec next (y := window) (by omega))
        have baseBound : quotient.val * window.val ≤ next.val := by
          rw [hqv]
          exact Nat.div_mul_le_self _ _
        obtain ⟨base, hb, hbv⟩ := TableProofs.ok_of_spec
          (U64.mul_spec (x := quotient) (y := window) (by scalar_tac))
        obtain ⟨candidate, hc, hcv⟩ := TableProofs.ok_of_spec
          (U64.add_spec (x := base) (y := truncated) (by unfold SerialArithmetic.Quic.quicLimit at bound; scalar_tac))
        obtain ⟨half, hh, hhv⟩ := TableProofs.ok_of_spec (U64.div_spec window (y := 2#u64) (by decide))
        simp only [show (2#u64).val = 2 from rfl] at hhv
        obtain ⟨lower, hl, hlv⟩ := TableProofs.ok_of_spec
          (U64.add_spec (x := candidate) (y := half) (by unfold SerialArithmetic.Quic.quicLimit at bound; scalar_tac))
        obtain ⟨higher, hhigher, hhigherv⟩ := TableProofs.ok_of_spec
          (U64.add_spec (x := candidate) (y := window) (by unfold SerialArithmetic.Quic.quicLimit at bound; scalar_tac))
        obtain ⟨upper, hu, huv⟩ := TableProofs.ok_of_spec
          (U64.add_spec (x := next) (y := half) (by unfold SerialArithmetic.Quic.quicLimit at bound; scalar_tac))
        have backBound : candidate.val - window.val < SerialArithmetic.Quic.quicLimit := by
          unfold SerialArithmetic.Quic.quicLimit at *
          omega
        simp only [hq, hb, hc, hh, hl, hhigher, hu, bind_ok]
        simp only [bound, hw, good, and_self, ↓reduceIte]
        have mathCandidate : next.val / window.val * window.val + truncated.val = candidate.val := by
          rw [← hqv, ← hbv, ← hcv]
        simp only [SerialArithmetic.Quic.appendixCandidate, ← hwv, mathCandidate]
        by_cases back : window.val ≤ candidate.val
        · obtain ⟨previous, hp, hpv, _⟩ := TableProofs.ok_of_spec
            (U64.sub_spec (x := candidate) (y := window) back)
          simp only [UScalar.le_equiv, UScalar.lt_equiv, back, ↓reduceIte, hp, bind_ok,
            hlv, hhigherv, huv, hhv,
            show (4611686018427387904#u64).val = SerialArithmetic.Quic.quicLimit from rfl]
          split_ifs <;> refine ⟨_, rfl, ?_⟩ <;>
            simp only [Option.map_some, Option.map_none, Option.some.injEq, and_true] at * <;> omega
        · simp only [UScalar.le_equiv, UScalar.lt_equiv, back, ↓reduceIte,
            hlv, hhigherv, huv, hhv,
            show (4611686018427387904#u64).val = SerialArithmetic.Quic.quicLimit from rfl]
          split_ifs <;> refine ⟨_, rfl, ?_⟩ <;>
            simp only [Option.map_some, Option.map_none, Option.some.injEq, and_false] at * <;> omega
    · have hn := (ite_eq_right hw ▸ packet_window_spec octets)
      exact ⟨none, by simp only [hn, bind_ok], by simp [hw]⟩

set_option backward.isDefEq.respectTransparency false in
theorem quic_decode_spec (largest : Option U64) (octets truncated : U64) :
    ∃ r, serial.quic_decode largest octets truncated = ok r ∧
      r.map (·.val) = SerialArithmetic.Quic.decode (largest.map (·.val)) octets.val truncated.val := by
  unfold serial.quic_decode
  cases largest with
  | none =>
    obtain ⟨r, hr, hrv⟩ := decode_next_spec 0#u64 octets truncated
    refine ⟨r, hr, ?_⟩
    rw [hrv]
    simp +instances [SerialArithmetic.Quic.decode, SerialArithmetic.Quic.LargestValid,
      SerialArithmetic.Quic.expected]
  | some n =>
    simp only [limit_shift_spec, bind_ok]
    split
    · rename_i h
      have bad : ¬ n.val < SerialArithmetic.Quic.quicLimit := by
        unfold SerialArithmetic.Quic.quicLimit
        scalar_tac
      exact ⟨none, rfl, by simp [SerialArithmetic.Quic.decode, SerialArithmetic.Quic.LargestValid, bad]⟩
    · rename_i h
      have good : n.val < SerialArithmetic.Quic.quicLimit := by
        unfold SerialArithmetic.Quic.quicLimit
        scalar_tac
      obtain ⟨next, hn, hnv⟩ := TableProofs.ok_of_spec
        (U64.add_spec (x := n) (y := 1#u64) (by unfold SerialArithmetic.Quic.quicLimit at good; scalar_tac))
      obtain ⟨r, hr, hrv⟩ := decode_next_spec next octets truncated
      have nextv : next.val = n.val + 1 := by simpa using hnv
      have bound : next.val ≤ SerialArithmetic.Quic.quicLimit := by omega
      refine ⟨r, by simp only [hn, bind_ok, hr], ?_⟩
      rw [hrv]
      simp +instances [SerialArithmetic.Quic.decode, SerialArithmetic.Quic.LargestValid,
        SerialArithmetic.Quic.expected, good, nextv]

/-- Observe success separately from panic, effects or divergence. -/
def observe {α β : Type} (convert : α → β) (call : Result α) : SerialArithmetic.Execution β :=
  match call.match with
  | .ok value => .returned (convert value)
  | .vis _ _ | .div => .failed

/-- Convert a finite machine argument without performing protocol arithmetic. -/
def word (value : Fin (2 ^ 64)) : U64 :=
  U64.ofNat value.val (by have := value.isLt; scalar_tac)

@[simp] theorem word_val (value : Fin (2 ^ 64)) : (word value).val = value.val := by
  simp [word]

/-- The signature is populated only by actual translated calls and scalar conversions. -/
def operations (bits : U32) : SerialArithmetic.Operations 64 where
  wrapAdd a b := observe (Option.map (·.val)) (serial.wrap_add bits (word a) (word b))
  add a b := observe (Option.map (·.val)) (serial.add bits (word a) (word b))
  distance a b := observe (Option.map (·.val)) (serial.distance bits (word a) (word b))
  compare a b := observe (Option.map comparison) (serial.compare bits (word a) (word b))
  signedDistance a b := observe (Option.map (·.val)) (serial.signed_distance bits (word a) (word b))
  inWindow a b c := observe id (serial.in_window bits (word a) (word b) (word c))
  quicTruncate a b := observe (Option.map (·.val)) (serial.quic_truncate (word a) (word b))
  quicDecode a b c := observe (Option.map (·.val)) (serial.quic_decode (a.map word) (word b) (word c))

theorem implementation (bits : U32) (hb : 0 < bits.val ∧ bits.val ≤ 64) :
    SerialArithmetic.Implementation bits.val 64 (operations bits) where
  positiveWidth := hb.1
  widthFits := hb.2
  modularAddition a b := by
    obtain ⟨r, hr, hv⟩ := wrap_add_spec bits hb (word a) (word b)
    simp [operations, observe, hr, hv]
  serialAddition a b := by
    obtain ⟨r, hr, hv⟩ := add_spec bits hb (word a) (word b)
    simp [operations, observe, hr, hv]
  forwardDistance a b := by
    obtain ⟨r, hr, hv⟩ := distance_spec bits hb (word a) (word b)
    simp [operations, observe, hr, hv]
  comparison a b := by
    obtain ⟨r, hr, hv⟩ := compare_spec bits hb (word a) (word b)
    refine ⟨r.map comparison, by simp [operations, observe, hr], ?_⟩
    rw [hv]
    simpa only [word_val] using SerialArithmetic.canonicalAllowed bits.val (word a).val (word b).val
  signedDisplacement a b := by
    obtain ⟨r, hr, hv⟩ := signed_distance_spec bits hb (word a) (word b)
    simp [operations, observe, hr, hv]
  windowMembership a b c := by
    have h := in_window_spec bits hb (word a) (word b) (word c)
    simp [operations, observe, h]
  packetTruncation a b := by
    obtain ⟨r, hr, hv⟩ := quic_truncate_spec (word a) (word b)
    simp [operations, observe, hr, hv]
  packetDecoding a b c := by
    obtain ⟨r, hr, hv⟩ := quic_decode_spec (a.map word) (word b) (word c)
    refine ⟨r.map (·.val), by simp [operations, observe, hr], ?_⟩
    rw [hv]
    have h := SerialArithmetic.sampleDecodingAllowed ((a.map word).map (·.val)) (word b).val (word c).val
    cases a <;> simpa +instances [Bind.bind, Pure.pure] using h

theorem invalid_width_spec (bits : U32) (hb : ¬ (0 < bits.val ∧ bits.val ≤ 64))
    (a b c : U64) :
    serial.wrap_add bits a b = ok none ∧ serial.add bits a b = ok none ∧
    serial.distance bits a b = ok none ∧ serial.compare bits a b = ok none ∧
    serial.signed_distance bits a b = ok none ∧ serial.in_window bits a b c = ok false := by
  have hm := (ite_eq_right hb ▸ modulus_spec bits)
  simp only [serial.wrap_add, serial.add, serial.distance, serial.compare,
    serial.signed_distance, serial.in_window, hm, bind_ok, and_self]

#print axioms implementation
#print axioms invalid_width_spec

end SerialProofs

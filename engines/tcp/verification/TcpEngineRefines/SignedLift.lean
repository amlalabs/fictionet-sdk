import TcpEngineRefines.TcbReads
import Serial

/-! # Signed lifts through core's serial displacement

Astra 19:07 must-fix 2 and 21:07 must-fix 5. `control::lift_seq` stops at 0,
so it is the spec's `liftSeq` only for a base at or above one cycle (or
half a cycle away from 0), and an ACK sent before the first SYN (SND.NXT 0)
is below that. `at_or_after` and `lift_signed` take the displacement from
core's `serial::signed_distance::<32>` (RFC 1982, proved in
core/verification/Serial.lean), which is the spec's own `liftSeq`
definition, so both are exact for every base.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

/-- The spec's lift of a wire number around a 64-bit position, in the words
core's displacement reads. -/
theorem liftSeq_words (base : U64) (s : U32) :
    TcpSpec.liftSeq base.val (seq s) = (base.val : Int) +
      (SerialArithmetic.signedDistance 32 (base.val % 2 ^ 32) s.val).getD (-2147483648) := by
  have hs : s.val < 2 ^ 32 := by scalar_tac
  have hw : (TcpSpec.wireSeq (base.val : Int)).toNat = base.val % 2 ^ 32 := by
    unfold TcpSpec.wireSeq TcpSpec.modulus SerialArithmetic.modulus SerialArithmetic.tcpBits
    simp only [UInt32.toNat_ofNat']
    omega
  have hq : (seq s).toNat = s.val := by
    simp only [seq, UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt hs
  unfold TcpSpec.liftSeq TcpSpec.halfSpace
  rw [hw, hq]
  rfl

/-- Core's displacement from a position's wire value to `s`. -/
theorem displacement_spec (base : U64) (s : U32) :
    ∃ w o, control.wire base = ok w ∧
      fictionet_core.serial.signed_distance 32#u32 (UScalar.cast .U64 w) (UScalar.cast .U64 s) =
        ok o ∧
      o.map (·.val) = SerialArithmetic.signedDistance 32 (base.val % 2 ^ 32) s.val := by
  obtain ⟨w, hw, hwv⟩ := wire_spec base
  obtain ⟨o, ho, hov⟩ := SerialProofs.signed_distance_spec 32#u32 (by decide)
    (UScalar.cast .U64 w) (UScalar.cast .U64 s)
  refine ⟨w, o, hw, ho, ?_⟩
  rw [hov]
  simp only [UScalar.cast_val_eq, UScalarTy.numBits]
  have w32 : w.val < 2 ^ 32 := by scalar_tac
  have s32 : s.val < 2 ^ 32 := by scalar_tac
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), hwv]
  rfl

/-- RFC 9293 section 3.4: `at_or_after base s` is `base ≤ liftSeq base s`,
for every base. -/
theorem at_or_after_spec (base : U64) (s : U32) :
    control.at_or_after base s =
      ok (decide ((base.val : Int) ≤ TcpSpec.liftSeq base.val (seq s))) := by
  obtain ⟨w, o, hw, ho, hov⟩ := displacement_spec base s
  unfold control.at_or_after
  simp only [hw, lift, bind_ok, ho]
  rw [liftSeq_words, ← hov]
  cases o with
  | none => simp
  | some d =>
    simp only [Option.map_some, Option.getD_some]
    congr 1
    simp only [decide_eq_decide, IScalar.le_equiv]
    show 0 ≤ d.val ↔ _
    omega


/-- Core's displacement is within half a cycle. -/
theorem displacement_bound {o : Option I128} {a b : Nat}
    (hov : o.map (·.val) = SerialArithmetic.signedDistance 32 a b)
    (d : I128) (hd : o = some d) : -2147483648 < d.val ∧ d.val < 2147483648 := by
  rw [hd] at hov
  unfold SerialArithmetic.signedDistance at hov
  cases hdist : SerialArithmetic.distance 32 a b with
  | none => simp only [hdist, Option.map_some, reduceCtorEq] at hov
  | some x =>
    have hx : x < 2 ^ 32 := by
      unfold SerialArithmetic.distance at hdist
      split at hdist
      · simp only [Option.some.injEq, SerialArithmetic.modulus] at hdist
        rw [← hdist]
        exact Nat.mod_lt _ (by norm_num)
      · cases hdist
    simp only [hdist, Option.map_some] at hov
    have hh : SerialArithmetic.half 32 = 2147483648 := by decide
    have hm : SerialArithmetic.modulus 32 = 4294967296 := by decide
    by_cases h1 : x < SerialArithmetic.half 32
    · simp only [h1, ↓reduceIte, Option.some.injEq, Int.ofNat_eq_natCast] at hov
      omega
    · by_cases h2 : SerialArithmetic.half 32 < x
      · simp only [h1, h2, ↓reduceIte, Option.some.injEq, hm, Int.ofNat_eq_natCast] at hov
        omega
      · simp only [h1, h2, ↓reduceIte, reduceCtorEq] at hov

/-- A 64-bit word cast to `i128` keeps its value. -/
theorem hcast128 (x : U64) : (UScalar.hcast .I128 x : I128).val = x.val := by
  have hx : x.val < 2 ^ 64 := by scalar_tac
  rw [UScalar.hcast_val_eq]
  unfold Int.bmod
  simp only [IScalarTy.numBits]
  split <;> omega

/-- RFC 9293 section 3.4: `lift_signed base s` is `liftSeq base s`, for
every base, and at most half a cycle below it. -/
theorem lift_signed_spec (base : U64) (s : U32) :
    control.lift_signed base s ⦃ r => r.val = TcpSpec.liftSeq base.val (seq s) ∧
      (base.val : Int) - 2147483648 ≤ r.val ⦄ := by
  obtain ⟨w, o, hw, ho, hov⟩ := displacement_spec base s
  have hb : base.val < 2 ^ 64 := by scalar_tac
  have bound := displacement_bound hov
  rw [liftSeq_words, ← hov]
  unfold control.lift_signed control.HALF
  simp only [hw, lift, bind_ok, ho]
  cases o with
  | none =>
    simp only [Option.map_none, Option.getD_none]
    step* <;> simp only [hcast128] at * <;> scalar_tac
  | some d =>
    have := bound d rfl
    simp only [Option.map_some, Option.getD_some]
    step* <;> simp only [hcast128] at * <;> scalar_tac

#print axioms at_or_after_spec
#print axioms lift_signed_spec

end TcpEngineRefines

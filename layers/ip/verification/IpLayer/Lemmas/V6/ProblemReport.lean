import IpLayer.Effect.V6.ProblemOf
import Ipv6Walk

/-! # The Parameter Problem a refused IPv6 packet reports

`problemOf_report`: when `v6.problem_of` answers a Parameter Problem for a
decoder refusal, its code is at most 3, the RFC model of the refusal
(`Ipv6Walk.spec6`) reports a Parameter Problem with that code and pointer, and
the problem is of group 2 exactly when the refusal is an unrecognized option
whose action is 2 (RFC 8200 section 4.2). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open FictionetSpec.Ip

set_option autoImplicit false

namespace IpLayerV6

/-- `U32::MAX` as a `usize` is `U32.max`. -/
theorem u32_max_usize : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = U32.max := by
  rw [U32.cast_Usize_val_eq]; simp [U32.max, U32.numBits]; rfl

/-- An offset no larger than `U32::MAX` keeps its value as a `u32`. -/
theorem cast_u32_of_le (u : Usize) (hle : ¬ (u > UScalar.cast .Usize core.num.U32.MAX)) :
    (UScalar.cast .U32 u : U32).val = u.val := by
  have hu : u.val ≤ U32.max := by
    have : ¬ (UScalar.cast .Usize core.num.U32.MAX : Usize).val < u.val := fun h => hle h
    rw [u32_max_usize] at this; omega
  rw [UScalar.cast_val_eq]
  have : U32.max < 2 ^ UScalarTy.U32.numBits := by simp [U32.max, U32.numBits]
  exact Nat.mod_eq_of_lt (by omega)

theorem problemOf_report (refusal : fictionet_proto_ip.ipv6.Error) :
    match IpEffect.problemOf refusal with
    | none => True
    | some prob =>
      ∃ err, Ipv6Walk.spec6 refusal = some err ∧
        prob.code.val ≤ 3 ∧
        err.report = .parameterProblem prob.code.val prob.pointer.val ∧
        (prob.group = true ↔ ∃ pos, err = .optionUnrecognized pos 2) := by
  cases refusal with
  | Truncated | BadVersion | ExtOverrun _ | OptionOverrun _ | OptionLimit _ | IpsecMalformed _ => exact trivial
  | OptionUnrecognized pos act =>
    by_cases hlt2 : act < 2#u8
    · simp only [IpEffect.problemOf, hlt2, ↓reduceIte]
    · by_cases hgt : pos > UScalar.cast .Usize core.num.U32.MAX
      · simp only [IpEffect.problemOf, IpEffect.problemAt, hlt2, hgt, ↓reduceIte]
      · have hge2 : 2 ≤ act.val := by scalar_tac
        simp only [IpEffect.problemOf, IpEffect.problemAt, hlt2, hgt, ↓reduceIte]
        refine ⟨.optionUnrecognized pos.val act.val, rfl, by decide,
          by simp [Ipv6Error.report, hge2, cast_u32_of_le pos hgt], ?_⟩
        simp only [Ipv6Error.optionUnrecognized.injEq, decide_eq_true_eq]
        exact ⟨fun h2 => ⟨pos.val, rfl, by rw [h2]; rfl⟩, fun ⟨_, _, h2⟩ => UScalar.eq_of_val_eq h2⟩
  | HopByHopMisplaced pos =>
    by_cases hgt : pos > UScalar.cast .Usize core.num.U32.MAX
    · simp only [IpEffect.problemOf, IpEffect.problemAt, hgt, ↓reduceIte]
    · simp only [IpEffect.problemOf, IpEffect.problemAt, hgt, ↓reduceIte]
      exact ⟨.hopByHopMisplaced pos.val, rfl, by decide,
        by simp [Ipv6Error.report, cast_u32_of_le pos hgt], by simp⟩
  | RoutingUnrecognized pos =>
    by_cases hgt : pos > UScalar.cast .Usize core.num.U32.MAX
    · simp only [IpEffect.problemOf, IpEffect.problemAt, hgt, ↓reduceIte]
    · simp only [IpEffect.problemOf, IpEffect.problemAt, hgt, ↓reduceIte]
      exact ⟨.routingUnrecognized pos.val, rfl, by decide,
        by simp [Ipv6Error.report, cast_u32_of_le pos hgt], by simp⟩
  | FragmentMisaligned =>
    have hng : ¬ (4#usize > UScalar.cast .Usize core.num.U32.MAX) := by
      intro h
      have : U32.max < 4 := by rw [← u32_max_usize]; exact h
      have : (4 : Nat) ≤ U32.max := by simp [U32.max, U32.numBits]
      omega
    simp only [IpEffect.problemOf, IpEffect.problemAt, hng, ↓reduceIte]
    exact ⟨.fragmentMisaligned, rfl, by decide,
      by simp [Ipv6Error.report, cast_u32_of_le 4#usize hng], by simp⟩
  | FragmentCut pos =>
    by_cases hgt : pos > UScalar.cast .Usize core.num.U32.MAX
    · simp only [IpEffect.problemOf, IpEffect.problemAt, hgt, ↓reduceIte]
    · simp only [IpEffect.problemOf, IpEffect.problemAt, hgt, ↓reduceIte]
      exact ⟨.fragmentCut pos.val, rfl, by decide,
        by simp [Ipv6Error.report, cast_u32_of_le pos hgt], by simp⟩
  | FragmentTooLong pos =>
    by_cases hgt : pos > UScalar.cast .Usize core.num.U32.MAX
    · simp only [IpEffect.problemOf, IpEffect.problemAt, hgt, ↓reduceIte]
    · simp only [IpEffect.problemOf, IpEffect.problemAt, hgt, ↓reduceIte]
      exact ⟨.fragmentTooLong pos.val, rfl, by decide,
        by simp [Ipv6Error.report, cast_u32_of_le pos hgt], by simp⟩
  | FirstFragmentIncomplete =>
    have hng : ¬ (0#usize > UScalar.cast .Usize core.num.U32.MAX) := by
      intro h; have : (0#usize : Usize).val = 0 := rfl; scalar_tac
    simp only [IpEffect.problemOf, IpEffect.problemAt, hng, ↓reduceIte]
    exact ⟨.firstFragmentIncomplete, rfl, by decide,
      by simp [Ipv6Error.report, cast_u32_of_le 0#usize hng], by simp⟩
  | JumboMalformed pos =>
    by_cases hgt : pos > UScalar.cast .Usize core.num.U32.MAX
    · simp only [IpEffect.problemOf, IpEffect.problemAt, hgt, ↓reduceIte]
    · simp only [IpEffect.problemOf, IpEffect.problemAt, hgt, ↓reduceIte]
      exact ⟨.jumboMalformed pos.val, rfl, by decide,
        by simp [Ipv6Error.report, cast_u32_of_le pos hgt], by simp⟩

end IpLayerV6

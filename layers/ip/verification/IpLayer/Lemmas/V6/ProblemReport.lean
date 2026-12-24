import IpLayer.Effect.V6.ProblemOf
import Ipv6Walk

/-! # The Parameter Problem a refused IPv6 packet reports

`problemOf_report`: when `v6.problem_of` answers a Parameter Problem for a
decoder refusal, its code is at most 3, the RFC model of the refusal
(`Ipv6Walk.spec6`) reports a Parameter Problem with that code and pointer, and
the problem is of group 2 exactly when the refusal is an unrecognized option
whose action is 2 (RFC 8200 section 4.2). When it answers none, the rules let a
host be silent about the error, or the packet is cut short, of another version,
or has a malformed AH or ESP header. -/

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

/-- A Pointer has no number for an octet past `U32::MAX`, so the host may be silent about an error there. -/
private theorem silent_of_far {e : Ipv6Error} {code : Nat} (at_ : Usize) (group : Bool)
    (far : at_ > UScalar.cast .Usize core.num.U32.MAX) (report : e.report = .parameterProblem code at_.val) :
    e.AllowedReport group .silent := by
  have past : (UScalar.cast .Usize core.num.U32.MAX : Usize).val < at_.val := far
  rw [u32_max_usize] at past
  have : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
  exact .inl ⟨rfl, code, at_.val, report, by omega⟩

theorem problemOf_report (refusal : fictionet_proto_ip.ipv6.Error) :
    match IpEffect.problemOf refusal with
    | none => ∀ err, Ipv6Walk.spec6 refusal = some err → err = .truncated ∨ err = .badVersion ∨
        (∃ at_, err = .ipsecMalformed at_) ∨ ∀ group, err.AllowedReport group .silent
    | some prob =>
      ∃ err, Ipv6Walk.spec6 refusal = some err ∧
        prob.code.val ≤ 3 ∧
        err.report = .parameterProblem prob.code.val prob.pointer.val ∧
        (prob.group = true ↔ ∃ pos, err = .optionUnrecognized pos 2) := by
  cases refusal with
  | Truncated => exact fun _ same => .inl (Option.some.inj same).symm
  | BadVersion => exact fun _ same => .inr (.inl (Option.some.inj same).symm)
  | ExtOverrun _ | OptionOverrun _ =>
    intro _ same
    obtain rfl := Option.some.inj same
    exact .inr (.inr (.inr fun _ => .inr (.inl rfl)))
  | OptionLimit _ => exact fun _ same => nomatch same
  | IpsecMalformed at_ => exact fun _ same => .inr (.inr (.inl ⟨at_.val, (Option.some.inj same).symm⟩))
  | OptionUnrecognized pos act =>
    by_cases hlt2 : act < 2#u8
    · simp only [IpEffect.problemOf, hlt2, ↓reduceIte]
      intro _ same
      obtain rfl := Option.some.inj same
      refine .inr (.inr (.inr fun _ => .inr ?_))
      obtain zero | one : act.val = 0 ∨ act.val = 1 := by scalar_tac
      · rw [zero]; rfl
      · rw [one]; rfl
    · by_cases hgt : pos > UScalar.cast .Usize core.num.U32.MAX
      · simp only [IpEffect.problemOf, IpEffect.problemAt, hlt2, hgt, ↓reduceIte]
        intro _ same
        obtain rfl := Option.some.inj same
        exact .inr (.inr (.inr fun group => silent_of_far pos group hgt (code := 2)
          (by rw [Ipv6Error.report, ite_eq_left (by scalar_tac)])))
      · have hge2 : 2 ≤ act.val := by scalar_tac
        simp only [IpEffect.problemOf, IpEffect.problemAt, hlt2, hgt, ↓reduceIte]
        refine ⟨.optionUnrecognized pos.val act.val, rfl, by decide,
          by simp [Ipv6Error.report, hge2, cast_u32_of_le pos hgt], ?_⟩
        simp only [Ipv6Error.optionUnrecognized.injEq, decide_eq_true_eq]
        exact ⟨fun h2 => ⟨pos.val, rfl, by rw [h2]; rfl⟩, fun ⟨_, _, h2⟩ => UScalar.eq_of_val_eq h2⟩
  | HopByHopMisplaced pos =>
    by_cases hgt : pos > UScalar.cast .Usize core.num.U32.MAX
    · simp only [IpEffect.problemOf, IpEffect.problemAt, hgt, ↓reduceIte]
      intro _ same
      obtain rfl := Option.some.inj same
      exact .inr (.inr (.inr fun group => silent_of_far pos group hgt rfl))
    · simp only [IpEffect.problemOf, IpEffect.problemAt, hgt, ↓reduceIte]
      exact ⟨.hopByHopMisplaced pos.val, rfl, by decide,
        by simp [Ipv6Error.report, cast_u32_of_le pos hgt], by simp⟩
  | RoutingUnrecognized pos =>
    by_cases hgt : pos > UScalar.cast .Usize core.num.U32.MAX
    · simp only [IpEffect.problemOf, IpEffect.problemAt, hgt, ↓reduceIte]
      intro _ same
      obtain rfl := Option.some.inj same
      exact .inr (.inr (.inr fun group => silent_of_far pos group hgt rfl))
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
      intro _ same
      obtain rfl := Option.some.inj same
      exact .inr (.inr (.inr fun group => silent_of_far pos group hgt rfl))
    · simp only [IpEffect.problemOf, IpEffect.problemAt, hgt, ↓reduceIte]
      exact ⟨.fragmentCut pos.val, rfl, by decide,
        by simp [Ipv6Error.report, cast_u32_of_le pos hgt], by simp⟩
  | FragmentTooLong pos =>
    by_cases hgt : pos > UScalar.cast .Usize core.num.U32.MAX
    · simp only [IpEffect.problemOf, IpEffect.problemAt, hgt, ↓reduceIte]
      intro _ same
      obtain rfl := Option.some.inj same
      exact .inr (.inr (.inr fun group => silent_of_far pos group hgt rfl))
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
      intro _ same
      obtain rfl := Option.some.inj same
      exact .inr (.inr (.inr fun group => silent_of_far pos group hgt rfl))
    · simp only [IpEffect.problemOf, IpEffect.problemAt, hgt, ↓reduceIte]
      exact ⟨.jumboMalformed pos.val, rfl, by decide,
        by simp [Ipv6Error.report, cast_u32_of_le pos hgt], by simp⟩

/-- What `problemOf_report` says of silence is false of an unknown option of action 11 at octet 42: a packet with it
that was not sent to a group must be answered (RFC 8200 section 4.2). -/
theorem unknown_option_not_silent :
    ¬ ∀ err, Ipv6Walk.spec6 (.OptionUnrecognized 42#usize 3#u8) = some err → err = .truncated ∨ err = .badVersion ∨
      (∃ at_, err = .ipsecMalformed at_) ∨ ∀ group, err.AllowedReport group .silent := by
  intro silent
  rcases silent _ rfl with h | h | ⟨_, h⟩ | allowed
  · cases h
  · cases h
  · cases h
  · rcases allowed false with ⟨_, code, pointer, report, far⟩ | same
    · change ErrorReport.parameterProblem 2 42 = _ at report
      cases report
      omega
    · change ErrorReport.silent = .parameterProblem 2 42 at same
      cases same

#print axioms problemOf_report
#print axioms unknown_option_not_silent

end IpLayerV6

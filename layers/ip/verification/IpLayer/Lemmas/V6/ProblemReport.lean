import IpLayer.Effect.V6.ProblemOf
import IpLayer.Top.Form.HostError6
import IpLayer.Lemmas.V6.Base.WalkChainOptionLimits
import IpLayer.Lemmas.V6.Base.WalkErrors
import Ipv6DecodeField
import Ipv6DecodeStep

/-! # The Parameter Problem an IPv6 packet earns at this host

`problemOf_report` is the spec of `v6::problem_of`, in terms of the errors RFC 8200 gives the
packet at a host without IPsec: the answer is the report of an error the packet has, and with
no answer no error a node must reject for asks for a message. `refusal_report` is its case for a
decoder refusal (`hostError6`), and `named_error_silent` says of the error `hostError6` names that the
rules let a host be silent about it, unless the packet is cut short or of another version. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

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

/-- The report of a refusal `problemOfRefusal` answers for. When it answers none, the rules let the host be silent
about the error, or the packet is cut short or of another version. -/
theorem refusal_report (refusal : fictionet_proto_ip.ipv6.Error) :
    match IpEffect.problemOfRefusal refusal with
    | none => ∀ err, hostError6 (.Err refusal) = some err → err = .truncated ∨ err = .badVersion ∨
        ∀ group, err.AllowedReport group .silent
    | some prob =>
      ∃ err, hostError6 (.Err refusal) = some err ∧ prob.code.val ≤ 3 ∧
        err.report = .parameterProblem prob.code.val prob.pointer.val ∧
        (prob.group = true ↔ ∃ pos, err = .optionUnrecognized pos 2) := by
  cases refusal with
  | Truncated => exact fun _ same => .inl (Option.some.inj same).symm
  | BadVersion => exact fun _ same => .inr (.inl (Option.some.inj same).symm)
  | ExtOverrun _ | OptionOverrun _ =>
    intro _ same
    obtain rfl := Option.some.inj same
    exact .inr (.inr fun _ => .inr (.inl rfl))
  | OptionLimit _ => exact fun _ same => nomatch same
  | OptionUnrecognized pos act =>
    by_cases hlt2 : act < 2#u8
    · simp only [IpEffect.problemOfRefusal, hlt2, ↓reduceIte]
      intro _ same
      obtain rfl := Option.some.inj same
      refine .inr (.inr fun _ => .inr ?_)
      obtain zero | one : act.val = 0 ∨ act.val = 1 := by scalar_tac
      · rw [zero]; rfl
      · rw [one]; rfl
    · by_cases hgt : pos > UScalar.cast .Usize core.num.U32.MAX
      · simp only [IpEffect.problemOfRefusal, IpEffect.problemAt, hlt2, hgt, ↓reduceIte]
        intro _ same
        obtain rfl := Option.some.inj same
        exact .inr (.inr fun group => silent_of_far pos group hgt (code := 2)
          (by rw [Ipv6Error.report, ite_eq_left (by scalar_tac)]))
      · have hge2 : 2 ≤ act.val := by scalar_tac
        simp only [IpEffect.problemOfRefusal, IpEffect.problemAt, hlt2, hgt, ↓reduceIte]
        refine ⟨.optionUnrecognized pos.val act.val, rfl, by decide,
          by simp [Ipv6Error.report, hge2, cast_u32_of_le pos hgt], ?_⟩
        simp only [Ipv6Error.optionUnrecognized.injEq, decide_eq_true_eq]
        exact ⟨fun h2 => ⟨pos.val, rfl, by rw [h2]; rfl⟩, fun ⟨_, _, h2⟩ => UScalar.eq_of_val_eq h2⟩
  | HopByHopMisplaced pos | IpsecMalformed _ pos =>
    by_cases hgt : pos > UScalar.cast .Usize core.num.U32.MAX
    · simp only [IpEffect.problemOfRefusal, IpEffect.problemAt, hgt, ↓reduceIte]
      intro _ same
      obtain rfl := Option.some.inj same
      exact .inr (.inr fun group => silent_of_far pos group hgt rfl)
    · simp only [IpEffect.problemOfRefusal, IpEffect.problemAt, hgt, ↓reduceIte]
      exact ⟨_, rfl, by decide, by simp [Ipv6Error.report, cast_u32_of_le pos hgt], by simp⟩
  | RoutingUnrecognized pos =>
    by_cases hgt : pos > UScalar.cast .Usize core.num.U32.MAX
    · simp only [IpEffect.problemOfRefusal, IpEffect.problemAt, hgt, ↓reduceIte]
      intro _ same
      obtain rfl := Option.some.inj same
      exact .inr (.inr fun group => silent_of_far pos group hgt rfl)
    · simp only [IpEffect.problemOfRefusal, IpEffect.problemAt, hgt, ↓reduceIte]
      exact ⟨_, rfl, by decide, by simp [Ipv6Error.report, cast_u32_of_le pos hgt], by simp⟩
  | FragmentMisaligned =>
    have hng : ¬ (4#usize > UScalar.cast .Usize core.num.U32.MAX) := by
      intro h
      have : U32.max < 4 := by rw [← u32_max_usize]; exact h
      have : (4 : Nat) ≤ U32.max := by simp [U32.max, U32.numBits]
      omega
    simp only [IpEffect.problemOfRefusal, IpEffect.problemAt, hng, ↓reduceIte]
    exact ⟨_, rfl, by decide, by simp [Ipv6Error.report, cast_u32_of_le 4#usize hng], by simp⟩
  | FragmentCut pos =>
    by_cases hgt : pos > UScalar.cast .Usize core.num.U32.MAX
    · simp only [IpEffect.problemOfRefusal, IpEffect.problemAt, hgt, ↓reduceIte]
      intro _ same
      obtain rfl := Option.some.inj same
      exact .inr (.inr fun group => silent_of_far pos group hgt rfl)
    · simp only [IpEffect.problemOfRefusal, IpEffect.problemAt, hgt, ↓reduceIte]
      exact ⟨_, rfl, by decide, by simp [Ipv6Error.report, cast_u32_of_le pos hgt], by simp⟩
  | FragmentTooLong pos =>
    by_cases hgt : pos > UScalar.cast .Usize core.num.U32.MAX
    · simp only [IpEffect.problemOfRefusal, IpEffect.problemAt, hgt, ↓reduceIte]
      intro _ same
      obtain rfl := Option.some.inj same
      exact .inr (.inr fun group => silent_of_far pos group hgt rfl)
    · simp only [IpEffect.problemOfRefusal, IpEffect.problemAt, hgt, ↓reduceIte]
      exact ⟨_, rfl, by decide, by simp [Ipv6Error.report, cast_u32_of_le pos hgt], by simp⟩
  | FirstFragmentIncomplete =>
    have hng : ¬ (0#usize > UScalar.cast .Usize core.num.U32.MAX) := by
      intro h; have : (0#usize : Usize).val = 0 := rfl; scalar_tac
    simp only [IpEffect.problemOfRefusal, IpEffect.problemAt, hng, ↓reduceIte]
    exact ⟨_, rfl, by decide, by simp [Ipv6Error.report, cast_u32_of_le 0#usize hng], by simp⟩
  | JumboMalformed pos =>
    by_cases hgt : pos > UScalar.cast .Usize core.num.U32.MAX
    · simp only [IpEffect.problemOfRefusal, IpEffect.problemAt, hgt, ↓reduceIte]
      intro _ same
      obtain rfl := Option.some.inj same
      exact .inr (.inr fun group => silent_of_far pos group hgt rfl)
    · simp only [IpEffect.problemOfRefusal, IpEffect.problemAt, hgt, ↓reduceIte]
      exact ⟨_, rfl, by decide, by simp [Ipv6Error.report, cast_u32_of_le pos hgt], by simp⟩

/-- An error this host sends no message about: its report is silent, or an extension header or
an option runs past its end. -/
def Unsaid (e : Ipv6Error) : Prop :=
  e.report = .silent ∨ (∃ at_, e = .extOverrun at_) ∨ ∃ at_, e = .optionOverrun at_

/-- The Next Header field `ipv6.decode` returns for an AH or ESP is the one that names it. -/
theorem decode_ipsec_field (p : Slice U8) {h : fictionet_proto_ip.ipv6.Packet}
    (run : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h))
    {protocol : U8} {at_ : Usize} (ends : h.tail = .Ipsec protocol at_) :
    ipsecField (ipv6Walk Ipv6Walk.C (wire p.val)) 6 = some h.field.val := by
  have walked := Ipv6DecodeStep.spec_and (Ipv6Walk.decode_spec Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper p)
    (Ipv6DecodeField.decode_ipsec_field_spec p)
  rw [run, WP.spec_ok, ← wire_eq] at walked
  unfold ipsecField
  have named : h.field.val = (match (ipv6Walk Ipv6Walk.C (wire p.val)).exts.getLast? with
      | some last => last.pos
      | none => 6) := walked.2 protocol at_ ends
  rw [walked.1.1, ends, named]
  dsimp only [Ipv6Walk.tailSpec]
  cases (ipv6Walk Ipv6Walk.C (wire p.val)).exts.getLast? <;> rfl

/-- So is the field `ipv6.decode` gives beside a malformed AH or ESP, and the packet is whole. -/
theorem decode_malformed_field (p : Slice U8) {at_ field : Usize}
    (run : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Err (.IpsecMalformed at_ field))) :
    (wire p.val).length ≥ 40 ∧ v6Version (wire p.val) = 6 ∧
      40 + v6PacketPayloadLength (wire p.val) ≤ (wire p.val).length ∧
      ipsecField (ipv6Walk Ipv6Walk.C (wire p.val)) 6 = some field.val := by
  have walked := Ipv6DecodeStep.spec_and (Ipv6Walk.decode_spec Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper p)
    (Ipv6DecodeField.decode_ipsec_field_spec p)
  rw [run, WP.spec_ok, ← wire_eq] at walked
  have there : Ipv6HasError Ipv6Walk.C (wire p.val) (.ipsecMalformed at_.val) := walked.1.1
  obtain ⟨es, stop, mem⟩ := error_of_walk there rfl nofun nofun
  obtain rfl := (ipv6Walk_ipsecAlone Ipv6Walk.C (wire p.val) at_.val).2 es stop mem
  refine ⟨there.1, there.2.1, ?_, ?_⟩
  · rcases there.2.2 with early | whole
    · exact absurd early (earlyHbhError_ne_ipsec _ _ _)
    · exact whole.1
  · unfold ipsecField
    have named : field.val = (match (ipv6Walk Ipv6Walk.C (wire p.val)).exts.getLast? with
        | some last => last.pos
        | none => 6) := walked.2 at_ field rfl
    rw [stop, named]
    cases (ipv6Walk Ipv6Walk.C (wire p.val)).exts.getLast? <;> rfl

theorem problemAt_none {pos : Usize} {code : U8} {group : Bool} (h : IpEffect.problemAt pos code group = none) :
    2 ^ 32 ≤ pos.val := by
  unfold IpEffect.problemAt at h
  split at h
  · rename_i past
    have past : (UScalar.cast .Usize core.num.U32.MAX : Usize).val < pos.val := past
    rw [u32_max_usize] at past
    have : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
    omega
  · cases h

/-- A packet the decoder refuses has the error `hostError6` names, if any, at this host. -/
theorem host_error_of_refusal (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (p : Slice U8) {refusal : fictionet_proto_ip.ipv6.Error}
    (run : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Err refusal))
    (e : Ipv6Error) (named : hostError6 (.Err refusal) = some e) :
    Ipv6HasError (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire p.val) e := by
  have there := Ipv6Walk.decode_spec Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper p
  rw [run, WP.spec_ok, ← wire_eq] at there
  rw [ipv6HasError_hostOf]
  cases refusal with
  | OptionLimit _ => simp [hostError6, Ipv6Walk.spec6] at named
  | IpsecMalformed at_ field =>
    obtain rfl : _ = e := Option.some.inj named
    obtain ⟨long, version, whole, is⟩ := decode_malformed_field p run
    exact .inr ⟨long, version, whole, _, is, rfl⟩
  | _ =>
    obtain rfl : _ = e := Option.some.inj named
    exact .inl ⟨And.left there, by simp⟩

/-- What `v6.problem_of` answers for what `ipv6.decode` said of the packet `p`: a Parameter Problem
is the report of an error `p` has at this host, `hostError6` by name; with none, no error of `p` that a node must
reject for asks this host for a message, unless `p` has 2^32 octets or more and the error lies
past every pointer, or `p` breaks a receive option limit, for which it is dropped in silence. -/
theorem problemOf_report (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (p : Slice U8) (decoded : core.result.Result fictionet_proto_ip.ipv6.Packet fictionet_proto_ip.ipv6.Error)
    (run : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok decoded) :
    v6.problem_of decoded ⦃ answer => match answer with
      | some problem => ∃ e, Ipv6HasError (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire p.val) e ∧
          problem.code.val ≤ 3 ∧ e.report = .parameterProblem problem.code.val problem.pointer.val ∧
          (problem.group = true ↔ ∃ pos, e = .optionUnrecognized pos 2) ∧ hostError6 decoded = some e
      | none => ∀ e, Ipv6HasError (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire p.val) e →
          e.mandatory = true → Unsaid e ∨ 2 ^ 32 ≤ limit6 (wire p.val) ∨
            ipv6OptionLimitAt (protocolConfig6 (hostOf c e4 e6 g4 g6)) 8 (wire p.val) ≠ none ⦄ := by
  have limit : limit6 (wire p.val) = 40 + v6PacketPayloadLength (wire p.val) := rfl
  have answers := Ipv6Walk.decode_spec Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper p
  rw [run, WP.spec_ok, ← wire_eq] at answers
  -- An unrecognized Next Header here is an AH or ESP there.
  have named : ∀ e, Ipv6HasError (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire p.val) e →
      Ipv6HasError Ipv6Walk.C (wire p.val) e ∨ ∃ field,
        ipsecField (ipv6Walk Ipv6Walk.C (wire p.val)) 6 = some field ∧ e = .nextHeaderUnrecognized field ∧
        40 + v6PacketPayloadLength (wire p.val) ≤ (wire p.val).length ∧ 40 ≤ (wire p.val).length ∧
        v6Version (wire p.val) = 6 := by
    intro e has
    rcases (ipv6HasError_hostOf c e4 e6 g4 g6 _ e).mp has with h | ⟨long, version, whole, field, is, rfl⟩
    · exact .inl h.1
    · exact .inr ⟨field, is, rfl, whole, long, version⟩
  cases decoded with
  | Ok h =>
    obtain ⟨ends, long, whole, version, -⟩ := answers
    -- The errors of an accepted packet are those of an AH or ESP.
    have accepted : ∀ e, Ipv6HasError Ipv6Walk.C (wire p.val) e → e.mandatory = true → Unsaid e := by
      intro e has must
      by_cases short : e = .truncated ∨ e = .badVersion
      · rcases short with rfl | rfl <;> exact .inl rfl
      · obtain ⟨es, stop, -⟩ := error_of_walk has must (fun x => short (.inl x)) (fun x => short (.inr x))
        rw [ends] at stop; cases stop
    cases tail : h.tail with
    | Ipsec protocol at_ =>
      have is := decode_ipsec_field p run tail
      have answered : v6.problem_of (.Ok h) = ok (IpEffect.problemOfRefusal (.IpsecMalformed at_ h.field)) := by
        rw [IpEffect.problem_of_eq]; simp only [IpEffect.problemOf, tail, IpEffect.problemOfRefusal]
      rw [answered, WP.spec_ok]
      have report := refusal_report (.IpsecMalformed at_ h.field)
      cases answer : IpEffect.problemOfRefusal (.IpsecMalformed at_ h.field) with
      | some problem =>
        rw [answer] at report
        obtain ⟨err, named, report⟩ := report
        obtain rfl : _ = err := Option.some.inj named
        exact ⟨_, (ipv6HasError_hostOf c e4 e6 g4 g6 _ _).mpr (.inr ⟨long, version, whole, _, is, rfl⟩),
          report.1, report.2.1, report.2.2, rfl⟩
      | none =>
        intro e has must
        rcases named e has with there | ⟨field, is', rfl, -⟩
        · exact .inl (accepted e there must)
        · rw [is] at is'; cases is'
          have past := problemAt_none answer
          have inside := ipv6Walk_ipsecField Ipv6Walk.C (wire p.val) is
          exact .inr (.inl (by omega))
    | Upper _ _ | NoNext _ | Fragment _ =>
      have answered : v6.problem_of (.Ok h) = ok none := by
        rw [IpEffect.problem_of_eq]; simp only [IpEffect.problemOf, tail]
      rw [answered, WP.spec_ok]
      intro e has must
      rcases named e has with there | ⟨field, is, -⟩
      · exact .inl (accepted e there must)
      · rw [tail] at ends; simp [ipsecField, ends, Ipv6Walk.tailSpec] at is
  | Err refusal =>
    have answered : v6.problem_of (.Err refusal) = ok (IpEffect.problemOfRefusal refusal) := IpEffect.problem_of_eq _
    rw [answered, WP.spec_ok]
    by_cases limited : ∃ at_, refusal = .OptionLimit at_
    · obtain ⟨at_, rfl⟩ := limited
      have found : ipv6OptionLimitAt Ipv6Walk.C 8 (wire p.val) = some at_.val := answers
      simp only [IpEffect.problemOfRefusal, ipv6OptionLimitAt_hostOf, found]
      exact fun _ _ _ => .inr (.inr nofun)
    have report := refusal_report refusal
    obtain ⟨err, spec, there⟩ : ∃ err, Ipv6Walk.spec6 refusal = some err ∧ Ipv6HasError Ipv6Walk.C (wire p.val) err := by
      cases refusal <;> first | exact absurd ⟨_, rfl⟩ limited | exact ⟨_, rfl, And.left answers⟩
    cases answer : IpEffect.problemOfRefusal refusal with
    | some problem =>
      rw [answer] at report
      obtain ⟨e, named, report⟩ := report
      exact ⟨e, host_error_of_refusal c e4 e6 g4 g6 p run e named, report.1, report.2.1, report.2.2, named⟩
    | none =>
      intro e has must
      by_cases short : e = .truncated ∨ e = .badVersion
      · rcases short with rfl | rfl <;> exact .inl (.inl rfl)
      have quiet : (Unsaid err ∧ (∀ at_ field, refusal ≠ .IpsecMalformed at_ field) ∧
            err ≠ .fragmentMisaligned ∧ ∀ at_, err ≠ .fragmentTooLong at_) ∨
          (∃ code pointer, err.report = .parameterProblem code pointer ∧ 2 ^ 32 ≤ pointer) ∨
          ∃ at_ field, refusal = .IpsecMalformed at_ field ∧ 2 ^ 32 ≤ field.val := by
        cases refusal with
        | OptionLimit _ => exact absurd ⟨_, rfl⟩ limited
        | Truncated | BadVersion => obtain rfl : _ = err := Option.some.inj spec; exact .inl ⟨.inl rfl, by simp⟩
        | ExtOverrun at_ => obtain rfl : _ = err := Option.some.inj spec; exact .inl ⟨.inr (.inl ⟨_, rfl⟩), by simp⟩
        | OptionOverrun at_ => obtain rfl : _ = err := Option.some.inj spec; exact .inl ⟨.inr (.inr ⟨_, rfl⟩), by simp⟩
        | OptionUnrecognized at_ action =>
          obtain rfl : _ = err := Option.some.inj spec
          by_cases low : action < 2#u8
          · have low' : ¬ 2 ≤ action.val := by scalar_tac
            exact .inl ⟨.inl (by simp [Ipv6Error.report, low']), by simp⟩
          · have high : 2 ≤ action.val := by scalar_tac
            simp only [IpEffect.problemOfRefusal, low, ↓reduceIte] at answer
            exact .inr (.inl ⟨2, at_.val, by simp [Ipv6Error.report, high], problemAt_none answer⟩)
        | FragmentMisaligned => exact absurd (problemAt_none answer) (by simp)
        | FirstFragmentIncomplete => exact absurd (problemAt_none answer) (by simp)
        | IpsecMalformed at_ field => exact .inr (.inr ⟨at_, field, rfl, problemAt_none answer⟩)
        | FragmentCut at_ | HopByHopMisplaced at_ | RoutingUnrecognized at_ | FragmentTooLong at_ | JumboMalformed at_ =>
          obtain rfl : _ = err := Option.some.inj spec
          exact .inr (.inl ⟨_, at_.val, rfl, problemAt_none answer⟩)
      have must' : err.mandatory = true := by
        cases refusal <;> first
          | exact absurd ⟨_, rfl⟩ limited
          | (obtain rfl : _ = err := Option.some.inj spec
             first | rfl | exact absurd (problemAt_none answer) (by simp))
      -- The decoder's error and `e` end the same walk.
      by_cases walked : refusal = .Truncated ∨ refusal = .BadVersion
      · exfalso
        have full : 40 ≤ (wire p.val).length ∧ v6Version (wire p.val) = 6 ∧
            (v6EarlyHbhError Ipv6Walk.C (wire p.val) = some e ∨ 40 + v6PacketPayloadLength (wire p.val) ≤ (wire p.val).length) := by
          rcases named e has with h | ⟨_, -, -, whole, long, version⟩
          · cases e <;> first | exact ⟨h.1, h.2.1, h.2.2.imp id And.left⟩ | simp at short
          · exact ⟨long, version, .inr whole⟩
        obtain ⟨long, version, read⟩ := full
        rcases walked with rfl | rfl <;> obtain rfl : _ = err := Option.some.inj spec
        · rcases there with cut | ⟨-, none_, cut⟩
          · omega
          · rcases read with early | whole
            · rw [none_] at early; cases early
            · omega
        · exact there.2 version
      obtain ⟨es, stop, mem⟩ := error_of_walk there must'
        (fun x => walked (.inl (by subst x; cases refusal <;> first | rfl | simp [Ipv6Walk.spec6] at spec)))
        (fun x => walked (.inr (by subst x; cases refusal <;> first | rfl | simp [Ipv6Walk.spec6] at spec)))
      rcases quiet with ⟨unsaid, notIpsec, notMisaligned, notTooLong⟩ | ⟨code, pointer, told, past⟩ | ⟨at_, field, rfl, past⟩
      · have one : es = [err] := by
          rcases ipv6Walk_error_alone _ _ stop with ⟨x, rfl⟩ | fragment
          · rw [List.mem_singleton.mp mem]
          · rcases fragment _ mem with h | ⟨at_, h⟩
            · exact absurd h notMisaligned
            · exact absurd h (notTooLong at_)
        subst one
        rcases named e has with h | ⟨field, is, -⟩
        · obtain ⟨es', stop', mem'⟩ := error_of_walk h must (fun x => short (.inl x)) (fun x => short (.inr x))
          rw [stop] at stop'; cases stop'
          rw [List.mem_singleton.mp mem']; exact .inl unsaid
        · exfalso
          simp only [ipsecField, stop] at is
          split at is
          · rename_i x; cases x
          · rename_i x
            cases x
            cases refusal <;> simp [Ipv6Walk.spec6] at spec
            exact notIpsec _ _ rfl
          · cases is
      · have inside := ipv6Walk_error_inside _ _ stop mem told
        exact .inr (.inl (by omega))
      · have inside := ipv6Walk_ipsecField Ipv6Walk.C (wire p.val) (decode_malformed_field p run).2.2.2
        exact .inr (.inl (by omega))

/-- An accepted packet that earns a Parameter Problem is one read as far as an AH or ESP. -/
theorem ipsec_of_problem {decoded : core.result.Result fictionet_proto_ip.ipv6.Packet fictionet_proto_ip.ipv6.Error}
    {problem : v6.Problem} (posed : v6.problem_of decoded = ok (some problem)) :
    ∀ header, decoded = .Ok header → ∃ protocol at_, header.tail = .Ipsec protocol at_ := by
  rintro header rfl
  rw [IpEffect.problem_of_eq, ok.injEq] at posed
  cases tail : header.tail <;> simp [IpEffect.problemOf, tail] at posed ⊢

/-- When `v6.problem_of` answers none for a packet the decoder refuses, or reads as far as an AH or ESP, the rules
let the host be silent about the error `hostError6` names, or the packet is cut short or of another version. -/
theorem named_error_silent {decoded : core.result.Result fictionet_proto_ip.ipv6.Packet fictionet_proto_ip.ipv6.Error}
    {e : Ipv6Error} (ipsec : ∀ header, decoded = .Ok header → ∃ protocol at_, header.tail = .Ipsec protocol at_)
    (silent : v6.problem_of decoded = ok none) (named : hostError6 decoded = some e) :
    e = .truncated ∨ e = .badVersion ∨ ∀ group, e.AllowedReport group .silent := by
  rw [IpEffect.problem_of_eq, ok.injEq] at silent
  cases decoded with
  | Err refusal =>
    have report := refusal_report refusal
    rw [show IpEffect.problemOfRefusal refusal = none from silent] at report
    exact report e named
  | Ok header =>
    obtain ⟨protocol, at_, tail⟩ := ipsec header rfl
    have report := refusal_report (.IpsecMalformed at_ header.field)
    rw [show IpEffect.problemOfRefusal (.IpsecMalformed at_ header.field) = none by
      rw [← silent]; simp only [IpEffect.problemOf, tail, IpEffect.problemOfRefusal]] at report
    exact report e named

/-- What `named_error_silent` says is false of an unknown option of action 11 at octet 42: a packet with it
that was not sent to a group must be answered (RFC 8200 section 4.2). -/
theorem unknown_option_not_silent :
    ¬ ∀ err, hostError6 (.Err (.OptionUnrecognized 42#usize 3#u8)) = some err → err = .truncated ∨ err = .badVersion ∨
      ∀ group, err.AllowedReport group .silent := by
  intro silent
  rcases silent _ rfl with h | h | allowed
  · cases h
  · cases h
  · rcases allowed false with ⟨_, code, pointer, report, far⟩ | same
    · change ErrorReport.parameterProblem 2 42 = _ at report
      cases report
      omega
    · change ErrorReport.silent = .parameterProblem 2 42 at same
      cases same

#print axioms problemOf_report
#print axioms ipsec_of_problem
#print axioms named_error_silent
#print axioms unknown_option_not_silent

end IpLayerV6

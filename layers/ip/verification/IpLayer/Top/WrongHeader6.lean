import Ipv6Walk
import IpLayer.Lemmas.V6.Base.WalkChainEqWalkAux
import IpLayer.Top.Form.Taken
import IpLayer.Top.OverPadded

/-! # What an IPv6 packet the native decoder refuses has wrong

It has the error the decoder names and broke no limit on options before it, or it broke one. With an error
other than its length or its version, its headers do not lead to No Next Header. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6 IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

/-- A Hop-by-Hop header that comes first and has an option that stops the walk, or lacks the Payload
Length it should carry, ends the walk. -/
private theorem walk_first_stopped {cfg : HostConfig} {p : Bytes} {limit fuel : Nat} {group : Bool}
    (stopped : options cfg p group true (8 + 8 * byteAt p 41 - 2) 42 (40 + (8 + 8 * byteAt p 41)) ≠ .ok ∨
      (v6PayloadLength p = 0 ∧ v6ValidJumboField p = none)) :
    walk cfg p limit group (fuel + 1) 0 40 6 true ≠ .noNext := by
  intro ends
  rw [walk] at ends
  simp only [Nat.reduceEqDiff, Bool.true_eq_false, and_false, ↓reduceIte, true_or, beq_self_eq_true, Bool.true_and,
    Nat.reduceAdd] at ends
  rcases stopped with stopped | ⟨zero, none_⟩
  · repeat' split at ends
    all_goals first | exact absurd ‹_› stopped | cases ends
  · simp only [zero, validJumbo6, none_, Option.map_none, Option.isNone_none, beq_self_eq_true, Bool.and_self,
      ↓reduceIte] at ends
    repeat' split at ends
    all_goals cases ends

/-- The headers of a packet with such an error do not lead to No Next Header. -/
theorem walk_not_noNext_of_decode_err (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32)
    (g6 : List U128) (b : Bytes) {refusal : fictionet_proto_ip.ipv6.Error} {e : Ipv6Error}
    (named : Ipv6Walk.spec6 refusal = some e) (wrong : Ipv6HasError Ipv6Walk.C b e)
    (within : ipv6OptionLimitAt Ipv6Walk.C 8 b = none) (long : e ≠ .truncated)
    (version : e ≠ .badVersion) :
    walkFrom (hostOf c e4 e6 g4 g6) b (limit6 b) (byteAt b 6) 40 6 true ≠ .noNext := by
  obtain ⟨fixed, six, found⟩ : 40 ≤ b.length ∧ v6Version b = 6 ∧ (v6EarlyHbhError Ipv6Walk.C b = some e ∨
      (40 + v6PacketPayloadLength b ≤ b.length ∧
       (e ∈ (ipv6Walk Ipv6Walk.C b).soft ∨
        ∃ es, (ipv6Walk Ipv6Walk.C b).result = .error es ∧ e ∈ es))) := by
    cases e with
    | truncated => exact absurd rfl long
    | badVersion => exact absurd rfl version
    | _ => exact wrong
  rcases found with early | ⟨whole, walked⟩
  · unfold v6EarlyHbhError at early
    split at early
    case isFalse => cases early
    case isTrue first =>
      obtain ⟨zero, next, fits⟩ := first
      have start : byteAt b 6 = 0 := next
      have content : slice b 42 (6 + 8 * byteAt b 41) = Ipv6Walk.seg b 42 (40 + (8 + 8 * byteAt b 41)) := by
        unfold slice Ipv6Walk.seg
        rw [List.drop_take]
        congr 1; omega
      rw [content] at early
      have agree := walkOptions_ok_iff_options_ok c e4 e6 g4 g6 b (multicast6 (destination6 b)) true 40 0 zero.symm
        (8 + 8 * byteAt b 41 - 2) 42 (40 + (8 + 8 * byteAt b 41)) (by omega) (by omega) (by omega)
      unfold walkFrom
      rw [start]
      exact walk_first_stopped (.inl fun fine => by rw [(agree.mpr fine).1] at early; cases early)
  · by_cases missing : v6PayloadLength b = 0 ∧ v6NextHeader b = nhHopByHop ∧ v6ValidJumboField b = none
    · have start : byteAt b 6 = 0 := missing.2.1
      unfold walkFrom
      rw [start]
      exact walk_first_stopped (.inr ⟨missing.1, missing.2.2⟩)
    · intro ends
      rcases (walkChain_to_walkFrom c e4 e6 g4 g6 b whole missing fixed six within).no_next_error ends _ walked with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        cases refusal <;> simp [Ipv6Walk.spec6] at named

/-- An error the decoder names ends the processing of its packet, or the packet is cut short, of another version,
or has a malformed AH or ESP header. -/
theorem named6_ends {cfg : HostConfig} {p : List UInt8} {refusal : fictionet_proto_ip.ipv6.Error} {e : Ipv6Error}
    (named : Ipv6Walk.spec6 refusal = some e) (wrong : Ipv6HasError (protocolConfig6 cfg) p e) :
    e = .truncated ∨ e = .badVersion ∨ (∃ at_, e = .ipsecMalformed at_) ∨ Stops6 cfg p e := by
  cases refusal with
  | OptionLimit => simp [Ipv6Walk.spec6] at named
  | Truncated => exact .inl (Option.some.inj named).symm
  | BadVersion => exact .inr (.inl (Option.some.inj named).symm)
  | IpsecMalformed at_ => exact .inr (.inr (.inl ⟨at_.val, (Option.some.inj named).symm⟩))
  | _ =>
    obtain rfl := Option.some.inj named
    exact .inr (.inr (.inr ⟨wrong, by first | exact .inl rfl | exact .inr rfl, nofun, nofun, nofun⟩))

/-- An error the decoder names, with a message to report it, ends the processing of its packet. -/
theorem stops6_of_decode {cfg : HostConfig} {p : List UInt8} {refusal : fictionet_proto_ip.ipv6.Error} {e : Ipv6Error}
    {code pointer : Nat} (named : Ipv6Walk.spec6 refusal = some e) (wrong : Ipv6HasError (protocolConfig6 cfg) p e)
    (report : e.report = .parameterProblem code pointer) : Stops6 cfg p e := by
  rcases named6_ends named wrong with rfl | rfl | ⟨_, rfl⟩ | stops
  · cases report
  · cases report
  · cases report
  · exact stops

variable {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128} {taken : TakenAddress}
  {p : Slice U8} {refusal : fictionet_proto_ip.ipv6.Error} {e : Ipv6Error}

/-- A packet the native decoder refuses for an error has it, and breaks no limit on its options before it. -/
theorem decode6_error (decode : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Err refusal))
    (named : Ipv6Walk.spec6 refusal = some e) :
    Ipv6HasError Ipv6Walk.C (wire p.val) e ∧ ipv6OptionLimitAt Ipv6Walk.C 8 (wire p.val) = none := by
  have shown := Ipv6Walk.decode_spec Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper p
  rw [decode, WP.spec_ok] at shown
  cases refusal with
  | OptionLimit => simp [Ipv6Walk.spec6] at named
  | _ =>
    have same := Option.some.inj named
    subst same
    exact shown

/-- A packet whose options break a limit of the native decoder is one to drop in silence. -/
theorem overPadded6_of_native_limit {b : List UInt8} (limit : ipv6OptionLimitAt Ipv6Walk.C 8 b ≠ none) :
    OverPadded6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) b := by
  obtain ⟨_, broken⟩ := Option.ne_none_iff_exists'.mp limit
  exact overPadded6_of_limit ((ipv6OptionLimitAt_hostOf c e4 e6 g4 g6 8 _).trans broken)

/-- The same, of a packet the native decoder refuses for a limit. -/
theorem overPadded6_of_decode (decode : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Err refusal))
    (limit : Ipv6Walk.spec6 refusal = none) : OverPadded6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire p.val) := by
  have shown := Ipv6Walk.decode_spec Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper p
  rw [decode, WP.spec_ok, ← wire_eq] at shown
  cases refusal with
  | OptionLimit => exact overPadded6_of_native_limit (by rw [shown]; simp)
  | _ => simp [Ipv6Walk.spec6] at limit

/-- A packet that the rules count as over the limits on options and the decoder refuses for an error has an unknown option
that needs no message. -/
theorem unknownOption6 (decode : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Err refusal))
    (named : Ipv6Walk.spec6 refusal = some e) (stops : Stops6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire p.val) e)
    (over : OverPadded6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire p.val)) :
    ∃ at_ action, e = .optionUnrecognized at_ action ∧
      (action = 1 ∨ action = 3 ∧ multicast6 (destination6 (wire p.val)) = true) :=
  OverPadded6.error over ((ipv6OptionLimitAt_hostOf c e4 e6 g4 g6 8 _).trans (decode6_error decode named).2) stops

#print axioms walk_not_noNext_of_decode_err
#print axioms named6_ends
#print axioms stops6_of_decode
#print axioms decode6_error
#print axioms overPadded6_of_native_limit
#print axioms overPadded6_of_decode
#print axioms unknownOption6

end IpLayerTop

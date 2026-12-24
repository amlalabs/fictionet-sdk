import IpLayer.Top.Fragment.Refused
import IpLayer.Top.Unreported6
import StackProofs.Top.Glue.PollAnyIpV6ArrivalQuiet
import StackProofs.Top.Glue.PollAnyIpV6ArrivalHeld
import IpLayer.Lemmas.V6.ProblemReport
import IpLayer.Lemmas.V6.Reasm.ReasmNotAccOfDecodeErr

/-! # An IPv6 packet whose headers are wrong, with `any_ip` on or off

Such a packet is dropped, or the wider host accepts it and the host goes on to a Parameter
Problem about it. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV6 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open IpLayerAcceptance.Runs (Dropped6 NeedsNoMessage6)
open StackEffect.Tx (ipMem)

open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32}
  {g6 : List U128} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {s : StackDriven.IpState R MB} {q : Whole.State}

private theorem errorBind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (run : x = ok a) (rest : f a = r) : (do let y ← x; f y) = r := by rw [run, bind_ok, rest]

/-- The exact native decode-error reporting continuation after the failed
IPv6 decode, successful endpoint checks, and a native Parameter Problem. -/
def nativeV6ParameterArrival
    (s : StackDriven.IpState R MB) (now : U64) (link : fictionet_interface_packets.LinkCast)
    (p : Slice U8) (problem : v6.Problem) :
    Result (fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8))) fictionet_interface_packets.Taken ×
      StackDriven.IpState R MB) := do
  let mem := ipMem R MB
  let report := fun host => do
    let (time, ticked) ← Host.tick mem host now
    let next ← v6.parameter mem ticked time link p problem
    ok (.Done, { s with host := next })
  if s.host.icmp.len >= s.host.icmp.count then
    let settled ← Host.settle_owed mem s.host now
    if settled.icmp.len >= settled.icmp.count then ok (.Done, { s with host := settled })
    else report settled
  else report s.host

/-- A packet that does not decode is dropped, and the rules let the host be silent about it or it has a malformed AH
or ESP header; or it is one the wider host accepts, with an error a Parameter Problem reports, and the host goes on
to that report. -/
theorem native_v6_arrive_wrong (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (now : U64)
    (p : Slice U8) (mc : Bool) (refusal : fictionet_proto_ip.ipv6.Error)
    (decode : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Err refusal)) :
    let link : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
    (v6.arrive (ipMem R MB) s now link p = ok (.Done, s) ∧
      Whole.Step (hostTaking6 c e4 e6 g4 g6 s.host (wire p.val)) ipChoices q
        (.recv6 (wire p.val) mc .none) q ∧
      (Dropped6 (hostTaking6 c e4 e6 g4 g6 s.host (wire p.val)) q.loopback (wire p.val) ∨
        NeedsNoMessage6 (hostTaking6 c e4 e6 g4 g6 s.host (wire p.val)) (wire p.val) ∨
        ∃ at_, Ipv6HasError Ipv6Walk.C (wire p.val) (.ipsecMalformed at_))) ∨
    ∃ (problem : v6.Problem) (err : Ipv6Error),
      Ipv6Walk.spec6 refusal = some err ∧
      40 ≤ p.length ∧ v6Version (wire p.val) = 6 ∧
      Addressed6 (hostTaking6 c e4 e6 g4 g6 s.host (wire p.val)) (wire p.val) ∧
      Ipv6HasError (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire p.val) err ∧
      problem.code.val ≤ 3 ∧
      err.report = .parameterProblem problem.code.val problem.pointer.val ∧
      (problem.group = true ↔ ∃ pos, err = .optionUnrecognized pos 2) ∧
      v6.arrive (ipMem R MB) s now link p = nativeV6ParameterArrival s now link p problem := by
  dsimp only
  obtain ⟨parsed, run, info⟩ := ok_of_spec (Ipv6Walk.ipv6_packet_decode p)
  rw [decode, ok.injEq] at run
  subst run
  by_cases accepted : Addressed6 (hostTaking6 c e4 e6 g4 g6 s.host (wire p.val)) (wire p.val)
  swap
  · refine .inl ⟨(native_v6_arrive_not_accepted inv now p mc accepted).1,
      recv6_not_ours accepted, .inl (.inr (.inr (.inl (.inl accepted))))⟩
  have raw : match (generalizing := false) refusal with
      | .OptionLimit q => ipv6OptionLimitAt Ipv6Walk.C 8 (wire p.val) = some q.val
      | _ => match Ipv6Walk.spec6 refusal with | some err => Ipv6HasError Ipv6Walk.C (wire p.val) err | none => False := by
    cases refusal <;> exact info
  have quiet (whole : WellFormed6 (wire p.val) → ∀ position field, walkFrom (hostOf c e4 e6 g4 g6) (wire p.val)
      (limit6 (wire p.val)) (byteAt (wire p.val) 6) 40 6 true ≠ .fragment position field) :
      Whole.Step (hostTaking6 c e4 e6 g4 g6 s.host (wire p.val)) ipChoices q (.recv6 (wire p.val) mc .none) q :=
    recv6_silent (fun protocol pos taken =>
      reasm_not_acc_of_decode_err _ _ _ _ _ (wire p.val) refusal raw
        protocol pos ((accepted6_held inv).1 taken))
      fun position ⟨well, _, ⟨field, walk⟩, _⟩ => absurd (walkFrom_taking.symm ▸ walk) (whole well position field)
  obtain ⟨fixed?, fixedRun, fixedInfo⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C p)
  have ends : v6.ends (.Err refusal) p = ok (fixed?.map fun f => (f.source, f.destination)) := by
    unfold v6.ends
    exact errorBind fixedRun (by cases fixed? <;> rfl)
  cases fixed? with
  | none =>
    refine .inl ⟨?_, quiet fun ⟨long, version, _⟩ _ _ _ => by
      rcases fixedInfo with ⟨short, _⟩ | ⟨_, _, other⟩
      · exact Nat.not_lt.mpr long short
      · exact other version, .inl ?_⟩
    swap
    · rcases fixedInfo with ⟨_, short⟩ | ⟨_, other⟩
      · exact .inl ((ipv6HasError_hostOf c e4 e6 g4 g6 _ _).mpr short)
      · exact .inr (.inl ((ipv6HasError_hostOf c e4 e6 g4 g6 _ _).mpr other))
    unfold v6.arrive
    exact errorBind decode (errorBind ends rfl)
  | some fixed =>
    have fields := Ipv6FixedFields.of fixedInfo
    obtain ⟨good, ours, sourceRun, destinationRun, meaning⟩ :=
      v6_ends_hostTaking6 inv fields.len_ge_40 fields.source_eq fields.destination_eq
    obtain ⟨rfl, rfl⟩ := meaning.1 accepted
    have reach {r} (rest : (do
        let o ← v6.problem_of refusal
        match o with
        | none => ok (.Done, s)
        | some problem => nativeV6ParameterArrival s now (if mc then .Multicast else .Unicast) p problem) = r) :
        v6.arrive (ipMem R MB) s now (if mc then .Multicast else .Unicast) p = r := by
      unfold v6.arrive
      refine errorBind decode (errorBind ends ?_)
      dsimp only
      refine errorBind sourceRun ?_
      rw [ite_eq_left rfl]
      refine errorBind destinationRun ?_
      rw [ite_eq_left rfl]
      exact rest
    have code := problemOf_report refusal
    have chosen := IpEffect.problem_of_eq refusal
    cases selected : IpEffect.problemOf refusal with
    | none =>
      rw [selected] at chosen code
      exact .inl ⟨reach (errorBind chosen rfl),
        quiet (no_fragment_of_silent_refusal c e4 e6 g4 g6 (wire p.val) refusal raw selected), unreported6 decode code⟩
    | some problem =>
      rw [selected] at chosen code
      obtain ⟨err, hspec_eq, hcle, hrep_eq, hgrp_iff⟩ := code
      have rawError : Ipv6HasError Ipv6Walk.C (wire p.val) err := by
        cases refusal with
        | OptionLimit _ => simp [Ipv6Walk.spec6] at hspec_eq
        | Truncated | BadVersion | ExtOverrun _ | FragmentCut _ | OptionOverrun _
        | OptionUnrecognized _ _ | HopByHopMisplaced _ | RoutingUnrecognized _
        | FragmentMisaligned | FragmentTooLong _ | FirstFragmentIncomplete
        | IpsecMalformed _ | JumboMalformed _ =>
          simp only [Ipv6Walk.spec6, Option.some.injEq] at hspec_eq
          subst hspec_eq; exact info
      exact .inr ⟨problem, err, hspec_eq, by simpa [wire_length] using fields.len_ge_40, fields.version_6, accepted,
        (ipv6HasError_hostOf c e4 e6 g4 g6 (wire p.val) err).mpr rawError,
        hcle, hrep_eq, hgrp_iff, reach (errorBind chosen rfl)⟩

#print axioms native_v6_arrive_wrong

end StackGlue.Poll

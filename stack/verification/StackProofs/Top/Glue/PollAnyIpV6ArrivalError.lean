import IpLayer.Top.Fragment.Refused
import IpLayer.Top.Unreported6
import StackProofs.Top.Glue.PollAnyIpV6ArrivalQuiet
import StackProofs.Top.Glue.PollAnyIpV6ArrivalHeld
import IpLayer.Lemmas.V6.ProblemReport
import IpLayer.Lemmas.V6.Silence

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

/-- A packet that does not decode, or decodes to an AH or ESP, which this host does not recognize:
nothing of it is handed up. It is dropped, and the rules let the host be silent about it, or the wider
host accepts it, it has the error `hostError6` names, a Parameter Problem reports it, and the host
goes on to that report. -/
theorem native_v6_arrive_wrong (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (now : U64)
    (p : Slice U8) (mc : Bool)
    (decoded : core.result.Result fictionet_proto_ip.ipv6.Packet fictionet_proto_ip.ipv6.Error)
    (decode : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok decoded)
    (wrong : ∀ header, decoded = .Ok header → ∃ protocol at_, header.tail = .Ipsec protocol at_) :
    let link : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
    (v6.arrive (ipMem R MB) s now link p = ok (.Done, s) ∧
      Whole.Step (hostTaking6 c e4 e6 g4 g6 s.host (wire p.val)) ipChoices q
        (.recv6 (wire p.val) mc .none) q ∧
      (Dropped6 (hostTaking6 c e4 e6 g4 g6 s.host (wire p.val)) q.loopback (wire p.val) ∨
        NeedsNoMessage6 (hostTaking6 c e4 e6 g4 g6 s.host (wire p.val)) (wire p.val))) ∨
    ∃ (problem : v6.Problem) (err : Ipv6Error),
      hostError6 decoded = some err ∧
      40 ≤ p.length ∧ v6Version (wire p.val) = 6 ∧
      Addressed6 (hostTaking6 c e4 e6 g4 g6 s.host (wire p.val)) (wire p.val) ∧
      Ipv6HasError (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire p.val) err ∧
      problem.code.val ≤ 3 ∧
      err.report = .parameterProblem problem.code.val problem.pointer.val ∧
      (problem.group = true ↔ ∃ pos, err = .optionUnrecognized pos 2) ∧
      v6.arrive (ipMem R MB) s now link p = nativeV6ParameterArrival s now link p problem := by
  dsimp only
  obtain ⟨answer, posed, said⟩ := ok_of_spec (problemOf_report c e4 e6 g4 g6 p decoded decode)
  have refused : ∀ refusal, decoded = .Err refusal → match (generalizing := false) refusal with
      | .OptionLimit q => ipv6OptionLimitAt Ipv6Walk.C 8 (wire p.val) = some q.val
      | _ => match Ipv6Walk.spec6 refusal with | some err => Ipv6HasError Ipv6Walk.C (wire p.val) err | none => False := by
    rintro refusal rfl
    obtain ⟨parsed, run, info⟩ := ok_of_spec (Ipv6Walk.ipv6_packet_decode p)
    rw [decode, ok.injEq] at run
    subst run
    cases refusal <;> exact info
  have unrecognized : ∀ header, decoded = .Ok header → ∃ field, walkFrom (hostOf c e4 e6 g4 g6) (wire p.val)
      (limit6 (wire p.val)) (byteAt (wire p.val) 6) 40 6 true = .problem 1 field false := by
    rintro header rfl
    obtain ⟨pr, at_, tail⟩ := wrong header rfl
    obtain ⟨wf, _, _, _, _, jumbo, walk⟩ := native_v6_decode_ok_readback p header decode
    rw [tail] at walk
    exact (walkChain_to_walkFrom c e4 e6 g4 g6 (wire p.val) wf.2.2 jumbo wf.1 wf.2.1
      (native_v6_decode_ok_option_limit p header decode)).ipsec pr.val at_.val walk
  have none_accepted : ∀ protocol pos,
      ¬ Accepted6 (hostTaking6 c e4 e6 g4 g6 s.host (wire p.val)) (wire p.val) protocol pos := by
    intro protocol pos taken
    cases decoded with
    | Err refusal =>
      exact reasm_not_acc_of_decode_err _ _ _ _ _ (wire p.val) refusal (refused refusal rfl)
        protocol pos ((accepted6_held inv).1 taken)
    | Ok header =>
      obtain ⟨_, other⟩ := unrecognized header rfl
      exact nomatch (accepted6_taking.1 taken).2.2.symm.trans other
  by_cases accepted : Addressed6 (hostTaking6 c e4 e6 g4 g6 s.host (wire p.val)) (wire p.val)
  swap
  · exact .inl ⟨(native_v6_arrive_not_accepted inv now p mc accepted).1,
      recv6_not_ours accepted, .inl (.inr (.inr (.inl (.inl accepted))))⟩
  have read : (v6.ends decoded p = ok none ∧ ¬ (40 ≤ (wire p.val).length ∧ v6Version (wire p.val) = 6)) ∨
      ∃ source destination, v6.ends decoded p = ok (some (source, destination)) ∧
        40 ≤ (wire p.val).length ∧ v6Version (wire p.val) = 6 ∧
        source.val = v6Src (wire p.val) ∧ destination.val = v6Dst (wire p.val) := by
    cases decoded with
    | Ok header =>
      obtain ⟨wf, _, _, source, destination, _, _⟩ := native_v6_decode_ok_readback p header decode
      exact .inr ⟨_, _, rfl, wf.1, wf.2.1, source, destination⟩
    | Err refusal =>
      obtain ⟨fixed?, fixedRun, fixedInfo⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C p)
      have ends : v6.ends (.Err refusal) p = ok (fixed?.map fun f => (f.source, f.destination)) := by
        unfold v6.ends
        exact errorBind fixedRun (by cases fixed? <;> rfl)
      cases fixed? with
      | none =>
        refine .inl ⟨ends, fun ⟨long, version⟩ => ?_⟩
        rcases fixedInfo with ⟨short, -⟩ | ⟨-, other⟩
        · exact absurd long (Nat.not_le.mpr short)
        · exact absurd version other.2
      | some fixed =>
        have fields := Ipv6FixedFields.of fixedInfo
        exact .inr ⟨_, _, ends, fields.len_ge_40, fields.version_6, fields.source_eq, fields.destination_eq⟩
  rcases read with ⟨ends, short⟩ | ⟨source, destination, ends, long, version, from_, to_⟩
  · refine .inl ⟨?_, recv6_silent none_accepted fun _ input => absurd ⟨input.1.1, input.1.2.1⟩ short, .inl ?_⟩
    swap
    · by_cases long : 40 ≤ (wire p.val).length
      · exact .inr (.inl (And.intro (by omega) fun version => short ⟨long, version⟩))
      · exact .inl (Or.inl (Nat.not_le.mp long))
    unfold v6.arrive
    exact errorBind decode (errorBind ends rfl)
  · obtain ⟨good, ours, sourceRun, destinationRun, meaning⟩ := v6_ends_hostTaking6 inv long from_ to_
    obtain ⟨rfl, rfl⟩ := meaning.1 accepted
    have arrives : v6.arrive (ipMem R MB) s now (if mc then .Multicast else .Unicast) p = match answer with
        | none => ok (.Done, s)
        | some problem => nativeV6ParameterArrival s now (if mc then .Multicast else .Unicast) p problem := by
      unfold v6.arrive
      refine errorBind decode (errorBind ends ?_)
      dsimp only
      refine errorBind sourceRun ?_
      rw [ite_eq_left rfl]
      refine errorBind destinationRun ?_
      rw [ite_eq_left rfl]
      refine errorBind posed ?_
      cases answer with
      | some problem => rfl
      | none =>
        cases decoded with
        | Err refusal => rfl
        | Ok header =>
          obtain ⟨_, _, tail⟩ := wrong header rfl
          dsimp only
          rw [tail]
          exact errorBind (v6_deliver_ipsec tail) rfl
    cases answer with
    | none =>
      refine .inl ⟨arrives, recv6_silent none_accepted fun position ⟨well, _, ⟨field, walk⟩, _⟩ => ?_,
        (quiet_error6 decode wrong posed).imp_right fun ⟨e, _, stops, allowed⟩ => ⟨e, stops, allowed _⟩⟩
      rw [hostTaking6, walkFrom_taking] at walk
      cases decoded with
      | Err refusal =>
        exact (no_fragment_of_silent_refusal c e4 e6 g4 g6 (wire p.val) refusal (refused refusal rfl)
          (Result.ok_injective ((IpEffect.problem_of_eq (.Err refusal)).symm.trans posed)) well position field walk).elim
      | Ok header =>
        obtain ⟨_, other⟩ := unrecognized header rfl
        exact nomatch walk.symm.trans other
    | some problem =>
      obtain ⟨err, has, code, report, group, named⟩ := said
      exact .inr ⟨problem, err, named, by simpa [wire_length] using long, version, accepted, has, code, report, group, arrives⟩

#print axioms native_v6_arrive_wrong

end StackGlue.Poll

import StackProofs.Top.Glue.PollNativeRoutedLiftParameterV6
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Arrive

/-! Native IPv6 decoder errors, fixed endpoint checks, and actual report dispatch. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerTop IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private theorem decodeBind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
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

/-- The actual native failed decode either ends with an unchanged-state
drop or reaches the exact ring-settle and Parameter Problem continuation. -/
theorem native_v6_arrive_decode_error_dispatch
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (p : Slice U8) (mc : Bool) (refusal : fictionet_proto_ip.ipv6.Error)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Err refusal)) :
    let link : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
    (v6.arrive (ipMem R MB) s now link p = ok (.Done, s) ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) mc .none) q) ∨
    ∃ problem : v6.Problem,
      40 ≤ p.length ∧ v6Version (wire p.val) = 6 ∧
      Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val) ∧
      Ipv6HasError (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire p.val) (Ipv6Walk.spec6 refusal) ∧
      problem.code.val ≤ 3 ∧
      (Ipv6Walk.spec6 refusal).report = .parameterProblem problem.code.val problem.pointer.val ∧
      (problem.group = true ↔ ∃ pos, Ipv6Walk.spec6 refusal = .optionUnrecognized pos 2) ∧
      v6.arrive (ipMem R MB) s now link p =
        nativeV6ParameterArrival s now link p problem := by
  dsimp only
  let link : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
  let mem := ipMem R MB
  obtain ⟨parsed, run, info⟩ := ok_of_spec (Ipv6Walk.ipv6_packet_decode p)
  rw [decode, ok.injEq] at run
  subst parsed
  have rawError : Ipv6HasError Ipv6Walk.C (wire p.val) (Ipv6Walk.spec6 refusal) := by
    cases refusal <;> exact info
  have protocolOnly := reasm_not_acc_of_decode_err c e4 e6 g4 g6 (wire p.val) refusal rawError
  have quiet : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) mc .none) q := by
    refine ⟨Or.inl ⟨?_, ?_⟩, rfl⟩
    · rintro ⟨pr, pos, accepted, _, notEsp, notAh, _⟩
      rcases protocolOnly pr pos accepted with esp | ah <;> contradiction
    · rintro ⟨pos, accepted⟩
      rcases protocolOnly 58 pos accepted with esp | ah <;> omega
  obtain ⟨fixed?, fixedRun, fixedInfo⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C p)
  have ends : v6.ends (.Err refusal) p = ok (fixed?.map fun f => (f.source, f.destination)) := by
    unfold v6.ends
    exact decodeBind fixedRun (by cases fixed? <;> rfl)
  cases fixed? with
  | none =>
    refine Or.inl ⟨?_, quiet⟩
    unfold v6.arrive
    exact decodeBind decode (decodeBind ends rfl)
  | some fixed =>
    have fields := Ipv6FixedFields.of fixedInfo
    obtain ⟨allowed, sourceRun, sourceIff⟩ := ok_of_spec (source_ok_spec fixed.source)
    by_cases sourceYes : allowed = true
    · obtain ⟨ours, destRun, destEq⟩ := ok_of_spec
        (for_us6_native_addr_groups inv.addr6 (by rw [inv.cfgEq]; exact inv.anyIpOff) inv.groups6Len inv.groups6Take
          (fun g member => (inv.cfgOk.groups6_ok g member).1) fixed.destination)
      by_cases localYes : ours = true
      · have h40 : 40 ≤ (wire p.val).length := fields.len_ge_40
        have source : fixed.source.val = v6Src (wire p.val) := fields.source_eq
        have destination : fixed.destination.val = v6Dst (wire p.val) := fields.destination_eq
        have addressed : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val) := by
          rw [← hostOf_with_mtu_addressed6 c 1280#usize e4 e6 g4 g6 (wire p.val),
            addressed6_iff { c with mtu := 1280#usize } e4 e6 g4 g6 inv.cfgOk.toConfigOkWithMtu1280 (wire p.val),
            source6_eq _ h40, destination6_eq _ h40, ← source, ← destination]
          exact ⟨sourceIff.mp sourceYes, destEq.symm.trans localYes⟩
        have code := problemOf_report refusal
        have dispatch := IpEffect.problem_of_eq refusal
        cases selected : IpEffect.problemOf refusal with
        | none =>
          rw [selected] at dispatch
          refine Or.inl ⟨?_, quiet⟩
          unfold v6.arrive
          refine decodeBind decode (decodeBind ends ?_)
          dsimp only
          refine decodeBind sourceRun ?_
          rw [ite_eq_left sourceYes]
          refine decodeBind destRun ?_
          rw [ite_eq_left localYes]
          exact decodeBind dispatch rfl
        | some problem =>
          rw [selected] at dispatch code
          refine Or.inr ⟨problem, by simpa [wire_length] using fields.len_ge_40, fields.version_6, addressed,
            (ipv6HasError_hostOf c e4 e6 g4 g6 (wire p.val) (Ipv6Walk.spec6 refusal)).mpr rawError,
            code.1, code.2.1, code.2.2, ?_⟩
          unfold v6.arrive
          refine decodeBind decode (decodeBind ends ?_)
          dsimp only
          refine decodeBind sourceRun ?_
          rw [ite_eq_left sourceYes]
          refine decodeBind destRun ?_
          rw [ite_eq_left localYes]
          exact decodeBind dispatch rfl
      · refine Or.inl ⟨?_, quiet⟩
        unfold v6.arrive
        refine decodeBind decode (decodeBind ends ?_)
        dsimp only
        refine decodeBind sourceRun ?_
        rw [ite_eq_left sourceYes]
        exact decodeBind destRun (ite_eq_right localYes)
    · refine Or.inl ⟨?_, quiet⟩
      unfold v6.arrive
      refine decodeBind decode (decodeBind ends ?_)
      dsimp only
      exact decodeBind sourceRun (ite_eq_right sourceYes)

end StackGlue.Poll

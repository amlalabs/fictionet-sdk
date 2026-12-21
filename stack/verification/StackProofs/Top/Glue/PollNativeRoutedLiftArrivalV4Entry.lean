import StackProofs.Top.Glue.PollNativeRoutedLiftHeader
import StackProofs.Top.Glue.PollNativeRoutedArrivalV4Redirect

/-! Native IPv4 entry for a packet the parser rejects. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV4 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Rejected IPv4 ingress leaves native IP as entering left it (with IPv4 routes the call first
sets the host clock) and records the exact malformed routed receive event. -/
theorem ipNativeRoutedAt_arrive_v4_malformed_dispatch
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (taken : v4.taken_ingress p = ok none) :
    ∃ hE, (if s.host.routes4_len != 0#usize then Host.set_now (ipMem R MB) s.host (callNow now)
        else ok s.host) = ok hE ∧
    (ipTakes R MB).arrive s now (.Packet (.Ipv4 p link)) = ok (.Done, { s with host := hE }) ∧
    IpNativeRoutedStep c₀ st
      (.evolved (.normal (.recv4 (wire p.val) (castOf link) .none))) st := by
  obtain ⟨parsed, runTaken, decoded⟩ := ok_of_spec (taken_ingress_spec p)
  have noneEq : parsed = none := Result.ok_injective (runTaken.symm.trans taken)
  subst parsed
  obtain ⟨hE, entered⟩ : ∃ hE, (if s.host.routes4_len != 0#usize then
      Host.set_now (ipMem R MB) s.host (callNow now) else ok s.host) = ok hE := by
    split
    · unfold Host.set_now
      rw [call_time_eq, bind_ok]
      split_ifs <;> simp
    · exact ⟨_, rfl⟩
  have run : (ipTakes R MB).arrive s now (.Packet (.Ipv4 p link)) = ok (.Done, { s with host := hE }) := by
    dsimp only [ipTakes]
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    rw [call_time_eq, bind_ok]
    dsimp only
    rw [entered, bind_ok]
    unfold v4.arrive
    rw [taken, bind_ok]
  have malformed : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q
      (.recv4 (wire p.val) (castOf link) .none) st.q := by
    by_cases allowed : SourceRouteAllowed4 ipChoices (wire p.val)
    · exact ⟨Or.inl ⟨allowed,
        ⟨fun hc => decoded ⟨hc.left.left, hc.left.right.right.right, allowed⟩,
         fun hc => decoded ⟨hc.left.left, hc.left.right.left, allowed⟩⟩,
        fun hc => decoded ⟨hc.right.left, hc.right.right.right.right, allowed⟩,
        fun hf => absurd ⟨hf.left, hf.right.left, allowed⟩ decoded⟩, rfl⟩
    · exact ⟨Or.inr ⟨allowed, rfl⟩, rfl⟩
  refine ⟨hE, entered, run, ⟨id, _, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 ?_, rfl⟩, IpEvolvedEv.noEnd4 rfl⟩
  change Whole.Step (st.hostConfig c₀) ipChoices st.q _ st.q
  rw [atSt.hostConfig_eq]
  exact malformed

end StackGlue.Poll

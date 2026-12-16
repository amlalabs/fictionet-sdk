import StackProofs.Top.Glue.PollNativeRoutedLiftArrival

/-! Ordinary routed IPv4 arrivals that drop without changing native IP. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Native malformed IPv4 arrival records exactly its routed input while
returning the original IP state. -/
theorem ipNativeRoutedAt_arrive_v4_malformed
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (taken : v4.taken_ingress p = ok none) :
    IpNativeRoutedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link)) := by
  obtain ⟨run, step⟩ := ipNativeRoutedAt_arrive_v4_malformed_dispatch now p link atSt taken
  exact ipNativeRoutedAt_arrive_v4_no_output now p link atSt run step

/-- Native unaddressed IPv4 arrivals return the unchanged state when the
native acquisition state is inactive. -/
theorem ipNativeRoutedAt_arrive_v4_unaddressed
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hNoAcq : s.host.acquiring4 = .No)
    (hUnaddr : ¬ Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link)) :
    IpNativeRoutedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link)) := by
  obtain ⟨ot, hot, htaken⟩ := ok_of_spec (taken_ingress_spec p)
  cases ot with
  | none => exact ipNativeRoutedAt_arrive_v4_malformed now p link atSt hot
  | some hdr =>
    have cfg1280 := atSt.inv.cfgOk.toConfigOkWithMtu1280
    obtain ⟨s4, hs4, hs4le, hs4eq⟩ := atSt.inv.addr4
    obtain ⟨hwf, _, _, _, _, _, _, _, _, _, _, _, _, hsrc, hdst⟩ := htaken.left
    obtain ⟨ac, hac, hac_eq⟩ := ok_of_spec
      (addressed4_spec (ipMem R MB) { c with mtu := 1280#usize } e4 e6 st.groups4 st.groups6 cfg1280 s.host s4 hs4 hs4le hs4eq
        atSt.inv.groups4Len atSt.inv.groups4Take (by rw [atSt.inv.cfgEq]; exact atSt.inv.anyIpOff)
        (by rw [atSt.inv.cfgEq]) hdr.source hdr.destination link)
    have haddr_iff := addressed4_iff_spec { c with mtu := 1280#usize } e4 e6 st.groups4 st.groups6 cfg1280
      (wire p.val) hwf.1 hdr.source hdr.destination hsrc hdst link
    rw [← hac_eq] at haddr_iff
    have hac_not : ac = .Not := by
      by_contra hne
      exact hUnaddr ((hostOf_with_mtu_addressed4 c 1280#usize e4 e6 st.groups4 st.groups6 (wire p.val) (castOf link)).mp
        (haddr_iff.1.mp hne))
    obtain ⟨a, out, hun⟩ := unaddressed4_arrive_spec (ipMem R MB) s hdr st.q c e4 e6 st.groups4 st.groups6
      s4 hs4 hs4le hs4eq (by rw [atSt.inv.cfgEq]) atSt.inv.acquiring4 (callNow now) link p hot (hac_not ▸ hac) hUnaddr
    have hacqF : st.q.acquiring4 = false := by rw [atSt.inv.acquiring4, hNoAcq]
    have hDoneOut : a = .Done ∧ out = .none := by
      rcases hun.outcome with ⟨rfl, rfl⟩ | ⟨up, rfl, hread, _⟩
      · exact ⟨rfl, rfl⟩
      · exfalso
        have hst := hun.step
        cases out with
        | none =>
          cases up with | Upward rec => cases rec <;> exact False.elim hread | _ => exact False.elim hread
        | transport pr d =>
          rcases hst.1 with ⟨_, hcond⟩ | ⟨_, hne⟩
          · rcases hcond with hrec | ⟨⟨hacc, _⟩, _⟩
            · exact hUnaddr hrec.1.2.2.1
            · obtain ⟨_, _, d0, _, htak⟩ := hacc
              rw [hacqF] at htak
              simp [Ipv4AcquiringTakes] at htak
          · cases hne
        | error pr er =>
          rcases hst.1 with ⟨_, hcond, _, _⟩ | ⟨_, hne⟩
          · simp [Recv4WithAcquiring] at hcond
          · cases hne
    have haDone : a = .Done := hDoneOut.1
    have houtNone : out = .none := hDoneOut.2
    have hstep : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q (.recv4 (wire p.val) (castOf link) .none) st.q :=
      houtNone ▸ hun.step
    have harr : (ipTakes R MB).arrive s now (.Packet (.Ipv4 p link)) = ok (.Done, s) := by
      dsimp only [ipTakes]
      unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      rw [call_time_eq, bind_ok]; dsimp only; rw [← haDone]; exact hun.run
    refine ipNativeRoutedAt_arrive_v4_no_output now p link atSt harr ?_
    refine ⟨_, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 ?_, rfl⟩
    change Whole.Step (st.hostConfig c₀) ipChoices st.q _ st.q
    rw [atSt.hostConfig_eq]
    exact hstep

end StackGlue.Poll

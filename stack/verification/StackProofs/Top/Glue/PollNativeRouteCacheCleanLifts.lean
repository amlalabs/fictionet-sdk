import StackProofs.Top.Glue.PollEntryIpNativeExpire
import StackProofs.Top.Glue.PollNativeRouteCacheCleanRel
import StackProofs.Top.Glue.PollEntryIpNativeCommitReplay
import StackProofs.Top.Glue.PollEntryIpNativePreparedUnsent
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuPackets

/-! Calls that keep `IpNativeCleanRel`: a configure commit (with the reached IPv6
routes and cleared path cache routes), IPv4 address acquisition, and lower progress. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section RouteCacheCleanLifts

variable {R MB : Usize}

/-- A configuration keeps the clean log: its event sends nothing. -/
theorem IpNativeCleanAt.commit_step
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4_len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (atC : IpNativeCleanAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 before.ip l h st)
    (returned : Stack.configure before addrs4 addrs4_len addrs6 addrs6_len routing = ok (true, out)) :
    let change := commitOf before out
    IpNativeCleanAt c₀ e4₀ g4 g6 six₀ ctor
      { c with gateway4 := change.gateway4, gateway6 := change.gateway6 }
      change.addrs4 change.addrs6 change.routes4 change.routes6 out.ip
      (l ++ [.commit change]) h
      { st with
        gateway4 := change.gateway4, addrs4 := change.addrs4
        routes4 := change.routes4, routes6 := change.routes6
        q := change.state (st.settings c₀) ⟨st.gateway4, st.addrs4, st.routes4⟩ st.q } :=
  ⟨(atC.atSt.commit_step returned).2,
    ipNativeRoutes6CleanLog_append.mpr ⟨atC.cleanLog, ⟨trivial, trivial⟩⟩⟩

theorem ipConfigureCommitStep_native_clean
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop} :
    IpConfigureCommitStep (R := R) (MB := MB) (IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor) := by
  intro before out addrs4 addrs4Len addrs6 addrs6Len routing log history related returned
  obtain ⟨c, e4, e6, r4, r6, st, atC⟩ := related
  exact ⟨[_], _, _, _, _, _, _, atC.commit_step returned⟩

theorem IpNativeCleanRel.set_acquiring4_step
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s l h) (enabled : Bool) :
    ∃ s', Ip.set_acquiring4 (ipMem R MB) s enabled = ok s' ∧
      IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s'
        (l ++ [.normal (.setAcquiring4 enabled)]) (h ++ [.above (.call (.acquiring enabled))]) := by
  obtain ⟨s', hSet, hRel'⟩ := rel.toEvolvedRel.set_acquiring4_step enabled
  refine ⟨s', hSet, ipNativeCleanRel_lift_of_no_unit_delta rel hRel' ?_⟩
  intro ev hm
  simp only [List.mem_singleton] at hm
  subst hm
  exact ⟨(fun ⟨_, _, bad⟩ => nomatch bad), (fun ⟨_, _, bad⟩ => nomatch bad)⟩

theorem ipNativeCleanRel_acquireStep
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop) :
    IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        Ip.set_acquiring4 (ipMem R MB) ip (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) active => acquiringEnabled link.medium active)
      (fun active => IpEvolvedEv.normal (.setAcquiring4 active))
      RfcFormIpReading.IpCall.acquiring
      (IpNativeCleanRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor) :=
  fun link _ _ _ active rel => rel.set_acquiring4_step (acquiringEnabled link.medium active)

theorem ipNativeCleanRel_lower_progress
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    ∃ s', (ipTakes R MB).LayerInst.lower_progress s = ok s' ∧
      IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s' l h := by
  obtain ⟨s', hRun, hPost⟩ := ipNativeEvolvedRel_lower_progress rel.toEvolvedRel
  obtain ⟨c, e4, e6, r4, r6, st, atSt'⟩ := hPost
  exact ⟨s', hRun, c, e4, e6, r4, r6, st, ⟨atSt', rel.cleanLog⟩⟩

end RouteCacheCleanLifts

#print axioms IpNativeCleanAt.commit_step
#print axioms ipConfigureCommitStep_native_clean
#print axioms IpNativeCleanRel.set_acquiring4_step
#print axioms ipNativeCleanRel_acquireStep
#print axioms ipNativeCleanRel_lower_progress

end StackGlue.Poll

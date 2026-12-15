import StackProofs.Top.Glue.PollEntryIpNativeMinMtuCompat
import StackProofs.Top.Glue.PollConfiguredNativeAdmissionCore

/-! Native IP configuration commit replay at the constructor's MTU. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The low-MTU native configuration leaf supplies only field and ICMP FIFO
readbacks from the exact successful return. -/
def NativeIpConfigureReadbackBelow576 (R MB : Usize) : Prop :=
  ∀ {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : Routing}
    {frames : List StackBoundary.Frame},
    before.ip.host.config.mtu.val < 576 →
    IpNativeLiveBounds before.ip →
    Owes (StackEffect.Tx.ipMem R MB) before.ip.host.icmp frames →
    Stack.configure before addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out) →
    IpNativePostCommit before addrs6 addrs6Len routing out ∧
      Owes (StackEffect.Tx.ipMem R MB) out.ip.host.icmp
        (frames.filterMap (IpLayerDropTo.revalidate_frame6 (liveGateway6 out.ip) []))

/-- The native snapshot determines the silent configuration event and its exact
history and invariant writebacks, independent of the starting MTU. -/
theorem IpNativeEvolvedAt.commit_of_native_readback
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {before out : Stack R MB}
    {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize} {routing : Routing}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 before.ip l h st)
    (post : IpNativePostCommit before addrs6 addrs6_len routing out)
    (owed : Owes (StackEffect.Tx.ipMem R MB) out.ip.host.icmp
      (st.q.owed.filterMap (IpLayerDropTo.revalidate_frame6 (liveGateway6 out.ip) []))) :
    let c' : Config :=
      { c with gateway4 := routing.gateway4, gateway6 := IpLayerSix.gatewayOf out.ip.host.six }
    let six' : Whole.Six :=
      ⟨configuredOf out.ip.host.six, [], routerOf out.ip.host.six.gateway,
        routerOf out.ip.host.six.router⟩
    let ev : IpEvolvedEv := .commit routing.gateway4 (liveGateway6 out.ip)
      (liveAddrs4 out.ip) (liveRoutes4 out.ip) (liveRoutes6 out.ip) six'
    ∃ st', IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c' (liveAddrs4 out.ip) []
        (liveRoutes4 out.ip) (liveRoutes6 out.ip) out.ip (l ++ [ev]) h st' := by
  intro c' six' ev
  have hDefR : six'.defaultRouter = routerOf (liveGateway6 out.ip) := by
    rw [post.gateway6Eq]
    unfold Whole.Six.defaultRouter IpLayerSix.gatewayOf
    by_cases hg : out.ip.host.six.gateway = 0#u128 <;> simp [six', hg, routerOf]
  let st' : IpEvolvedState :=
    { gateway4 := routing.gateway4, addrs4 := liveAddrs4 out.ip
      routes4 := liveRoutes4 out.ip, routes6 := liveRoutes6 out.ip
      q := { st.q with
        paths := { st.q.paths with routes := [] }
        owed := st.q.owed.filterMap (IpLayerDropTo.revalidate_frame6 (liveGateway6 out.ip) [])
        pmtu4 := ⟨st.q.pmtu4.count, fun _ => none, fun _ => none, fun _ => false⟩
        six := six' } }
  have hRuns' : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ six₀ ctor) (IpNativeEvolvedStep c₀ g4 g6)
      (l ++ [ev]) st' := by
    refine .snoc atSt.runs ?_
    change IpEvolvedStep c₀ g4 g6 st ev st'
    exact ⟨rfl, hDefR, rfl⟩
  have hRunsInit' : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev]) st' :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩)
      hRuns'
  have hCfgBase' : c' = { c₀ with gateway4 := st'.gateway4, gateway6 := c'.gateway6 } := by
    show { c with gateway4 := routing.gateway4, gateway6 := IpLayerSix.gatewayOf out.ip.host.six } = _
    rw [atSt.cfgBase]
  refine ⟨st', {
    cfgBase := hCfgBase', addrs4Eq := rfl, routes4Eq := rfl, routes6Eq := rfl
    runs := hRuns', inv := ipNativeEvolvedInv_post_commit_rebuild atSt.inv post owed
    v6_entries := atSt.v6_entries
    kept := ⟨⟨st', hRunsInit'⟩,
      by simpa [ipNativeEvolvedRfc, Machines.Rfc.ofSteps, ipEvolvedBelow, ev, List.flatMap_append] using atSt.kept.below,
      by simpa [ipNativeEvolvedRfc, Machines.Rfc.ofSteps, ipEvolvedAbove, ev, List.flatMap_append] using atSt.kept.above,
      by simpa [Machines.Rfc.madeUp, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, ipEvolvedUp, ev, List.flatMap_append] using atSt.kept.up,
      by simpa [Machines.Rfc.madeDown, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, ipEvolvedDown, ev, List.flatMap_append] using atSt.kept.down⟩
    now_eq := by
      rw [post.aux.stable.2.2.2.2.1, atSt.now_eq, IpLayerTop.latest_append,
        latest_singleton_none _ _ rfl, Nat.max_zero]
    aged := by show st.q.aged = out.ip.host.now.val; rw [post.aux.stable.2.2.2.2.1]; exact atSt.aged }⟩

/-- Replay successful configuration throughout the native MTU range, leaving
the exact field readback below the strict floor as the sole configuration premise. -/
theorem ipConfigureCommitStep_of_native_readback
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    (readback : NativeIpConfigureReadbackBelow576 R MB) :
    IpConfigureCommitStep (R := R) (MB := MB) (IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor) := by
  intro before out addrs4 addrs4Len addrs6 addrs6Len routing log history related returned
  by_cases high : 576 ≤ c₀.mtu.val
  · obtain ⟨event, _, kept⟩ := (related.toEvolved_of_ge_576 high).commit_step returned
    exact ⟨[event], kept.toNative⟩
  · obtain ⟨c, e4, e6, r4, r6, st, atIp⟩ := related
    have mtu : before.ip.host.config.mtu = c₀.mtu := by rw [atIp.inv.cfgEq, atIp.cfgBase]
    have low : before.ip.host.config.mtu.val < 576 := by rw [mtu]; omega
    obtain ⟨post, owed⟩ := readback low atIp.inv.nativeBounds atIp.inv.owed returned
    obtain ⟨final, kept⟩ := atIp.commit_of_native_readback post owed
    exact ⟨[_], _, _, [], _, _, final, kept⟩

#print axioms IpNativeEvolvedAt.commit_of_native_readback
#print axioms ipConfigureCommitStep_of_native_readback

end StackGlue.Poll

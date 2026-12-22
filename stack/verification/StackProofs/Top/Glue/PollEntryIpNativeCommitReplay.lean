import StackProofs.Top.Glue.PollEntryIpNativeCommit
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

/-- A native configuration the host accepts is the one event `.commit` of its change: no
frame, no delivery, and the clock and the live reassemblies as they were. It holds after
any earlier configurations. -/
theorem IpNativeEvolvedAt.commit_step
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4_len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (hcfg : Stack.configure before addrs4 addrs4_len addrs6 addrs6_len routing = ok (true, out))
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 before.ip l h st) :
    let change := commitOf before out
    IpNativePostCommit before addrs6 addrs6_len routing out ∧
      IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor
        { c with gateway4 := change.gateway4, gateway6 := change.gateway6 }
        change.addrs4 change.addrs6 change.routes4 change.routes6 out.ip
        (l ++ [.commit change]) h
        { st with
          gateway4 := change.gateway4, addrs4 := change.addrs4
          routes4 := change.routes4, routes6 := change.routes6
          q := change.state (st.settings c₀) ⟨st.gateway4, st.addrs4, st.routes4⟩ st.q } := by
  intro change
  have gateway : c.gateway4 = st.gateway4 := by rw [atSt.cfgBase]
  obtain ⟨post, fits, _, inv⟩ := IpNativeEvolvedInv.commit (base := st.settings c₀) hcfg atSt.inv atSt.aged
    (by rw [gateway]; exact atSt.cfgBase)
  rw [gateway] at fits
  rw [gateway, ← atSt.addrs4Eq, ← atSt.routes4Eq] at inv
  let after : IpEvolvedState :=
    { st with
      gateway4 := change.gateway4, addrs4 := change.addrs4
      routes4 := change.routes4, routes6 := change.routes6
      q := change.state (st.settings c₀) ⟨st.gateway4, st.addrs4, st.routes4⟩ st.q }
  have runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀)
      (l ++ [.commit change]) after := .snoc atSt.runs ⟨fits, rfl⟩
  have init : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [.commit change]) after :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩)
      runs
  have now := post.aux.stable.2.2.2.2.1
  refine ⟨post, {
    cfgBase := by
      show { c with gateway4 := change.gateway4, gateway6 := change.gateway6 } = _
      rw [atSt.cfgBase]
    addrs4Eq := rfl, routes4Eq := rfl, routes6Eq := rfl, places := atSt.places.kept (stack_configure_keeps_address_limits hcfg)
    runs := runs, inv := inv
    v6_entries := atSt.v6_entries
    kept := ⟨⟨_, init⟩,
      by simpa [ipNativeEvolvedRfc, Machines.Rfc.ofSteps, ipEvolvedBelow, List.flatMap_append] using atSt.kept.below,
      by simpa [ipNativeEvolvedRfc, Machines.Rfc.ofSteps, ipEvolvedAbove, List.flatMap_append] using atSt.kept.above,
      by simpa [Machines.Rfc.madeUp, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, ipEvolvedUp, List.flatMap_append] using atSt.kept.up,
      by simpa [Machines.Rfc.madeDown, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, ipEvolvedDown, List.flatMap_append] using atSt.kept.down⟩
    now_eq := by
      rw [now, atSt.now_eq, IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero]
    aged := by show st.q.aged = out.ip.host.now.val; rw [now]; exact atSt.aged }⟩

theorem IpNativeEvolvedRel.commit_step
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4_len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {l : List IpEvolvedEv} {h : List IpEv}
    (hcfg : Stack.configure before addrs4 addrs4_len addrs6 addrs6_len routing = ok (true, out))
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor before.ip l h) :
    IpNativePostCommit before addrs6 addrs6_len routing out ∧
      IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor out.ip (l ++ [.commit (commitOf before out)]) h := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  obtain ⟨post, after⟩ := atSt.commit_step hcfg
  exact ⟨post, _, _, _, _, _, _, after⟩

/-- What the native return leaves, and the messages owed then: those the two rechecks of
this run keep. -/
theorem stack_configure_native_readback
    {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {frames : List StackBoundary.Frame}
    (bounds : IpNativeLiveBounds before.ip)
    (owed : Owes (StackEffect.Tx.ipMem R MB) before.ip.host.icmp frames)
    (returned : Stack.configure before addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out)) :
    IpNativePostCommit before addrs6 addrs6Len routing out ∧
      ∃ stages : NativeStackConfigureStages before addrs4 addrs4Len addrs6 addrs6Len routing out,
        Owes (StackEffect.Tx.ipMem R MB) out.ip.host.icmp (stages.rechecked frames) := by
  obtain ⟨stages⟩ := Stack_configure_native_stages returned
  obtain ⟨post, left⟩ := stack_configure_post_commit_native stages bounds.toLiveBounds owed
  exact ⟨post, stages, left⟩

/-- Rebuild the native history on every successful configuration call. -/
theorem ipConfigureCommitStep_native
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop} :
    IpConfigureCommitStep (R := R) (MB := MB) (IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor) := by
  intro before out addrs4 addrs4Len addrs6 addrs6Len routing log history related returned
  exact ⟨[_], (related.commit_step returned).2⟩

#print axioms IpNativeEvolvedAt.commit_step
#print axioms IpNativeEvolvedRel.commit_step
#print axioms stack_configure_native_readback
#print axioms ipConfigureCommitStep_native

end StackGlue.Poll

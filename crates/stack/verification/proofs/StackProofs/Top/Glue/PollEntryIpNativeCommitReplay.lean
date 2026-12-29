import StackProofs.Acceptance.OnMemory
import IpLayer.Top.Runs.AnyStart
import StackProofs.Top.Glue.PollEntryIpNativeCommit
import StackProofs.Top.Glue.PollEntryIpNativeArrivalApply6
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuAdmitted
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuCompat
import StackProofs.Top.Glue.PollConfiguredNativeAdmissionCore

/-! Native IP configuration commit replay at the constructor's MTU. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize}

/-- IP's clock reaches the time of a call: one event, which ages the learned path MTUs. -/
theorem IpNativeEvolvedAt.after_clock
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {before : stackOn! lm R MB} {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 before.ip l h st) :
    ∃ keep4 keep6 q, IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 (clocked before).ip
      (l ++ [.normal (.age (clocked before).ip.host.now.val keep4 keep6)]) h { st with q := q } := by
  obtain ⟨host, ran, -, -, -, moved⟩ := atSt.inv.with_set_now_later before.last_now
  obtain rfl := Library.ok_inj ((IpLayerHost.set_now_route_cache_eq _ _ _).symm.trans ran)
  have onward : before.ip.host.now.val ≤ (clocked before).ip.host.now.val := clocked_now before ▸ Nat.le_max_left _ _
  obtain ⟨keep4, keep6, q, step, inv, shape⟩ := moved.age_step _ (atSt.aged ▸ onward) le_rfl
  have runs := atSt.snoc_normal step (by simp [Whole.Ev.Reconfig])
  have init : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ _ _ := IpLayerTop.runs_any_start runs
  exact ⟨keep4, keep6, q, { atSt with
    places := atSt.places.kept rfl, runs, inv
    v6_entries := by rw [shape]; exact atSt.v6_entries
    kept := by simpa using kept_native_evolved_append (xs := []) init atSt.kept rfl rfl .nil .nil
    now_eq := by
      rw [IpLayerTop.latest_append, latest_singleton_some _ _ _ rfl, ← atSt.now_eq]
      exact (Nat.max_eq_right onward).symm
    aged := by rw [shape] }⟩

/-- The change of a native configuration that the host accepts, from the clock it reached, is one event: no frame, no
delivery, and the clock and the live reassemblies as they were. It holds after any earlier configurations. -/
theorem IpNativeEvolvedAt.commit_staged
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {before out : stackOn! lm R MB} {addrs4 : Array Cidr4 8#usize} {addrs4_len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (stages : NativeStackConfigureStages before addrs4 addrs4_len addrs6 addrs6_len routing out)
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 before.ip l h st) :
    let change := commitOf before out
    IpNativePostCommit before addrs6 addrs6_len routing out ∧
      IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor
        { c with gateway4 := change.gateway4, gateway6 := change.gateway6 }
        change.addrs4 change.addrs6 (triedRoutes4 out.ip) (triedRoutes6 out.ip) out.ip
        (l ++ [.commit change]) h
        { st with
          gateway4 := change.gateway4, addrs4 := change.addrs4
          routes4 := change.routes4, default4 := 0, routes6 := change.routes6, default6 := 0
          q := change.state (st.settings c₀) ⟨st.gateway4, st.addrs4, st.tried4⟩ st.q } := by
  intro change
  have gateway : c.gateway4 = st.gateway4 := by rw [atSt.cfgBase]
  obtain ⟨post, fits, _, inv⟩ := IpNativeEvolvedInv.commit (base := st.settings c₀) stages atSt.inv atSt.aged
    (by rw [gateway]; exact atSt.cfgBase)
  rw [gateway] at fits
  rw [gateway, ← atSt.addrs4Eq, ← atSt.routes4Eq] at inv
  let after : IpEvolvedState :=
    { st with
      gateway4 := change.gateway4, addrs4 := change.addrs4
      routes4 := change.routes4, default4 := 0, routes6 := change.routes6, default6 := 0
      q := change.state (st.settings c₀) ⟨st.gateway4, st.addrs4, st.tried4⟩ st.q }
  have runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
      (l ++ [.commit change]) after := .snoc atSt.runs ⟨fits, rfl⟩
  have init : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [.commit change]) after :=
    runs_any_start runs
  have now := post.aux.stable.now
  refine ⟨post, {
    cfgBase := by
      show { c with gateway4 := change.gateway4, gateway6 := change.gateway6 } = _
      rw [atSt.cfgBase]
    addrs4Eq := rfl, routes4Eq := post.tried.1, routes6Eq := post.tried.2, places := atSt.places.kept post.aux.tableLimitsEq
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

/-- An accepted configuration is `commitEvents`. -/
theorem IpNativeEvolvedRel.commit_step
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {before out : stackOn! lm R MB} {addrs4 : Array Cidr4 8#usize} {addrs4_len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {l : List IpEvolvedEv} {h : List IpEv}
    (hcfg : Stack.configure lm.mem before addrs4 addrs4_len addrs6 addrs6_len routing = ok (true, out))
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor before.ip l h) :
    IpNativePostCommit (clocked before) addrs6 addrs6_len routing out ∧
      ∃ keep4 keep6, IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor out.ip (l ++ commitEvents before out keep4 keep6) h := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  obtain ⟨stages⟩ := Stack_configure_native_stages hcfg
  obtain ⟨keep4, keep6, _, reached⟩ := atSt.after_clock
  obtain ⟨post, after⟩ := reached.commit_staged stages
  exact ⟨post, keep4, keep6, _, _, _, _, _, _, by
    simpa only [commitEvents, List.append_assoc, List.cons_append, List.nil_append] using after⟩

/-- What the native return leaves, and the messages owed then: those the two rechecks of
this run keep. -/
theorem stack_configure_native_readback
    {before out : stackOn! lm R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {frames : List StackBoundary.Frame}
    (bounds : IpNativeLiveBounds before.ip)
    (owed : Owes (StackEffect.Tx.ipMem R MB) before.ip.host.icmp frames)
    (returned : Stack.configure lm.mem before addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out)) :
    IpNativePostCommit (clocked before) addrs6 addrs6Len routing out ∧
      ∃ stages : NativeStackConfigureStages (clocked before) addrs4 addrs4Len addrs6 addrs6Len routing out,
        Owes (StackEffect.Tx.ipMem R MB) out.ip.host.icmp (stages.rechecked frames) := by
  obtain ⟨stages⟩ := Stack_configure_native_stages returned
  obtain ⟨post, left⟩ := stack_configure_post_commit_native stages bounds.toLiveBounds.clocked owed
  exact ⟨post, stages, left⟩

/-- Rebuild the native history on every successful configuration call. -/
theorem ipConfigureCommitStep_native
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop} :
    IpConfigureCommitStep (R := R) (MB := MB) (IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor) := by
  intro before out addrs4 addrs4Len addrs6 addrs6Len routing log history related returned
  obtain ⟨_, _, _, after⟩ := related.commit_step returned
  exact ⟨_, after⟩

#print axioms IpNativeEvolvedRel.commit_step
#print axioms stack_configure_native_readback
#print axioms ipConfigureCommitStep_native

end StackGlue.Poll

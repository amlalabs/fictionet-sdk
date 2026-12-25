import StackProofs.Top.Glue.PollNativeUnifiedIpRel
import StackProofs.Top.Glue.PollNativeRoutedLiftOps
import StackProofs.Top.Glue.PollNativeRoutedLiftPreparedOps
import StackProofs.Top.Glue.PollEntryIpNativeCapOps
import StackProofs.Top.Glue.PollEntryIpRedirectRoutes

/-! Actual address and route configuration on the unified routed relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerV4 IpLayerV6 IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerSix IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open IpLayerReconfig (assigned_configuredOf)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section UnifiedIpCoreOps

variable {R MB : Usize}

/-- A configuration the native host accepts is the one event `.commit` of its change, after
any static routes, IPv6 table and Redirect. The route cache then holds the standing
Redirect's path alone. -/
theorem IpNativeUnifiedAt.commit_step
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 before.ip l h st)
    (returned : Stack.configure before addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out)) :
    let change := commitOf before out
    IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor
      { c with gateway4 := change.gateway4, gateway6 := change.gateway6 }
      change.addrs4 change.addrs6 change.routes4 change.routes6 out.ip
      (l ++ [.evolved (.commit change)]) h
      { st with
        gateway4 := change.gateway4, addrs4 := change.addrs4
        routes4 := change.routes4, routes6 := change.routes6
        q := change.state (st.settings c₀) ⟨st.gateway4, st.addrs4, st.routes4⟩ st.q } ∧
    (assignedFrom before.ip.host.six 0 = [] → assignedFrom out.ip.host.six 0 = []) := by
  intro change
  have gateway : c.gateway4 = st.gateway4 := by rw [atSt.cfgBase]
  obtain ⟨post, fits, redirect, inv⟩ := IpNativeEvolvedInv.commit (base := st.settings c₀) returned
    atSt.inv.toRoutedInv atSt.aged (by rw [gateway]; exact atSt.cfgBase)
  have unassigned := commitOf_assignedFrom_nil fits atSt.inv.six.configured
  rw [gateway] at fits
  rw [gateway, ← atSt.addrs4Eq, ← atSt.routes4Eq] at inv redirect
  let after : IpEvolvedState :=
    { st with
      gateway4 := change.gateway4, addrs4 := change.addrs4
      routes4 := change.routes4, routes6 := change.routes6
      q := change.state (st.settings c₀) ⟨st.gateway4, st.addrs4, st.routes4⟩ st.q }
  have runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀)
      (l ++ [.evolved (.commit change)]) after := .snoc atSt.runs ⟨⟨fits, rfl⟩, IpEvolvedEv.noEnd4 rfl⟩
  have init : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ [.evolved (.commit change)]) after :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩)
      runs
  have now := post.aux.stable.2.2.2.2.1
  refine ⟨{
    cfgBase := by
      show { c with gateway4 := change.gateway4, gateway6 := change.gateway6 } = _
      rw [atSt.cfgBase]
    addrs4Eq := rfl, routes4Eq := rfl, routes6Eq := rfl, places := atSt.places.kept (stack_configure_keeps_table_limits returned)
    runs := runs, inv := IpNativeRoutedInv.toUnified inv
    noStale4 := Or.inr fun entry member _ => by rw [redirect]; exact mem_redirectRoutes member
    clean6 := fun _ _ member => redirectRoutes_ipv4 member
    lt1280NoV6 := fun low => unassigned (atSt.lt1280NoV6 low)
    v6_entries := atSt.v6_entries
    kept := ⟨⟨_, init⟩,
      by simpa [ipNativeRoutedRfc, Machines.Rfc.ofSteps, ipNativeRoutedBelow, ipEvolvedBelow,
          List.flatMap_append] using atSt.kept.below,
      by simpa [ipNativeRoutedRfc, Machines.Rfc.ofSteps, ipNativeRoutedAbove, ipEvolvedAbove,
          List.flatMap_append] using atSt.kept.above,
      by simpa [Machines.Rfc.madeUp, ipNativeRoutedRfc, Machines.Rfc.ofSteps, ipNativeRoutedUp,
          ipEvolvedUp, List.flatMap_append] using atSt.kept.up,
      by simpa [Machines.Rfc.madeDown, ipNativeRoutedRfc, Machines.Rfc.ofSteps, ipNativeRoutedDown,
          ipEvolvedDown, List.flatMap_append] using atSt.kept.down⟩
    control := atSt.control.step (st' := after) ⟨⟨fits, rfl⟩, IpEvolvedEv.noEnd4 rfl⟩
    left := atSt.left.append_log
    noRedirect := atSt.noRedirect_after fun none_ => post.redirect.elim (fun unset => by simp [redirOf, unset]) (·.trans none_)
    hops := fun plain =>
      have old := (List.forall_mem_append.mp plain).1
      (atSt.hops old).again (view := change.view (st.settings c₀) (redirOf out.ip.host)) rfl
        (atSt.time_le (later := before.last_now)) (by rw [redirect]; rfl) rfl rfl
        (show redirOf out.ip.host = none from
          post.redirect.elim (fun unset => by simp [redirOf, unset]) (·.trans (atSt.noRedirect old))) rfl
    errors := atSt.errors_after post.aux.limit4Eq
    now_eq := by
      rw [now, atSt.now_eq, IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero]
    aged := by show st.q.aged = out.ip.host.now.val; rw [now]; exact atSt.aged }, unassigned⟩

theorem ipNativeUnifiedRel_configure_commit
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {l : List IpNativeRoutedEv} {h : List IpEv}
    (rel : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor before.ip l h)
    (returned : Stack.configure before addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out)) :
    ∃ es₂,
      IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor out.ip (l ++ es₂) h ∧
      (assignedFrom before.ip.host.six 0 = [] → assignedFrom out.ip.host.six 0 = []) := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  obtain ⟨after, unassigned⟩ := atSt.commit_step returned
  exact ⟨_, ⟨_, _, _, _, _, _, after⟩, unassigned⟩

theorem ipNativeUnifiedRel_commitReadback
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv}
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor ip l h) :
    IpNativeLiveBounds ip ∧ ∃ frames, IpLayerQueue.Owes (ipMem R MB) ip.host.icmp frames := by
  obtain ⟨_, _, _, _, _, st, atSt⟩ := rel
  exact ⟨atSt.inv.nativeBounds, st.q.owed, atSt.inv.shadowRouted.owed⟩

end UnifiedIpCoreOps

#print axioms IpNativeUnifiedAt.commit_step
#print axioms ipNativeUnifiedRel_configure_commit
#print axioms ipNativeUnifiedRel_commitReadback

end StackGlue.Poll

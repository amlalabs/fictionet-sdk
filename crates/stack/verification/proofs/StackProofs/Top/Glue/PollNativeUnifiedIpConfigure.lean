import StackProofs.Top.Glue.PollNativeRoutedLiftArrival
import StackProofs.Top.Glue.PollNativeUnifiedIpRel
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalHistory
import StackProofs.Top.Glue.PollNativeRoutedLiftOps
import StackProofs.Top.Glue.PollEntryIpConfigNative
import StackProofs.Top.Glue.PollEntryIpNativePrepareV4Send
import StackProofs.Top.Glue.PollNativeIpAdmissionStack
import StackProofs.Top.Glue.PollNativeReasmSweep
import StackProofs.Top.Glue.PollNativeRoutedLiftHeaderInv
import StackProofs.Top.Glue.PollEntryIpNativeCommitReplay
import StackProofs.Top.Glue.PollEntryIpRedirectRoutes

/-! Actual address and route configuration on the unified routed relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerV4 IpLayerV6 IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerSix IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open IpLayerReconfig (assigned_configuredOf)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

section UnifiedIpCoreOps

variable {im : IpMemory}

/-- IP's clock reaches the time of a call: one event, which ages the learned path MTUs. -/
theorem IpNativeUnifiedAt.after_clock {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor l h st} {before : stackOn! lm im}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 before.ip l h st) :
    ∃ keep4 keep6 q, IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 (clocked before).ip
      (l ++ [.evolved (.normal (.age (clocked before).ip.host.now.val keep4 keep6))]) h { st with q := q } := by
  obtain ⟨host, ran, -, -, -, -, moved⟩ := atSt.inv.with_set_now_later before.last_now
  obtain rfl := Library.ok_inj ((IpLayerHost.set_now_route_cache_eq _ _ _).symm.trans ran)
  have onward : before.ip.host.now.val ≤ (clocked before).ip.host.now.val := clocked_now before ▸ Nat.le_max_left _ _
  obtain ⟨keep4, keep6, q, step, inv, shape⟩ := moved.age_step _ (atSt.aged ▸ onward) le_rfl
  have run := (CountedRun.one (c₀ := c₀) (i' := IpLayerId4.hostIds before.ip.host)
    (atSt.step_normal step (by simp [Whole.Ev.Reconfig])) (.still rfl)).idle
    (IpLayerId4.hostIds_idle (host' := (clocked before).ip.host) rfl onward)
  have settled : SameSettled before.ip (clocked before).ip :=
    (SameFitted.of (set_now_reads StackDriven.ipMem_laws (IpLayerHost.set_now_route_cache_eq _ _ _))).settled
  exact ⟨keep4, keep6, q, by
    simpa using atSt.of_unjudged_suffix (xs := []) run (atSt.hops_after run.runs) inv settled rfl rfl (by rw [shape])
      (by rw [shape]; exact atSt.v6_entries)
      (by rw [IpLayerTop.latest_append, latest_singleton_some _ _ _ rfl, ← atSt.now_eq]
          exact (Nat.max_eq_right onward).symm)
      (by rw [shape]) rfl rfl .nil .nil⟩

/-- The change of a configuration the native host accepts, from the clock it reached, is one event, after
any static routes, IPv6 table and Redirect. The route cache then holds the standing
Redirect's path alone. -/
theorem IpNativeUnifiedAt.commit_staged
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {before out : stackOn! lm im} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (atSt : IpNativeUnifiedAt (im := im) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 before.ip l h st)
    (stages : NativeStackConfigureStages before addrs4 addrs4Len addrs6 addrs6Len routing out) :
    let change := commitOf before out
    IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor
      { c with gateway4 := change.gateway4, gateway6 := change.gateway6 }
      change.addrs4 change.addrs6 (triedRoutes4 out.ip) (triedRoutes6 out.ip) out.ip
      (l ++ [.evolved (.commit change)]) h
      { st with
        gateway4 := change.gateway4, addrs4 := change.addrs4
        routes4 := change.routes4, default4 := 0, routes6 := change.routes6, default6 := 0
        q := change.state (st.settings c₀) ⟨st.gateway4, st.addrs4, st.tried4⟩ st.q } ∧
    (assignedFrom before.ip.host.six 0 = [] → assignedFrom out.ip.host.six 0 = []) := by
  intro change
  have gateway : c.gateway4 = st.gateway4 := by rw [atSt.cfgBase]
  obtain ⟨post, fits, redirect, inv⟩ := IpNativeEvolvedInv.commit (base := st.settings c₀) stages
    atSt.inv atSt.aged (by rw [gateway]; exact atSt.cfgBase)
  have unassigned := commitOf_assignedFrom_nil fits atSt.inv.six.configured
  rw [gateway] at fits
  rw [gateway, ← atSt.addrs4Eq, ← atSt.routes4Eq] at inv redirect
  let after : IpEvolvedState :=
    { st with
      gateway4 := change.gateway4, addrs4 := change.addrs4
      routes4 := change.routes4, default4 := 0, routes6 := change.routes6, default6 := 0
      q := change.state (st.settings c₀) ⟨st.gateway4, st.addrs4, st.tried4⟩ st.q }
  have now := post.aux.stable.now
  have step : IpNativeRoutedStep c₀ st (.evolved (.commit change)) after := ⟨⟨fits, rfl⟩, IpEvolvedEv.noEnd4 rfl⟩
  have runs := atSt.runs.snoc step (IpLayerId4.hostIds_idle post.aux.ident4Eq (by rw [now]))
  refine ⟨{
    cfgBase := by
      show { c with gateway4 := change.gateway4, gateway6 := change.gateway6 } = _
      rw [atSt.cfgBase]
    addrs4Eq := rfl, routes4Eq := post.tried.1, routes6Eq := post.tried.2, tables := rfl, places := atSt.places.kept post.aux.tableLimitsEq
    runs := runs, inv := inv
    noStale4 := Or.inr fun entry member _ => by rw [redirect]; exact mem_redirectRoutes member
    clean6 := fun _ _ member => redirectRoutes_ipv4 member
    v6_entries := atSt.v6_entries
    kept := kept_native_routed_silent runs atSt.kept (List.forall_mem_singleton.mpr ⟨rfl, rfl, rfl, rfl⟩)
    control := atSt.control.set step atSt.inv.owed.clean_parts rfl
    passed := atSt.passed.append_log
    redirects := atSt.redirects_after fun _ is => post.redirect.elim (fun unset => by simp [redirOf, unset] at is) (·.symm.trans is)
    hops := fun plain =>
      have old := (List.forall_mem_append.mp plain).1
      (atSt.hops old).again (view := change.view (st.settings c₀) (redirOf out.ip.host)) rfl
        (atSt.time_le (later := before.last_now)) (by rw [redirect]; rfl) rfl rfl
        (show redirOf out.ip.host = none from
          post.redirect.elim (fun unset => by simp [redirOf, unset]) (·.trans (atSt.redirects.none_ old))) rfl
    reports := atSt.reports.kept (by
      simp only [groupsRead, post.aux.mtuEq, post.aux.groups4Eq, post.aux.groups4LenEq, post.aux.groups6Eq,
        post.aux.groups6LenEq, post.aux.reportsEq])
    errors := atSt.errors_after post.aux.limit4Eq
    now_eq := by
      rw [now, atSt.now_eq, IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero]
    aged := by show st.q.aged = out.ip.host.now.val; rw [now]; exact atSt.aged }, unassigned⟩

/-- An accepted configuration is `commitEvents`. -/
theorem ipNativeUnifiedRel_configure_commit
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {before out : stackOn! lm im} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {l : List IpNativeRoutedEv} {h : List IpEv}
    (rel : IpNativeUnifiedRel (im := im) c₀ e4₀ g4 g6 six₀ ctor before.ip l h)
    (returned : Stack.configure lm.mem im.mem before addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out)) :
    ∃ keep4 keep6,
      IpNativeUnifiedRel (im := im) c₀ e4₀ g4 g6 six₀ ctor out.ip
        (l ++ (commitEvents before out keep4 keep6).map .evolved) h ∧
      (assignedFrom before.ip.host.six 0 = [] → assignedFrom out.ip.host.six 0 = []) := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  obtain ⟨stages⟩ := Stack_configure_native_stages returned
  obtain ⟨keep4, keep6, _, reached⟩ := atSt.after_clock
  obtain ⟨after, unassigned⟩ := reached.commit_staged stages
  exact ⟨keep4, keep6, ⟨_, _, _, _, _, _, by
    simpa only [commitEvents, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
      using after⟩, unassigned⟩

theorem ipNativeUnifiedRel_commitReadback
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv}
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor ip l h) :
    IpNativeLiveBounds ip ∧ ∃ frames, IpLayerQueue.Owes (ipMem im) ip.host.icmp frames := by
  obtain ⟨_, _, _, _, _, st, atSt⟩ := rel
  exact ⟨atSt.inv.nativeBounds, st.q.owed, atSt.inv.owed⟩

end UnifiedIpCoreOps

#print axioms ipNativeUnifiedRel_configure_commit
#print axioms ipNativeUnifiedRel_commitReadback

end StackGlue.Poll

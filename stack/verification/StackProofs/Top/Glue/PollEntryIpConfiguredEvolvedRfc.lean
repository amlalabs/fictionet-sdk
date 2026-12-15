import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedInv

/-! Evolved post-commit IP relation (`IpEvolvedAt`, `IpEvolvedRel`) against
`ipEvolvedRfc` and `RfcFormIpReading.ipReading`.

Importing this module exposes the complete shared evolved IP interface for ingress,
egress, ordinary calls, bundle construction, and boundary lesson proofs:
- `IpEvolvedState`, `IpEvolvedEv`, `IpEvolvedStep`, `ipEvolvedRfc`, `FirstHopWithStatic`;
- `ipEvolvedRuns_det`, `ipEvolved_overdue_mono`, `ipEvolved_not_overdue_of_recoverable`,
  `ipEvolved_recoverable_of_not_overdue`, `ipEvolved_onTime_of_runs`, `ipEvolved_finished_of_nil`;
- `IpConfiguredRouteCache`, `IpEvolvedInv` (+ `.of_ipInv`, `.of_post_commit`, `.age_step`);
- `IpEvolvedAt`, `IpEvolvedRel` (+ `.of_ipRelHosts`, `.kept`, `.clock`, `.with_deferred`,
  `.with_retry`, `.snoc_normal`, `.snoc_age`, `.commit_step`, `.set_acquiring4_step`,
  `.record_failed`, `.record_waiting`, `.take_failed_v6`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section EvolvedRelation

variable {R MB : Usize}

/-- Detailed state-level relation between a native `IpState` and an `IpEvolvedState`
running under `ipEvolvedRfc` and `RfcFormIpReading.ipReading`. -/
structure IpEvolvedAt
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (s : StackDriven.IpState R MB) (l : List IpEvolvedEv) (h : List IpEv)
    (st : IpEvolvedState) : Prop where
  cfgBase : c = { c₀ with gateway4 := st.gateway4, gateway6 := c.gateway6 }
  addrs4Eq : st.addrs4 = e4
  routes4Eq : st.routes4 = r4
  routes6Eq : st.routes6 = r6
  runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ six₀ ctor) (IpEvolvedStep c₀ g4 g6) l st
  inv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s st.q
  v6_entries : ReasmV6Inv (hostOf c e4 e6 g4 g6) st.q.reasm
  kept : Kept (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h
  now_eq : s.host.now.val = (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).latest l
  aged : st.q.aged = s.host.now.val

/-- Public evolved IP relation matching `ParametricJoinedBundle.Rel₂` and `MeetsRfc`. -/
def IpEvolvedRel
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    (s : StackDriven.IpState R MB) (l : List IpEvolvedEv) (h : List IpEv) : Prop :=
  ∃ c e4 e6 r4 r6 st, IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st

theorem IpEvolvedAt.hostConfig_eq
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {st : IpEvolvedState}
    (atSt : IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    st.hostConfig c₀ g4 g6 = hostOf c e4 e6 g4 g6 := by
  unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
  rw [atSt.addrs4Eq]
  exact hostsOfConfig_now atSt.cfgBase atSt.inv.six

theorem IpEvolvedAt.runsInit
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {st : IpEvolvedState}
    (atSt : IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    IpEvolvedRuns c₀ e4₀ g4 g6 six₀ l st :=
  runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩)
    atSt.runs

theorem IpEvolvedAt.unfinished
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {st : IpEvolvedState}
    (atSt : IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    ∀ e ∈ st.q.reasm, ¬ ∃ n z, Finished e.2 n z := fun e he ⟨n, z, hf⟩ => by
  have := (ipEvolvedRuns_specInv atSt.runsInit).2 e.1 e.2 n z he hf
  rw [atSt.inv.heldNone] at this; simp at this

/-- Embed every starting `IpRelHosts` state into `IpEvolvedRel` via `l.map .normal`. -/
theorem IpEvolvedRel.of_ipRelHosts
    {H : Whole.Hosts} {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {ctor : Whole.State → Prop} {s : StackDriven.IpState R MB} {l : List Whole.Ev}
    {h : List IpEv} (hH : HostsOf H c₀ e4₀ g4 g6)
    (rel : IpRelHosts (StackEffect.Tx.ipMem R MB) H c₀ e4₀ g4 g6 ctor s l h) :
    IpEvolvedRel c₀ e4₀ g4 g6 H.six₀ ctor s (l.map .normal) h := by
  obtain ⟨c, e6, hgw, q, hAt⟩ := rel
  refine ⟨c, e4₀, e6, [], [], ⟨c₀.gateway4, e4₀, [], [], q⟩, {
    cfgBase := hgw, addrs4Eq := rfl, routes4Eq := rfl, routes6Eq := rfl
    runs := ipEvolved_runs_of_normal hH hAt.runs
    inv := IpEvolvedInv.of_ipInv hAt.inv
    v6_entries := hAt.v6_entries
    kept := ipEvolved_kept_of_normal hH hAt.kept
    now_eq := by rw [ipEvolved_latest_map_normal H]; exact hAt.now_eq
    aged := hAt.aged }⟩

theorem IpEvolvedRel.kept
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    Kept (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := rel; exact atSt.kept

theorem IpEvolvedRel.clock
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    s.host.now.val = (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).latest l := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := rel; exact atSt.now_eq

theorem IpEvolvedRel.with_deferred
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) (d : U64) :
    IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor { s with deferred_at := d } l h := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  exact ⟨c, e4, e6, r4, r6, st, { atSt with inv := atSt.inv.with_deferred d }⟩

theorem IpEvolvedRel.with_retry
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (d : U64) (retry : Option (addresses.Address × layer.Retry)) :
    IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor { s with deferred_at := d, retry := retry } l h := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  exact ⟨c, e4, e6, r4, r6, st, { atSt with inv := atSt.inv.with_retry d retry }⟩

/-- Append one non-reconfiguring `Whole.Step` as `.normal ev` to an `IpEvolvedAt` run. -/
theorem IpEvolvedAt.snoc_normal
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {st : IpEvolvedState} {q' : Whole.State} {ev : Whole.Ev}
    (atSt : IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hStep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices st.q ev q')
    (hNr : ¬ ev.Reconfig) :
    Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ six₀ ctor) (IpEvolvedStep c₀ g4 g6)
      (l ++ [.normal ev]) { st with q := q' } :=
  .snoc atSt.runs ⟨q', (Whole.hostStep_iff hNr).2 (by
    change Whole.Step (st.hostConfig c₀ g4 g6) ipChoices st.q ev q'
    rw [atSt.hostConfig_eq]; exact hStep), rfl⟩

/-- Append one silent timed `age` step at `s'.host.now.val` when monotonic `Host.set_now`
or another step advances the host clock without emitting another timed event. -/
theorem IpEvolvedAt.snoc_age
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {st : IpEvolvedState}
    (atSt : IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    {s' : StackDriven.IpState R MB} (hInv' : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s' st.q)
    (hMono : s.host.now.val ≤ s'.host.now.val) :
    ∃ keep4 keep6 qa,
      let ev : IpEvolvedEv := .normal (.age s'.host.now.val keep4 keep6)
      IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ [ev]) h { st with q := qa } ∧
      (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).At s'.host.now.val [ev] ∧
      Machines.Calls.OnTime (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) l [ev] s'.host.now.val s'.host.now.val := by
  obtain ⟨k4, k6, qa, hStep, hInvQa, hShape⟩ :=
    hInv'.age_step s'.host.now.val hInv'.agedLe (le_refl _)
  have hRun' := atSt.snoc_normal hStep (by intro hr; cases hr)
  have hRunInit' : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [.normal (.age s'.host.now.val k4 k6)])
      { st with q := qa } :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩)
      hRun'
  have hB : ipEvolvedBelow c₀ (.normal (.age s'.host.now.val k4 k6)) = [] := rfl
  have hA : ipEvolvedAbove c₀ (.normal (.age s'.host.now.val k4 k6)) = [] := rfl
  have hU : ipEvolvedUp c₀ (.normal (.age s'.host.now.val k4 k6)) = [] := rfl
  have hD : ipEvolvedDown c₀ (.normal (.age s'.host.now.val k4 k6)) = [] := rfl
  have hKept' : Kept (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
      (l ++ [.normal (.age s'.host.now.val k4 k6)]) h :=
    ⟨⟨_, hRunInit'⟩,
      by simpa [ipEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append, hB] using atSt.kept.below,
      by simpa [ipEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append, hA] using atSt.kept.above,
      by simpa [Machines.Rfc.madeUp, ipEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append, hU] using atSt.kept.up,
      by simpa [Machines.Rfc.madeDown, ipEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append, hD] using atSt.kept.down⟩
  have hAt : (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).At s'.host.now.val [.normal (.age s'.host.now.val k4 k6)] := by
    intro x hx tx htx; simp at hx; subst hx
    change some s'.host.now.val = some tx at htx; injection htx with htx; exact htx.symm
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  refine ⟨k4, k6, qa, {
    cfgBase := atSt.cfgBase, addrs4Eq := atSt.addrs4Eq, routes4Eq := atSt.routes4Eq
    routes6Eq := atSt.routes6Eq, runs := hRun', inv := hInvQa
    v6_entries := by rw [hShape]; exact atSt.v6_entries
    kept := hKept'
    now_eq := by
      rw [IpLayerTop.latest_append, ← atSt.now_eq, latest_singleton_some _ _ s'.host.now.val rfl]; omega
    aged := by rw [hShape] }, hAt,
    ipEvolved_onTime_of_runs atSt.runsInit (fun k r hm _ => atSt.inv.sound k r hm)
      hRunInit' hInvQa.heldNone (fun f hf => by rw [← hMtu]; exact hInvQa.owedWire f hf) hAt⟩

/-- Actual native `Stack.configure before ... = ok (true, out)` advances `IpEvolvedAt`
by one silent `.commit` event, preserving `Owes`/revalidation, live reassemblies,
`Kept`, clock, and aging unconditionally (including repeated commits). -/
theorem IpEvolvedAt.commit_step
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4_len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize} {routing : Routing}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (hcfg : Stack.configure before addrs4 addrs4_len addrs6 addrs6_len routing = ok (true, out))
    (atSt : IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 before.ip l h st) :
    let c' : Config :=
      { c with gateway4 := routing.gateway4, gateway6 := IpLayerSix.gatewayOf out.ip.host.six }
    let six' : Whole.Six :=
      ⟨configuredOf out.ip.host.six, [], routerOf out.ip.host.six.gateway,
        routerOf out.ip.host.six.router⟩
    let ev : IpEvolvedEv := .commit routing.gateway4 (liveGateway6 out.ip)
      (liveAddrs4 out.ip) (liveRoutes4 out.ip) (liveRoutes6 out.ip) six'
    ∃ st', IpConfiguredPostCommit before addrs6 addrs6_len routing out ∧
      IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c' (liveAddrs4 out.ip) []
        (liveRoutes4 out.ip) (liveRoutes6 out.ip) out.ip (l ++ [ev]) h st' := by
  intro c' six' ev
  obtain ⟨post, hOwedLegacy, -⟩ :=
    stack_configure_post_commit_native hcfg atSt.inv.bounds atSt.inv.owed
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
  have hRuns' : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ six₀ ctor) (IpEvolvedStep c₀ g4 g6)
      (l ++ [ev]) st' := .snoc atSt.runs ⟨rfl, hDefR, rfl⟩
  have hRunsInit' : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev]) st' :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩)
      hRuns'
  have hCfgBase' : c' = { c₀ with gateway4 := st'.gateway4, gateway6 := c'.gateway6 } := by
    show { c with gateway4 := routing.gateway4, gateway6 := IpLayerSix.gatewayOf out.ip.host.six } = _
    rw [atSt.cfgBase]
  refine ⟨st', post, {
    cfgBase := hCfgBase', addrs4Eq := rfl, routes4Eq := rfl, routes6Eq := rfl
    runs := hRuns', inv := IpEvolvedInv.of_post_commit atSt.inv post hOwedLegacy
    v6_entries := atSt.v6_entries
    kept := ⟨⟨st', hRunsInit'⟩,
      by simpa [ipEvolvedRfc, Machines.Rfc.ofSteps, ipEvolvedBelow, ev, List.flatMap_append] using atSt.kept.below,
      by simpa [ipEvolvedRfc, Machines.Rfc.ofSteps, ipEvolvedAbove, ev, List.flatMap_append] using atSt.kept.above,
      by simpa [Machines.Rfc.madeUp, ipEvolvedRfc, Machines.Rfc.ofSteps, ipEvolvedUp, ev, List.flatMap_append] using atSt.kept.up,
      by simpa [Machines.Rfc.madeDown, ipEvolvedRfc, Machines.Rfc.ofSteps, ipEvolvedDown, ev, List.flatMap_append] using atSt.kept.down⟩
    now_eq := by
      rw [post.aux.stable.2.2.2.2.1, atSt.now_eq, IpLayerTop.latest_append,
        latest_singleton_none _ _ rfl, Nat.max_zero]
    aged := by show st.q.aged = out.ip.host.now.val; rw [post.aux.stable.2.2.2.2.1]; exact atSt.aged }⟩

theorem IpEvolvedRel.commit_step
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4_len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize} {routing : Routing}
    {l : List IpEvolvedEv} {h : List IpEv}
    (hcfg : Stack.configure before addrs4 addrs4_len addrs6 addrs6_len routing = ok (true, out))
    (rel : IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor before.ip l h) :
    ∃ ev, IpConfiguredPostCommit before addrs6 addrs6_len routing out ∧
      IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor out.ip (l ++ [ev]) h := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  obtain ⟨st', post, atSt'⟩ := atSt.commit_step hcfg
  exact ⟨_, post, _, _, _, _, _, st', atSt'⟩

/-- Native `Ip.set_acquiring4` advances `IpEvolvedRel` by `[.normal (.setAcquiring4 active)]`
and appends `[.above (.call (.acquiring active))]` to the call history. -/
theorem IpEvolvedRel.set_acquiring4_step
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) (enabled : Bool) :
    ∃ s', Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) s enabled = ok s' ∧
      IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s'
        (l ++ [.normal (.setAcquiring4 enabled)]) (h ++ [.above (.call (.acquiring enabled))]) := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  let s' : StackDriven.IpState R MB :=
    { s with host := { s.host with acquiring4 := if enabled then .OnLink else .No } }
  have hSet : Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) s enabled = ok s' := by
    unfold Ip.set_acquiring4; cases enabled <;> rfl
  let q' : Whole.State := { st.q with acquiring4 := enabled }
  have hRuns' := atSt.snoc_normal (q' := q') (ev := .setAcquiring4 enabled) rfl (by simp [Whole.Ev.Reconfig])
  have hRunsInit' : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [.normal (.setAcquiring4 enabled)])
      { st with q := q' } :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩)
      hRuns'
  have hInv' : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s' q' := { atSt.inv with
    pmax := atSt.inv.pmax.frame rfl rfl rfl
    routeCache := ⟨atSt.inv.routeCache.last4_empty, atSt.inv.routeCache.last6_valid⟩
    acquiring4 := by cases enabled <;> rfl }
  have hB : ipEvolvedBelow c₀ (.normal (.setAcquiring4 enabled)) = [] := rfl
  have hA : ipEvolvedAbove c₀ (.normal (.setAcquiring4 enabled)) = [.setAcquiring4 enabled] := rfl
  have hU : ipEvolvedUp c₀ (.normal (.setAcquiring4 enabled)) = [] := rfl
  have hD : ipEvolvedDown c₀ (.normal (.setAcquiring4 enabled)) = [] := rfl
  have hKept' : Kept (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
      (l ++ [.normal (.setAcquiring4 enabled)]) (h ++ [.above (.call (.acquiring enabled))]) := by
    refine ⟨⟨_, hRunsInit'⟩, ?_, ?_, ?_, ?_⟩
    · simpa [tookBelow_append, tookBelow, ipEvolvedRfc, Machines.Rfc.ofSteps, hB,
        List.flatMap_append] using atSt.kept.below
    · simpa [tookAbove_append, tookAbove, RfcFormIpReading.ipReading, ipEvolvedRfc,
        Machines.Rfc.ofSteps, hA, List.flatMap_append] using
        congrArg (· ++ [Whole.FromTransport.setAcquiring4 enabled]) atSt.kept.above
    · simpa [Machines.Rfc.madeUp, ups_append, ups, Ev.asUp, List.filterMap_cons, List.filterMap_nil,
        ipEvolvedRfc, Machines.Rfc.ofSteps, hU, List.flatMap_append] using atSt.kept.up
    · simpa [Machines.Rfc.madeDown, downs_append, downs, Ev.asDown, List.filterMap_cons,
        List.filterMap_nil, ipEvolvedRfc, Machines.Rfc.ofSteps, hD, List.flatMap_append] using atSt.kept.down
  exact ⟨s', hSet, c, e4, e6, r4, r6, { st with q := q' }, {
    cfgBase := atSt.cfgBase, addrs4Eq := atSt.addrs4Eq, routes4Eq := atSt.routes4Eq
    routes6Eq := atSt.routes6Eq, runs := hRuns', inv := hInv', v6_entries := atSt.v6_entries
    kept := hKept'
    now_eq := by
      show s.host.now.val = _
      rw [atSt.now_eq, IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero]
    aged := atSt.aged }⟩

theorem IpEvolvedRel.record_failed
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) (token : Nat) :
    IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l (h ++ [.failed token]) := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  refine ⟨c, e4, e6, r4, r6, st, { atSt with kept := ⟨atSt.kept.allowed, ?_, ?_, ?_, ?_⟩ }⟩
  · simpa [tookBelow_append, tookBelow, RfcFormIpReading.ipReading] using atSt.kept.below
  · simpa [tookAbove_append, tookAbove] using atSt.kept.above
  · simpa [ups_append, ups, Ev.asUp, List.filterMap_cons, List.filterMap_nil] using atSt.kept.up
  · simpa [downs_append, downs, Ev.asDown, List.filterMap_cons, List.filterMap_nil] using atSt.kept.down

theorem IpEvolvedRel.record_waiting
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) (token : Nat) :
    IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l (h ++ [.waiting token]) := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  refine ⟨c, e4, e6, r4, r6, st, { atSt with kept := ⟨atSt.kept.allowed, ?_, ?_, ?_, ?_⟩ }⟩
  · simpa [tookBelow_append, tookBelow, RfcFormIpReading.ipReading] using atSt.kept.below
  · simpa [tookAbove_append, tookAbove] using atSt.kept.above
  · simpa [ups_append, ups, Ev.asUp, List.filterMap_cons, List.filterMap_nil] using atSt.kept.up
  · simpa [downs_append, downs, Ev.asDown, List.filterMap_cons, List.filterMap_nil] using atSt.kept.down

/-- Taking the pending IPv6 resolution failure token clears `s.failed_v6`, preserves
`IpEvolvedRel`, and records the token in `h` when nonzero. -/
theorem IpEvolvedRel.take_failed_v6
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    ∃ token next,
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.take_failed_v6
        (StackEffect.Tx.ipMem R MB) s = ok (token, next) ∧
      IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor next l
        (h ++ token.toList.map fun t => Ev.failedUp t.val) := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  let token : Option U64 := if s.failed_v6 = 0#u64 then none else some s.failed_v6
  have hTake : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.take_failed_v6
      (StackEffect.Tx.ipMem R MB) s = ok (token, { s with failed_v6 := 0#u64 }) := by
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.take_failed_v6
    by_cases empty : s.failed_v6 = 0#u64 <;> simp [token, empty]
  refine ⟨token, { s with failed_v6 := 0#u64 }, hTake, c, e4, e6, r4, r6, st,
    { atSt with inv := atSt.inv.with_failed_v6 0#u64, kept := ?_ }⟩
  by_cases empty : s.failed_v6 = 0#u64
  · simpa only [token, empty, ↓reduceIte, Option.toList_none, List.map_nil, List.append_nil]
      using atSt.kept
  · refine ⟨atSt.kept.allowed, ?_, ?_, ?_, ?_⟩
    · simpa [token, empty, tookBelow_append, tookBelow] using atSt.kept.below
    · simpa [token, empty, tookAbove_append, tookAbove] using atSt.kept.above
    · simpa [token, empty, ups_append, ups, Ev.asUp, List.filterMap_cons, List.filterMap_nil] using atSt.kept.up
    · simpa [token, empty, downs_append, downs, Ev.asDown, List.filterMap_cons, List.filterMap_nil] using atSt.kept.down

end EvolvedRelation

#print axioms IpEvolvedAt.hostConfig_eq
#print axioms IpEvolvedAt.runsInit
#print axioms IpEvolvedAt.unfinished
#print axioms IpEvolvedRel.of_ipRelHosts
#print axioms IpEvolvedRel.kept
#print axioms IpEvolvedRel.clock
#print axioms IpEvolvedRel.with_deferred
#print axioms IpEvolvedRel.with_retry
#print axioms IpEvolvedAt.snoc_normal
#print axioms IpEvolvedAt.snoc_age
#print axioms IpEvolvedAt.commit_step
#print axioms IpEvolvedRel.commit_step
#print axioms IpEvolvedRel.set_acquiring4_step
#print axioms IpEvolvedRel.record_failed
#print axioms IpEvolvedRel.record_waiting
#print axioms IpEvolvedRel.take_failed_v6

end StackGlue.Poll

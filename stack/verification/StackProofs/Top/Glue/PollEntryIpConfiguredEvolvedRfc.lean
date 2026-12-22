import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedCommit

/-! Evolved post-commit IP relation (`IpEvolvedAt`, `IpEvolvedRel`) against
`ipEvolvedRfc` and `RfcFormIpReading.ipReading`.

Importing this module exposes the complete shared evolved IP interface for ingress,
egress, ordinary calls, bundle construction, and boundary lesson proofs:
- `IpEvolvedState`, `IpEvolvedEv`, `IpEvolvedStep`, `ipEvolvedRfc`, `FirstHopWithStatic`;
- `ipEvolvedRuns_det`, `ipEvolved_overdue_mono`, `ipEvolved_not_overdue_of_recoverable`,
  `ipEvolved_recoverable_of_not_overdue`, `ipEvolved_onTime_of_runs`, `ipEvolved_finished_of_nil`;
- `IpConfiguredRouteCache`, `IpEvolvedInv` (+ `.of_ipInv`, `.commit`, `.age_step`);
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

/-- Detailed state-level relation between a native `IpState` and an `IpEvolvedState`. `g4` and
`g6` are the groups joined at the start; the invariant is at those joined now. The state is
running under `ipEvolvedRfc` and `RfcFormIpReading.ipReading`. -/
structure IpEvolvedAt
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (s : StackDriven.IpState R MB) (l : List IpEvolvedEv) (h : List IpEv)
    (st : IpEvolvedState) : Prop where
  cfgBase : c = { st.settings c₀ with gateway4 := st.gateway4, gateway6 := c.gateway6 }
  addrs4Eq : st.addrs4 = e4
  routes4Eq : st.routes4 = r4
  routes6Eq : st.routes6 = r6
  runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) l st
  inv : IpEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 s st.q
  v6_entries : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) st.q.reasm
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
    st.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
  unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
  rw [atSt.addrs4Eq]
  refine hostsOfConfig_now atSt.cfgBase atSt.inv.six ?_ atSt.inv.loopback atSt.inv.timeout4
  rw [atSt.inv.gateway4]
  exact congrArg _ (congrArg Config.gateway4 atSt.cfgBase)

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

/-- A run with no event that sets the host keeps the IPv4 default gateway it started with. -/
private theorem runs_quiet_gateway4 {H : Whole.Hosts} {ctor : Whole.State → Prop}
    {l : List Whole.Ev} {q : Whole.State}
    (run : Machines.Rfc.Runs (fun q₀ => IpLayerRuns.Start H q₀ ∧ ctor q₀) (Whole.HostStep H ipChoices) l q)
    (quiet : ∀ e ∈ l, ¬ e.SetsHost) : q.gateway4 = H.gateway4₀ := by
  induction run with
  | nil hi => exact hi.1.2.2.1
  | @snoc l0 q0 q1 e _ step ih =>
    rw [step.gateway4, ← ih fun x hx => quiet x (List.mem_append_left _ hx)]
    cases e
    case setGateway4 =>
      exact ((quiet _ (List.mem_append_right _ (List.mem_singleton_self _))) trivial).elim
    all_goals rfl

/-- The IPv4 default gateway as the RFC state holds it names one native gateway. -/
private theorem ipGateway4_inj {a b : U32}
    (same : RfcFormIpReading.ipGateway4 a = RfcFormIpReading.ipGateway4 b) : a = b := by
  unfold RfcFormIpReading.ipGateway4 at same
  by_cases ha : a = 0#u32 <;> by_cases hb : b = 0#u32
  · rw [ha, hb]
  · simp [ha, hb] at same
  · simp [ha, hb] at same
  · simp only [ha, hb, ↓reduceIte, Option.some.injEq] at same
    exact UScalar.eq_of_val_eq (natBytes4_inj _ _ (by scalar_tac) (by scalar_tac) same)

/-- Embed every starting `IpRelHosts` state into `IpEvolvedRel` via `l.map .normal`. -/
theorem IpEvolvedRel.of_ipRelHosts
    {H : Whole.Hosts} {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {ctor : Whole.State → Prop} {s : StackDriven.IpState R MB} {l : List Whole.Ev}
    {h : List IpEv} (hH : HostsOf H c₀ e4₀ g4 g6) (hlb : H.loopback₀ = c₀.loopback)
    (hto : H.timeout4₀ = c₀.reassembly_timeout_ms.val)
    (hgw₀ : H.gateway4₀ = RfcFormIpReading.ipGateway4 c₀.gateway4)
    (hlbc : s.host.config.loopback = c₀.loopback)
    (htoc : s.host.config.reassembly_timeout_ms = c₀.reassembly_timeout_ms)
    (setting : s.host.config.any_ip = c₀.any_ip)
    (rel : IpRelHosts (StackEffect.Tx.ipMem R MB) H c₀ e4₀ g4 g6 ctor s l h)
    (quiet : ∀ e ∈ l, ¬ e.SetsHost) :
    IpEvolvedRel c₀ e4₀ g4 g6 H.six₀ ctor s (l.map .normal) h := by
  obtain ⟨c, e6, hgw, q, hAt⟩ := rel
  have base : c = { c₀ with gateway6 := c.gateway6 } := by
    have lb : c.loopback = c₀.loopback := by rw [← hAt.inv.cfgEq]; exact hlbc
    have tm : c.reassembly_timeout_ms = c₀.reassembly_timeout_ms := by
      rw [← hAt.inv.cfgEq]; exact htoc
    have anyIp : c.any_ip = c₀.any_ip := by rw [← hAt.inv.cfgEq]; exact setting
    have gw : c.gateway4 = c₀.gateway4 := ipGateway4_inj
      (hAt.inv.gateway4.symm.trans ((runs_quiet_gateway4 hAt.runs quiet).trans hgw₀))
    unfold GatewayOf at hgw; rw [lb, tm, anyIp, gw] at hgw; exact hgw
  refine ⟨c, e4₀, e6, [], [], ⟨c₀.any_ip, g4, g6, c₀.reassembly_timeout_ms, c₀.gateway4, e4₀, [], [], q⟩, {
    cfgBase := base, addrs4Eq := rfl, routes4Eq := rfl, routes6Eq := rfl
    runs := ipEvolved_runs_of_normal hH hlb hto hgw₀ hAt.runs quiet
    inv := IpEvolvedInv.of_ipInv hAt.inv
    v6_entries := hAt.v6_entries
    kept := ipEvolved_kept_of_normal hH hlb hto hgw₀ hAt.kept quiet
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
    (hStep : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q ev q')
    (hNr : ¬ ev.Reconfig)
    (quiet : ¬ ev.SetsHost := by not_sets_host) :
    Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
      (l ++ [.normal ev]) { st with q := q' } :=
  .snoc atSt.runs ⟨quiet, q', (Whole.hostStep_iff hNr).2 (by
    change Whole.Step (st.hostConfig c₀) ipChoices st.q ev q'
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
    {s' : StackDriven.IpState R MB} (hInv' : IpEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' st.q)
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

/-- A native configuration the host accepts is the one event `.commit` of its change: no
frame, no delivery, and the clock and the live reassemblies as they were. It holds after
any earlier configurations. -/
theorem IpEvolvedAt.commit_step
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4_len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (hcfg : Stack.configure before addrs4 addrs4_len addrs6 addrs6_len routing = ok (true, out))
    (atSt : IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 before.ip l h st) :
    let change := commitOf before out
    IpConfiguredPostCommit before addrs6 addrs6_len routing out ∧
      IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor
        { c with gateway4 := change.gateway4, gateway6 := change.gateway6 }
        change.addrs4 change.addrs6 change.routes4 change.routes6 out.ip
        (l ++ [.commit change]) h
        { st with
          gateway4 := change.gateway4, addrs4 := change.addrs4
          routes4 := change.routes4, routes6 := change.routes6
          q := change.state (st.settings c₀) ⟨st.gateway4, st.addrs4, st.routes4⟩ st.q } := by
  intro change
  have gateway : c.gateway4 = st.gateway4 := by rw [atSt.cfgBase]
  obtain ⟨post, fits, inv⟩ := IpEvolvedInv.commit (base := st.settings c₀) hcfg atSt.inv atSt.aged
    (by rw [gateway]; exact atSt.cfgBase)
  rw [gateway] at fits
  rw [gateway, ← atSt.addrs4Eq, ← atSt.routes4Eq] at inv
  let after : IpEvolvedState :=
    { st with
      gateway4 := change.gateway4, addrs4 := change.addrs4
      routes4 := change.routes4, routes6 := change.routes6
      q := change.state (st.settings c₀) ⟨st.gateway4, st.addrs4, st.routes4⟩ st.q }
  have runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
      (l ++ [.commit change]) after := .snoc atSt.runs ⟨fits, rfl⟩
  have init : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [.commit change]) after :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩)
      runs
  have now := post.aux.stable.2.2.2.2.1
  refine ⟨post, {
    cfgBase := by
      show { c with gateway4 := change.gateway4, gateway6 := change.gateway6 } = _
      rw [atSt.cfgBase]
    addrs4Eq := rfl, routes4Eq := rfl, routes6Eq := rfl
    runs := runs, inv := inv
    v6_entries := atSt.v6_entries
    kept := ⟨⟨_, init⟩,
      by simpa [ipEvolvedRfc, Machines.Rfc.ofSteps, ipEvolvedBelow, List.flatMap_append] using atSt.kept.below,
      by simpa [ipEvolvedRfc, Machines.Rfc.ofSteps, ipEvolvedAbove, List.flatMap_append] using atSt.kept.above,
      by simpa [Machines.Rfc.madeUp, ipEvolvedRfc, Machines.Rfc.ofSteps, ipEvolvedUp, List.flatMap_append] using atSt.kept.up,
      by simpa [Machines.Rfc.madeDown, ipEvolvedRfc, Machines.Rfc.ofSteps, ipEvolvedDown, List.flatMap_append] using atSt.kept.down⟩
    now_eq := by
      rw [now, atSt.now_eq, IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero]
    aged := by show st.q.aged = out.ip.host.now.val; rw [now]; exact atSt.aged }⟩

theorem IpEvolvedRel.commit_step
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4_len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {l : List IpEvolvedEv} {h : List IpEv}
    (hcfg : Stack.configure before addrs4 addrs4_len addrs6 addrs6_len routing = ok (true, out))
    (rel : IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor before.ip l h) :
    IpConfiguredPostCommit before addrs6 addrs6_len routing out ∧
      IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor out.ip (l ++ [.commit (commitOf before out)]) h := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  obtain ⟨post, after⟩ := atSt.commit_step hcfg
  exact ⟨post, _, _, _, _, _, _, after⟩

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
  have hInv' : IpEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q' := { atSt.inv with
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

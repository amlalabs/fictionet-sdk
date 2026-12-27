import IpLayer.Top.Form.Stays
import IpLayer.Top.Runs.AnyStart
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedCommit
import StackProofs.Top.Glue.PollEntryIpPlaces6
import StackProofs.Top.Glue.PollPublicReachedSettingsAddressLimitConfigure

/-! Evolved post-commit IP relation (`IpEvolvedAt`, `IpEvolvedRel`) against
`ipEvolvedRfc` and `RfcFormIpReading.ipReading`.

Importing this module exposes the complete shared evolved IP interface for ingress,
egress, ordinary calls, bundle construction, and boundary lesson proofs:
- `IpEvolvedState`, `IpEvolvedEv`, `IpEvolvedStep`, `ipEvolvedRfc`, `FirstHopWithStatic`;
- `ipEvolvedRuns_det`, `ipEvolved_overdue_mono`, `ipEvolved_not_overdue_of_recoverable`,
  `ipEvolved_recoverable_of_not_overdue`, `ipEvolved_onTime_of_runs`, `ipEvolved_finished_of_nil`;
- `IpConfiguredRouteCache`, `IpEvolvedInv` (+ `.commit`, `.age_step`);
- `IpEvolvedAt`, `IpEvolvedRel` (+ `.kept`, `.clock`, `.with_deferred`,
  `.with_retry`, `.snoc_normal`, `.commit_step`, `.set_acquiring4_step`,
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
    (six₀ : StartSix) (ctor : Whole.State → Prop)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (s : StackDriven.IpState R MB) (l : List IpEvolvedEv) (h : List IpEv)
    (st : IpEvolvedState) : Prop where
  cfgBase : c = { st.settings c₀ with gateway4 := st.gateway4, gateway6 := c.gateway6 }
  addrs4Eq : st.addrs4 = e4
  routes4Eq : st.tried4 = r4
  routes6Eq : st.tried6 = r6
  places : IpPlaces six₀ s
  runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) l st
  inv : IpEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 s st.q
  v6_entries : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) st.q.reasm
  kept : Kept (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h
  now_eq : s.host.now.val = (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).latest l
  aged : st.q.aged = s.host.now.val

macro_rules
  | `(tactic| ip_places) => `(tactic| exact (IpEvolvedAt.places (by assumption)).kept (by keeps_places))

/-- Public evolved IP relation matching `ParametricJoinedBundle.Rel₂` and `MeetsRfc`. -/
def IpEvolvedRel
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop)
    (s : StackDriven.IpState R MB) (l : List IpEvolvedEv) (h : List IpEv) : Prop :=
  ∃ c e4 e6 r4 r6 st, IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st

theorem IpEvolvedAt.hostConfig_eq
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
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
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {st : IpEvolvedState}
    (atSt : IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    IpEvolvedRuns c₀ e4₀ g4 g6 six₀ l st :=
  runs_any_start atSt.runs

theorem IpEvolvedAt.unfinished
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {st : IpEvolvedState}
    (atSt : IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    ∀ e ∈ st.q.reasm, ¬ ∃ n z, Finished e.2 n z := fun e he ⟨n, z, hf⟩ => by
  have := (ipEvolvedRuns_specInv atSt.runsInit).2 e.1 e.2 n z he hf
  rw [atSt.inv.heldNone] at this; simp at this

theorem IpEvolvedRel.kept
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    Kept (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := rel; exact atSt.kept

theorem IpEvolvedRel.clock
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    s.host.now.val = (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).latest l := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := rel; exact atSt.now_eq

theorem IpEvolvedRel.with_deferred
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) (d : U64) :
    IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor { s with deferred_at := d } l h := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  exact ⟨c, e4, e6, r4, r6, st, { atSt with inv := atSt.inv.with_deferred d }⟩

theorem IpEvolvedRel.with_retry
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (d : U64) (retry : Option (addresses.Address × layer.Retry)) :
    IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor { s with deferred_at := d, retry := retry } l h := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  exact ⟨c, e4, e6, r4, r6, st, { atSt with inv := atSt.inv.with_retry d retry }⟩

/-- Append one non-reconfiguring `Whole.Step` as `.normal ev` to an `IpEvolvedAt` run. -/
theorem IpEvolvedAt.snoc_counted
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {st : IpEvolvedState} {q' : Whole.State} {ev : Whole.Ev}
    (atSt : IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hStep : CountedIds4 c (Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices) st.q ev q')
    (hNr : ¬ ev.Reconfig)
    (quiet : ¬ ev.SetsHost := by not_sets_host)
    (stays : st.after ev q' = { st with q := q' } := by rfl) :
    Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
      (l ++ [.normal ev]) { st with q := q' } :=
  .snoc atSt.runs (IpEvolvedStep.counted_stays quiet q' hNr (by
    change CountedIds4 c₀ (Whole.Step (st.hostConfig c₀) ipChoices) st.q ev q'
    rw [atSt.hostConfig_eq]; exact hStep.of_key (by rw [atSt.cfgBase])) stays)

theorem IpEvolvedAt.snoc_normal
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {st : IpEvolvedState} {q' : Whole.State} {ev : Whole.Ev}
    (atSt : IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hStep : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q ev q')
    (hNr : ¬ ev.Reconfig)
    (quiet : ¬ ev.SetsHost := by not_sets_host)
    (silent : ev.readsIds4 = false := by rfl)
    (stays : st.after ev q' = { st with q := q' } := by rfl) :
    Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
      (l ++ [.normal ev]) { st with q := q' } :=
  atSt.snoc_counted (.quiet hStep silent) hNr quiet stays

/-- A native configuration the host accepts is the one event `.commit` of its change: no
frame, no delivery, and the clock and the live reassemblies as they were. It holds after
any earlier configurations. -/
theorem IpEvolvedAt.commit_step
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4_len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (hcfg : Stack.configure before addrs4 addrs4_len addrs6 addrs6_len routing = ok (true, out))
    (atSt : IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 before.ip l h st) :
    let change := commitOf before out
    IpConfiguredPostCommit before addrs6 addrs6_len routing out ∧
      IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor
        { c with gateway4 := change.gateway4, gateway6 := change.gateway6 }
        change.addrs4 change.addrs6 (triedRoutes4 out.ip) (triedRoutes6 out.ip) out.ip
        (l ++ [.commit change]) h
        { st with
          gateway4 := change.gateway4, addrs4 := change.addrs4
          routes4 := change.routes4, default4 := 0, routes6 := change.routes6, default6 := 0
          q := change.state (st.settings c₀) ⟨st.gateway4, st.addrs4, st.tried4⟩ st.q } := by
  intro change
  have gateway : c.gateway4 = st.gateway4 := by rw [atSt.cfgBase]
  obtain ⟨post, fits, inv⟩ := IpEvolvedInv.commit (base := st.settings c₀) hcfg atSt.inv atSt.aged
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
  have init : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [.commit change]) after :=
    runs_any_start runs
  have now := post.aux.stable.now
  refine ⟨post, {
    cfgBase := by
      show { c with gateway4 := change.gateway4, gateway6 := change.gateway6 } = _
      rw [atSt.cfgBase]
    addrs4Eq := rfl, routes4Eq := post.tried.1, routes6Eq := post.tried.2, places := atSt.places.kept (stack_configure_keeps_table_limits hcfg)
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
    {six₀ : StartSix} {ctor : Whole.State → Prop}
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
    {six₀ : StartSix} {ctor : Whole.State → Prop}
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
    runs_any_start hRuns'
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
  exact ⟨s', hSet, c, e4, e6, r4, r6, { st with q := q' }, { atSt with
    places := atSt.places.kept (by keeps_places), runs := hRuns', inv := hInv'
    kept := hKept'
    now_eq := by
      show s.host.now.val = _
      rw [atSt.now_eq, IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero] }⟩

theorem IpEvolvedRel.record_failed
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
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
    {six₀ : StartSix} {ctor : Whole.State → Prop}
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
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    ∃ token next,
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.take_failed_v6
        (StackEffect.Tx.ipMem R MB) s = ok (token, next) ∧
      IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor next l
        (h ++ token.toList.map fun t => Ev.failedUp t.val) := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  let token : Option U128 := if s.failed_v6 = 0#u128 then none else some s.failed_v6
  have hTake : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.take_failed_v6
      (StackEffect.Tx.ipMem R MB) s = ok (token, { s with failed_v6 := 0#u128 }) := by
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.take_failed_v6
    by_cases empty : s.failed_v6 = 0#u128 <;> simp [token, empty]
  refine ⟨token, { s with failed_v6 := 0#u128 }, hTake, c, e4, e6, r4, r6, st,
    { atSt with inv := atSt.inv.with_failed_v6 0#u128, kept := ?_ }⟩
  by_cases empty : s.failed_v6 = 0#u128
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
#print axioms IpEvolvedRel.kept
#print axioms IpEvolvedRel.clock
#print axioms IpEvolvedRel.with_deferred
#print axioms IpEvolvedRel.with_retry
#print axioms IpEvolvedAt.snoc_normal
#print axioms IpEvolvedAt.commit_step
#print axioms IpEvolvedRel.commit_step
#print axioms IpEvolvedRel.set_acquiring4_step
#print axioms IpEvolvedRel.record_failed
#print axioms IpEvolvedRel.record_waiting
#print axioms IpEvolvedRel.take_failed_v6

end StackGlue.Poll

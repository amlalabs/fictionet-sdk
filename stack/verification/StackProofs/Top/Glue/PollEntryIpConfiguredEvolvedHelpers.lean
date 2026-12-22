import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedRfc
import StackProofs.Top.Glue.PollEntryIpConfiguredReasmWire
import StackProofs.Effect.Tx.LinkIpChain
import IpLayer.Lemmas.FrontFitting
import IpLayer.Lemmas.V6.Send.HostSameCore
import IpLayer.Top.LaterClock

/-! Shared evolved post-commit IP arrival helpers (`IpEvolvedArrives`,
`close_evolved_at_clock`, `controlOnly_of_evolvedAt`), `IpEvolvedInv` frame and
routing helpers (`ipEvolvedInv_of_hostSameCore`, `IpEvolvedInv.with_set_now`,
`IpEvolvedInv.reasm_merged`, `hostConfigWithStatic_v4_eq`,
`hostConfigWithStatic_v6_eq`), and `settle_owed_evolved` directly on
`IpEvolvedInv` with arbitrary live static routes `r4`/`r6`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open IpLayerV4 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section EvolvedArrivalHelpers

variable {R MB : Usize}

/-- The arrival clause of `IpAdmittedClockSpec` for native `ipTakes R MB`
against `ipEvolvedRfc` and `IpEvolvedRel`, including exact `HeldThen` and
`refused` obligations. What is left waiting is control-only by the log after the arrival. -/
def IpEvolvedArrives
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    (s : StackDriven.IpState R MB) (l : List IpEvolvedEv) (h : List IpEv)
    (now : U64) (b : fictionet_interface_packets.ToIp (Slice U8)) : Prop :=
  let r := ipEvolvedRfc c₀ e4₀ g4 g6 six₀
  let m := StackDriven.Prepare.ipTakes R MB
  ∃ a s', m.arrive s now b = ok (a, s') ∧
    Machines.Calls.Hands RfcFormIpReading.ipBack b a ∧
    ((∃ es,
        (a ≠ .Held → IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es)
          (h ++ .below b :: Machines.Calls.answer a)) ∧
        r.At (r.clock l now) es ∧
        Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) ∧
        (a = .Held → Machines.Calls.HeldThen m r RfcFormIpReading.ipBackUp
          (IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor) s' (l ++ es) (h ++ [.below b]) now) ∧
        ∀ x, a = .Up x → ∀ why, RfcFormIpReading.ipBackUp why x → ∃ s'' es',
          m.refused s' now why = ok s'' ∧
          IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s'' (l ++ es ++ es')
            (h ++ .below b :: Machines.Calls.answer a ++ [.above (.refusal why)]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          Machines.Calls.OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∨
     (a = .Done ∧
      (Machines.Calls.OwesPrepare m s now ∨ Machines.Calls.HeldBack m s now) ∧
      ∃ es, r.controlOnly (l ++ es) (RfcFormIpReading.ipReading.below (Machines.Calls.downs h) (.record b)) ∧
        IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) (h ++ [.offered b]) ∧
        r.At (r.clock l now) es ∧
        Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now)))

theorem ipEvolvedRfc_clock_eq
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {st : IpEvolvedState}
    (atSt : IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) (now : U64) :
    (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now =
      max (min now.val (U64.max - 1)) s.host.now.val := by
  simp only [Machines.Rfc.clock, Machines.callTime, atSt.now_eq]

theorem IpEvolvedAt.snoc_routed
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {st : IpEvolvedState} {q' : Whole.State} {ev : Whole.Ev}
    {lookupNow : Nat} {sg4 : Option U32} {sg6 : Option U128}
    (atSt : IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hNr : ¬ ev.Reconfig)
    (hTime : lookupNow = st.q.aged ∨
      (Whole.whole (hostsOfConfig c₀ c₀.gateway4 [] [] [] ⟨[], [], none, none⟩) ipChoices).time ev = some lookupNow)
    (hR4 : ∀ gw, sg4 = some gw → ∃ dst4,
      LongestPrefixRoute4 (r4.map toSpecRoute4) dst4 lookupNow (some gw.bv))
    (hR6 : ∀ gw, sg6 = some gw → ∃ dst6,
      LongestPrefixRoute6 (r6.map toSpecRoute6) dst6 lookupNow (some gw.bv))
    (hStep : Whole.Step (hostConfigWithStatic (hostOf c e4 e6 st.groups4 st.groups6) sg4 sg6) ipChoices st.q ev q')
    (quiet : ¬ ev.SetsHost := by not_sets_host) :
    Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
      (l ++ [.routed ev lookupNow sg4 sg6]) { st with q := q' } :=
  .snoc atSt.runs ⟨quiet, hNr, hTime, by rw [atSt.routes4Eq]; exact hR4, by rw [atSt.routes6Eq]; exact hR6,
    q', by rw [atSt.hostConfig_eq]; exact hStep, rfl⟩

/-- Append an arbitrary event suffix `es` and call suffix `xs` to `Kept`,
given that the new trace runs to `st'` and the four I/O channels match. -/
theorem kept_evolved_append
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {l es : List IpEvolvedEv} {h xs : List IpEv} {st' : IpEvolvedState}
    (hRun' : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) st')
    (hKept : Kept (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h)
    (hB : es.flatMap (ipEvolvedBelow c₀) = tookBelow RfcFormIpReading.ipReading h xs)
    (hA : es.flatMap (ipEvolvedAbove c₀) = tookAbove RfcFormIpReading.ipReading h xs)
    (hU : List.Forall₂ RfcFormIpReading.ipReading.up (ups xs) (es.flatMap (ipEvolvedUp c₀)))
    (hD : List.Forall₂ RfcFormIpReading.ipReading.down (downs xs) (es.flatMap (ipEvolvedDown c₀))) :
    Kept (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading (l ++ es) (h ++ xs) := by
  have forall2_append : ∀ {α β : Type} {P : α → β → Prop} {a₁ a₂ : List α} {b₁ b₂ : List β},
      List.Forall₂ P a₁ b₁ → List.Forall₂ P a₂ b₂ → List.Forall₂ P (a₁ ++ a₂) (b₁ ++ b₂) := by
    intro α β P a₁ a₂ b₁ b₂ h1 h2
    induction h1 with
    | nil => exact h2
    | cons hp _ ih => exact .cons hp ih
  refine ⟨⟨st', hRun'⟩, ?_, ?_, ?_, ?_⟩
  · change (l ++ es).flatMap (ipEvolvedBelow c₀) = _
    have hkb : l.flatMap (ipEvolvedBelow c₀) = tookBelow RfcFormIpReading.ipReading [] h := hKept.below
    rw [List.flatMap_append, tookBelow_append, List.nil_append, hkb, hB]
  · change (l ++ es).flatMap (ipEvolvedAbove c₀) = _
    have hka : l.flatMap (ipEvolvedAbove c₀) = tookAbove RfcFormIpReading.ipReading [] h := hKept.above
    rw [List.flatMap_append, tookAbove_append, List.nil_append, hka, hA]
  · change List.Forall₂ _ (ups (h ++ xs)) ((l ++ es).flatMap (ipEvolvedUp c₀))
    rw [List.flatMap_append, ups_append]; exact forall2_append hKept.up hU
  · change List.Forall₂ _ (downs (h ++ xs)) ((l ++ es).flatMap (ipEvolvedDown c₀))
    rw [List.flatMap_append, downs_append]; exact forall2_append hKept.down hD

/-- Close an evolved pre-state at clock `t` by appending one silent `.normal (.age t ...)`
event if `st'.q.aged ≠ s'.host.now.val` (when `s'.host.now.val = t`), producing a full
`IpEvolvedAt`, `At t`, and `OnTime` receipt. -/
theorem close_evolved_at_clock
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c c' : Config} {e4 e4' : List Cidr4} {e6 e6' : List Cidr6}
    {r4 r4' : List routes.Route4} {r6 r6' : List routes.Route6}
    {s s' : StackDriven.IpState R MB} {l es : List IpEvolvedEv} {h h' : List IpEv}
    {st st' : IpEvolvedState} {t : Nat}
    (at0 : IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hCfgBase' : c' = { st'.settings c₀ with gateway4 := st'.gateway4, gateway6 := c'.gateway6 })
    (hE4' : st'.addrs4 = e4') (hR4' : st'.routes4 = r4') (hR6' : st'.routes6 = r6')
    (hRuns' : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ es) st')
    (hInv' : IpEvolvedInv c' e4' e6' r4' r6' st'.groups4 st'.groups6 s' st'.q)
    (hV6' : ReasmV6Inv (hostOf c' e4' e6' st'.groups4 st'.groups6) st'.q.reasm)
    (hKept' : Kept (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading (l ++ es) h')
    (hNow' : s'.host.now.val = (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es))
    (hAt : (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).At t es)
    (hMove : st'.q.aged = s'.host.now.val ∨ s'.host.now.val = t) :
    ∃ es' st'',
      IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c' e4' e6' r4' r6' s' (l ++ es') h' st'' ∧
      (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).At t es' ∧
      Machines.Calls.OnTime (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) l es' t t := by
  have hMtu' : c'.mtu = c₀.mtu := by rw [hCfgBase']
  have hRunInit' : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) st' :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hRuns'
  by_cases hAged : st'.q.aged = s'.host.now.val
  · refine ⟨es, st',
      { cfgBase := hCfgBase', addrs4Eq := hE4', routes4Eq := hR4', routes6Eq := hR6'
        runs := hRuns', inv := hInv', v6_entries := hV6', kept := hKept', now_eq := hNow', aged := hAged },
      hAt, ipEvolved_onTime_of_runs at0.runsInit (fun k r hm _ => at0.inv.sound k r hm)
        hRunInit' hInv'.heldNone (fun f hf => by rw [← hMtu']; exact hInv'.owedWire f hf) hAt⟩
  · have hNt : s'.host.now.val = t := hMove.resolve_left hAged
    obtain ⟨k4, k6, qa, hAgeStep, hInvQa, hShape⟩ := hInv'.age_step s'.host.now.val hInv'.agedLe (le_refl _)
    let evA : IpEvolvedEv := .normal (.age s'.host.now.val k4 k6)
    have hHostCfg' : st'.hostConfig c₀ = hostOf c' e4' e6' st'.groups4 st'.groups6 := by
      unfold IpEvolvedState.hostConfig IpEvolvedState.hosts; rw [hE4']
      exact hostsOfConfig_now hCfgBase' hInv'.six (hInv'.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 hCfgBase'))) hInv'.loopback hInv'.timeout4
    have hRunsA : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
        (l ++ (es ++ [evA])) { st' with q := qa } := by
      rw [← List.append_assoc]
      exact .snoc hRuns' ⟨id, qa, (Whole.hostStep_iff (by intro hr; cases hr)).2 (by
        change Whole.Step (st'.hostConfig c₀) ipChoices st'.q (.age s'.host.now.val k4 k6) qa
        rw [hHostCfg']; exact hAgeStep), rfl⟩
    have hRunInitA : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ (es ++ [evA])) { st' with q := qa } :=
      runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hRunsA
    have hAtA : (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).At t (es ++ [evA]) := by
      intro x hx tx htx
      rcases List.mem_append.mp hx with hx | hx
      · exact hAt x hx tx htx
      · simp only [List.mem_singleton] at hx; subst hx
        change some s'.host.now.val = some tx at htx; injection htx with htx; omega
    have hKeptA : Kept (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading (l ++ (es ++ [evA])) h' := by
      rw [← List.append_assoc]
      have hB : ipEvolvedBelow c₀ evA = [] := rfl
      have hA : ipEvolvedAbove c₀ evA = [] := rfl
      have hU : ipEvolvedUp c₀ evA = [] := rfl
      have hD : ipEvolvedDown c₀ evA = [] := rfl
      exact ⟨⟨_, by simpa only [List.append_assoc] using hRunInitA⟩,
        by simpa [ipEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append, hB] using hKept'.below,
        by simpa [ipEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append, hA] using hKept'.above,
        by simpa [Machines.Rfc.madeUp, ipEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append, hU] using hKept'.up,
        by simpa [Machines.Rfc.madeDown, ipEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append, hD] using hKept'.down⟩
    refine ⟨es ++ [evA], { st' with q := qa },
      { cfgBase := hCfgBase', addrs4Eq := hE4', routes4Eq := hR4', routes6Eq := hR6'
        runs := hRunsA, inv := hInvQa, v6_entries := by rw [hShape]; exact hV6', kept := hKeptA
        now_eq := by
          rw [← List.append_assoc, IpLayerTop.latest_append, ← hNow',
            latest_singleton_some _ _ s'.host.now.val rfl, Nat.max_self]
        aged := by rw [hShape] },
      hAtA, ipEvolved_onTime_of_runs at0.runsInit (fun k r hm _ => at0.inv.sound k r hm)
        hRunInitA hInvQa.heldNone (fun f hf => by rw [← hMtu']; exact hInvQa.owedWire f hf) hAtA⟩

/-- Two runs of one log read the same host. -/
theorem ipEvolvedRuns_hostConfig_det
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {l : List IpEvolvedEv} {s1 s2 : IpEvolvedState}
    (h1 : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ l s1) (h2 : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ l s2) :
    s1.hostConfig c₀ = s2.hostConfig c₀ := by
  have same := ipEvolvedRuns_det_all h1 h2
  obtain ⟨_, p4, p6, pt⟩ := ipEvolvedRuns_settings h1
  obtain ⟨_, r4, r6, rt⟩ := ipEvolvedRuns_settings h2
  simp [IpEvolvedState.hostConfig, IpEvolvedState.hosts, hostsOfConfig, Whole.Hosts.now,
    pt.trans rt.symm, p4.trans r4.symm, p6.trans r6.symm, same.1, same.2.1, same.2.2.2.2.2.2.1,
    same.2.2.2.2.2.2.2.1, same.2.2.2.2.2.2.2.2.1, same.2.2.2.2.2.2.2.2.2]

/-- Control-only witness on `ipEvolvedRfc`: since `IpEvolvedRuns` is deterministic,
proving `Whole.controlOnly (hostOf c e4 e6 g4 g6) [] b` at the current state proves
`(ipEvolvedRfc ...).controlOnly l b`. -/
theorem controlOnly_of_evolvedAt
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {st : IpEvolvedState}
    (atSt : IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    {b : Whole.Below} (hCtrl : Whole.controlOnly (hostOf c e4 e6 st.groups4 st.groups6) [] b) :
    (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).controlOnly l b := by
  intro st' hRun'
  rw [ipEvolvedRuns_hostConfig_det hRun' atSt.runsInit, atSt.hostConfig_eq]; exact hCtrl

/-- Lift a `Whole.Step` run over non-reconfiguring events into `IpEvolvedStep` via `.normal`. -/
theorem runs_normal_of_whole
    {c₀ : Config} {g4 : List U32} {g6 : List U128}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {st : IpEvolvedState} {q' : Whole.State} {evs : List Whole.Ev}
    (hHostCfg : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (hNr : ∀ ev ∈ evs, ¬ ev.Reconfig) (hNs : ∀ ev ∈ evs, ¬ ev.SetsHost)
    (hRuns : Machines.Rfc.Runs (· = st.q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) evs q') :
    Machines.Rfc.Runs (· = st) (IpEvolvedStep c₀) (evs.map .normal) { st with q := q' } := by
  induction hRuns with
  | nil h0 => subst h0; exact .nil rfl
  | snoc hpre hstep ih =>
    rename_i es q1 q2 e
    have hnr_pre : ∀ ev ∈ es, ¬ ev.Reconfig := fun ev hm => hNr ev (List.mem_append_left _ hm)
    have hns_pre : ∀ ev ∈ es, ¬ ev.SetsHost := fun ev hm => hNs ev (List.mem_append_left _ hm)
    have hnr_e : ¬ e.Reconfig := hNr e (List.mem_append_right _ (List.mem_singleton_self _))
    rw [List.map_append, List.map_singleton]
    refine .snoc (ih hnr_pre hns_pre) ⟨(hNs e (List.mem_append_right _ (List.mem_singleton_self _))), q2, (Whole.hostStep_iff hnr_e).2 ?_, rfl⟩
    have hhc : ({ st with q := q1 } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 g4 g6 := by
      have h6 : q1.six = st.q.six ∧ (st.hosts c₀).now q1 = (st.hosts c₀).now st.q := by
        clear hNr hNs ih hstep hnr_e hnr_pre
        induction hpre with
        | nil h0 => subst h0; exact ⟨rfl, rfl⟩
        | @snoc _ _ _ e' _ hst' ih' =>
          obtain ⟨six, now⟩ := ih' (fun ev hm => hns_pre ev (List.mem_append_left _ hm))
          exact ⟨(Whole.step_six hst').trans six, (Whole.step_now hst'
            (hns_pre e' (List.mem_append_right _ (List.mem_singleton_self _)))).trans now⟩
      have same : ({ st with q := q1 } : IpEvolvedState).hosts c₀ = st.hosts c₀ := by
        simp only [IpEvolvedState.hosts, h6.1]
      rw [IpEvolvedState.hostConfig, same, h6.2]; exact hHostCfg
    change Whole.Step ({ st with q := q1 }.hostConfig c₀) ipChoices q1 e q2
    rw [hhc]; exact hstep

end EvolvedArrivalHelpers

section EvolvedInvHelpers

variable {R MB : Usize}

/-- `hostOf` with static-selected `gateway6` equals `hostConfigWithStatic`. -/
theorem hostConfigWithStatic_v6_eq
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (sg6 : Option U128) (hnz : ∀ gw, sg6 = some gw → gw ≠ 0#u128) :
    hostOf { c with gateway6 := sg6.getD c.gateway6 } e4 e6 g4 g6 =
      hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6 := by
  cases sg6 with
  | none => rfl
  | some gw =>
    have hne : gw ≠ 0#u128 := hnz gw rfl
    simp [hostOf, RfcFormIpReading.ipHostOf, hostConfigWithStatic, hne]

/-- `hostOf` with static-selected `gateway4` equals `hostConfigWithStatic`. -/
theorem hostConfigWithStatic_v4_eq
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (sg4 : Option U32) (hnz : ∀ gw, sg4 = some gw → gw ≠ 0#u32) :
    hostOf { c with gateway4 := sg4.getD c.gateway4 } e4 e6 g4 g6 =
      hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none := by
  cases sg4 with
  | none => rfl
  | some gw =>
    have hne : gw ≠ 0#u32 := hnz gw rfl
    simp [hostOf, RfcFormIpReading.ipHostOf, hostConfigWithStatic, hne]

/-- Build an `IpEvolvedInv` from a `HostSameCore` update (`icmp`, `limit` only). -/
theorem ipEvolvedInv_of_hostSameCore
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q q' : Whole.State}
    (h : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (h' : Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
      (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
      (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
      (Array PathMtu4 61#usize) (Array Pmtu6 61#usize))
    (hcore : HostSameCore s.host h')
    (hr4 : h'.routes4 = s.host.routes4) (hr6 : h'.routes6 = s.host.routes6)
    (hl6u : h'.last6_until = s.host.last6_until)
    (hq_rest : q' = { q with owed := q'.owed, errors6 := q'.errors6 })
    (howes' : Owes (StackEffect.Tx.ipMem R MB) h'.icmp q'.owed)
    (hcnt' : h'.icmp.count = s.host.icmp.count)
    (hsz' : h'.icmp.size = s.host.icmp.size)
    (howedWire' : ∀ f ∈ q'.owed, f.bytes.length ≤ c.mtu.val ∧ f.tos = 0)
    (hlim' : LimitInv h'.limit q'.errors6)
    (hlimNow' : h'.limit.last.val ≤ h'.now.val) :
    IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q' := by
  have hnow := hcore.now; have hcfg := hcore.config
  have hv4 := hcore.v4; have hv4l := hcore.v4_len
  have hv6 := hcore.v6; have hv6l := hcore.v6_len
  have hg4 := hcore.groups4; have hg4l := hcore.groups4_len
  have hg6 := hcore.groups6; have hg6l := hcore.groups6_len
  have hr4l := hcore.routes4_len; have hr6l := hcore.routes6_len
  have hl4 := hcore.last4; have hl6 := hcore.last6
  have hlm := hcore.link_mtu6_acquiring4.1; have hpm := hcore.payload_max
  have hlim4 := hcore.limit4; have hpm4 := hcore.pmtu4; have hpm6 := hcore.pmtu6
  have hpe := hcore.path_mtu_entries; have hhp4 := hcore.has_pmtu4; have hhp6 := hcore.has_pmtu6
  have hid := hcore.ident4; have hidw := hcore.ident4_wake
  have hacq := hcore.link_mtu6_acquiring4.2; have hsix := hcore.six
  have hred := hostSameCore_redirOf hcore
  have hredS := hcore.redirect4_set; have hredG := hcore.redirect4_gw
  have hqLm6 : q'.linkMtu6 = q.linkMtu6 := by rw [hq_rest]
  have hqReasm : q'.reasm = q.reasm := by rw [hq_rest]
  have hqPaths : q'.paths = q.paths := by rw [hq_rest]
  have hqSent4 : q'.sent4 = q.sent4 := by rw [hq_rest]
  have hqHeld : q'.held = q.held := by rw [hq_rest]
  have hqAged : q'.aged = q.aged := by rw [hq_rest]
  have hqSlots : q'.slots = q.slots := by rw [hq_rest]
  have hqRing : q'.ring = q.ring := by rw [hq_rest]
  have hqData4 : q'.reassembly_data4 = q.reassembly_data4 := by rw [hq_rest]
  have hqPmtu6Slots : q'.pmtu6Slots = q.pmtu6Slots := by rw [hq_rest]
  have hqPmtu4 : q'.pmtu4 = q.pmtu4 := by rw [hq_rest]
  have hqAcq4 : q'.acquiring4 = q.acquiring4 := by rw [hq_rest]
  have hqSix : q'.six = q.six := by rw [hq_rest]
  have hpmax' : PayloadMax c e4 e6 g4 g6 { s with host := h' } q' :=
    { payload4 := by show h'.payload_max.1.val = _; rw [hpm]; exact h.pmax.payload4
      payload6 := by
        show h'.payload_max.2.val = _
        rw [hpm, show (q'.cfg6 (hostOf c e4 e6 g4 g6)) = (q.cfg6 (hostOf c e4 e6 g4 g6)) from by
          simp only [Whole.State.cfg6, hqLm6, hqPmtu6Slots]]
        exact h.pmax.payload6
      mtu6_eq := by
        have hm := h.pmax.mtu6_eq
        simp only [Whole.State.cfg6, HostConfig.withLinkMtu6, hqLm6] at hm ⊢
        simpa only [IpLayerPmtu.hostMtu6, hlm, hcfg] using hm
      mtu6_floor := by
        simp only [Whole.State.cfg6, HostConfig.withLinkMtu6, hqLm6]; exact h.pmax.mtu6_floor
      mtu6_le := by
        simp only [Whole.State.cfg6, HostConfig.withLinkMtu6, hqLm6]; exact h.pmax.mtu6_le }
  exact { h with
    cfgEq := hcfg.trans h.cfgEq
    loopback := by rw [hq_rest]; exact h.loopback
    gateway4 := by rw [hq_rest]; exact h.gateway4
    timeout4 := by rw [hq_rest]; exact h.timeout4
    pmax := hpmax'
    addr4 := by simpa only [hv4, hv4l] using h.addr4
    addr6 := by simpa only [hv6, hv6l] using h.addr6
    groups4Len := by rw [hg4l]; exact h.groups4Len
    groups4Take := by rw [hg4, hg4l]; exact h.groups4Take
    groups6Len := by rw [hg6l]; exact h.groups6Len
    groups6Take := by rw [hg6, hg6l]; exact h.groups6Take
    last4 := by simpa only [hl4, hredS] using h.last4
    last4Redir := by simpa only [hl4, hredS] using h.last4Redir
    redirGateway := by simpa only [hredS, hredG] using h.redirGateway
    routeCache := ⟨by simpa only [hl4] using h.routeCache.last4_empty,
      by simpa only [hl6, hl6u, hnow] using h.routeCache.last6_valid⟩
    reasm := by rw [hqReasm]; exact h.reasm
    owed := howes'
    icmpCountHalf := by rw [hcnt']; exact h.icmpCountHalf
    icmpSizeMtu := by rw [hsz']; exact h.icmpSizeMtu
    icmpSizeMax := by rw [hsz']; exact h.icmpSizeMax
    owedWire := howedWire', limit := hlim'
    limit4 := by rw [hlim4]; exact h.limit4
    limitLeNow := hlimNow', nowBelowMax := by rw [hnow]; exact h.nowBelowMax
    paths := by rw [hqPaths, hred]; exact h.paths
    ident4Valid := by rw [hid]; exact h.ident4Valid
    ident4Clock := by rw [hid, hnow]; exact h.ident4Clock
    ident4Deadline := by rw [hidw, hnow]; exact h.ident4Deadline
    sent4Ids := by rw [hqSent4, hid, hnow]; exact h.sent4Ids
    heldNone := by rw [hqHeld]; exact h.heldNone
    routes4Len := by rw [hr4l]; exact h.routes4Len
    routes4Take := by show h'.routes4.val.take h'.routes4_len.val = r4; rw [hr4, hr4l]; exact h.routes4Take
    routes6Len := by rw [hr6l]; exact h.routes6Len
    routes6Take := by show h'.routes6.val.take h'.routes6_len.val = r6; rw [hr6, hr6l]; exact h.routes6Take
    agedLe := by rw [hqAged, hnow]; exact h.agedLe
    slotsFrozen := by rw [hqSlots]; exact h.slotsFrozen
    ringFrozen := by rw [hqRing, hcnt']; exact h.ringFrozen
    reassemblyData4 := by rw [hqData4]; exact h.reassemblyData4
    sound := by rw [hqReasm]; exact h.sound
    v4Live := by rw [hqReasm]; exact h.v4Live
    pmtu := by
      obtain ⟨es, vw, hcnt, hpth, hok⟩ := h.pmtu
      refine ⟨es, ⟨by rw [hpm6]; exact vw.read, by rw [hpe]; exact vw.fits,
        by rw [hhp6, hpe]; exact vw.empty⟩, by rw [hqPmtu6Slots, hpe]; exact hcnt,
        by rw [hqPaths, hqAged, hqPmtu6Slots, hcfg]; exact hpth, by rw [hqPmtu6Slots]; exact hok⟩
    pmtu4 := by
      obtain ⟨es, vw, hca, hfl, htm⟩ := h.pmtu4
      refine ⟨es, ⟨by rw [hpm4]; exact vw.read, by rw [hpe]; exact vw.fits,
        by rw [hhp4, hpe]; exact vw.enabled, by rw [hhp4, hpe]; exact vw.empty⟩,
        by rw [hqPmtu4, hqAged, hpe, hcfg]; exact hca, by rw [hcfg]; exact hfl,
        by rw [hqPmtu4, hqAged, hpe, hcfg]; exact htm⟩
    acquiring4 := by rw [hqAcq4, hacq]; exact h.acquiring4
    sixLen := by rw [hsix]; exact h.sixLen
    six := by rw [hqSix]; change ConfiguredSix h'.six e6 c.gateway6 (min 4 h'.address_limits.2.val) q.six; rw [hsix, hcore.address_limits]; exact h.six
    sixValid := by rw [hsix]; exact h.sixValid }

theorem IpEvolvedInv.reasm_merged
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q) :
    ∃ mCfg : HostConfig,
      (∀ k, FictionetSpec.Ip.Host.timeout mCfg k =
        FictionetSpec.Ip.Host.timeout (hostOf c e4 e6 g4 g6) k) ∧
      (∀ a, destined4 (hostOf c e4 e6 g4 g6) a = true → destined4 mCfg a = true) ∧
      ReasmInv (StackEffect.Tx.ipMem R MB) mCfg s.reasm q.reasm := by
  obtain ⟨rCfg, hR⟩ := hinv.reasm
  let mCfg := mergeReasmCfg rCfg (hostOf c e4 e6 g4 g6)
  refine ⟨mCfg, mergeReasmCfg_timeout rCfg _, destined4_mergeReasmCfg_right rCfg _, ?_⟩
  exact reasmInv_weaken_cfg
    (destined4_mergeReasmCfg_left rCfg _) hR

/-- Native `Host.set_now` on `IpEvolvedInv` at any call time: the clock becomes the later of
itself and the call's time, expired cache entries are dropped (preserving `IpConfiguredRouteCache`),
and all other fields are left untouched. `last6` stays fresh when the clock was not ahead of the call
or was fresh before. -/
theorem IpEvolvedInv.with_set_now_later
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (now : U64) :
    ∃ h',
      Host.set_now (StackEffect.Tx.ipMem R MB) s.host now = ok h' ∧
      h'.now.val = max (callNow now).val s.host.now.val ∧ h'.limit = s.host.limit ∧
      (s.host.now.val ≤ (callNow now).val ∨ Last6Fresh r6 s → Last6Fresh r6 { s with host := h' }) ∧
      IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q := by
  have hct : fictionet_core.layer.call_time now = ok (callNow now) := call_time_eq now
  obtain ⟨moved, pick⟩ : ∃ moved : U64,
      (if callNow now > s.host.now then (ok (callNow now) : Result U64) else ok s.host.now) = ok moved := by
    split_ifs <;> exact ⟨_, rfl⟩
  have hmv : moved.val = max s.host.now.val (callNow now).val := IpLayerHost.later_clock_val pick
  have hle : s.host.now.val ≤ moved.val := by rw [hmv]; exact Nat.le_max_left _ _
  have hlt : moved.val < U64.max := by
    rw [hmv, callNow_val]; have := hinv.nowBelowMax; omega
  let p4 := if now >= s.host.last4_until then (0#u32, none) else s.host.last4
  let u4 := if now >= s.host.last4_until then core.num.U64.MAX else s.host.last4_until
  let p6 := if now >= s.host.last6_until then (0#u128, 0#u128, none) else s.host.last6
  let u6 := if now >= s.host.last6_until then core.num.U64.MAX else s.host.last6_until
  let h' : Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
      (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
      (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
      (Array PathMtu4 61#usize) (Array Pmtu6 61#usize) :=
    { s.host with last4 := p4, last6 := p6, now := moved, last4_until := u4, last6_until := u6 }
  have hrun : Host.set_now (StackEffect.Tx.ipMem R MB) s.host now = ok h' := by
    unfold Host.set_now; rw [hct, bind_ok, pick, bind_ok]
    by_cases h4 : now >= s.host.last4_until <;> by_cases h6 : now >= s.host.last6_until <;>
      simp [h4, h6, h', p4, u4, p6, u6]
  have hinvNow := hinv.with_now hle hlt
  have hrc' : IpConfiguredRouteCache c e6 r4 r6 { s with host := h' } := by
    refine ⟨fun hr => ?_, fun src dst nh h6 => ?_⟩
    · dsimp only [h', p4]; split_ifs
      · rfl
      · exact hinv.routeCache.last4_empty hr
    · dsimp only [h', p6, u6] at h6 ⊢
      split_ifs at h6 with hexp
      · cases h6
      · obtain ⟨hsrc, t₀, ht₀, hhop, hlim⟩ := hinv.routeCache.last6_valid src dst nh h6
        exact ⟨hsrc, t₀, le_trans ht₀ hle, hhop, by simp only [hexp, ↓reduceIte]; exact hlim⟩
  have hfresh : s.host.now.val ≤ (callNow now).val ∨ Last6Fresh r6 s →
      Last6Fresh r6 { s with host := h' } := by
    intro hcase hr6 hne
    dsimp only [h', p6, u6] at hne ⊢
    by_cases hexp : now >= s.host.last6_until
    · simp only [hexp, ↓reduceIte] at hne; exact absurd rfl hne
    · simp only [hexp, ↓reduceIte] at hne ⊢
      have hlt_n : now.val < s.host.last6_until.val := by scalar_tac
      have hcn_le : (callNow now).val ≤ now.val := by rw [callNow_val]; omega
      rcases hcase with hcl | hold
      · rw [hmv]; omega
      · have := hold hr6 hne
        rw [hmv]; omega
  refine ⟨h', hrun, by rw [show h'.now = moved from rfl, hmv, Nat.max_comm], rfl, hfresh, { hinvNow with
    pmax := hinv.pmax.frame rfl rfl rfl
    last4 := fun d nh h => by
      dsimp only [h', p4] at h
      split_ifs at h with h4
      · cases h
      · exact hinv.last4 d nh h
    last4Redir := fun hr => by
      dsimp only [h', p4]
      split_ifs
      · rfl
      · exact hinv.last4Redir hr
    routeCache := hrc' }⟩

/-- `Host.set_now` at a call time not behind the clock: the clock becomes the call's time. -/
theorem IpEvolvedInv.with_set_now
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (now : U64)
    (hle : s.host.now.val ≤ (callNow now).val) :
    ∃ h',
      Host.set_now (StackEffect.Tx.ipMem R MB) s.host now = ok h' ∧
      h'.now = callNow now ∧ h'.limit = s.host.limit ∧
      Last6Fresh r6 { s with host := h' } ∧
      IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q := by
  obtain ⟨h', hrun, hnow, hlim, hfresh, hinv'⟩ := hinv.with_set_now_later now
  exact ⟨h', hrun, UScalar.eq_of_val_eq (by rw [hnow]; omega), hlim, hfresh (Or.inl hle), hinv'⟩

theorem IpEvolvedInv.with_limit4
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (lim4 : icmp.Limit) (hlim4 : lim4.tokens.val ≤ 10) :
    IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := { s.host with limit4 := lim4 } } q :=
  { hinv with pmax := hinv.pmax.frame rfl rfl rfl
              routeCache := ⟨hinv.routeCache.last4_empty, hinv.routeCache.last6_valid⟩
              limit4 := hlim4 }

theorem IpEvolvedInv.with_owed_sub
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    {ic' : icmp.Icmp (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
      (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
      (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
      (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)}
    {fs' : List StackBoundary.Frame}
    (howes : Owes (StackEffect.Tx.ipMem R MB) ic' fs')
    (hcnt : ic'.count = s.host.icmp.count) (hsz : ic'.size = s.host.icmp.size)
    (hsub : ∀ f ∈ fs', f ∈ q.owed) :
    IpEvolvedInv c e4 e6 r4 r6 g4 g6
      { s with host := { s.host with icmp := ic' } } { q with owed := fs' } :=
  { hinv with
    pmax := hinv.pmax.frame rfl rfl rfl
    routeCache := ⟨hinv.routeCache.last4_empty, hinv.routeCache.last6_valid⟩
    owed := howes
    icmpCountHalf := by rw [hcnt]; exact hinv.icmpCountHalf
    icmpSizeMtu := by rw [hsz]; exact hinv.icmpSizeMtu
    icmpSizeMax := by rw [hsz]; exact hinv.icmpSizeMax
    owedWire := fun f hf => hinv.owedWire f (hsub f hf)
    ringFrozen := by show q.ring = ic'.count.val; rw [hcnt]; exact hinv.ringFrozen }

theorem IpEvolvedInv.with_owed_push
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    {ic' : icmp.Icmp (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
      (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
      (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
      (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)}
    {f : StackBoundary.Frame}
    (howes : Owes (StackEffect.Tx.ipMem R MB) ic' (q.owed ++ [f]))
    (hcnt : ic'.count = s.host.icmp.count) (hsz : ic'.size = s.host.icmp.size)
    (hwire : f.bytes.length ≤ c.mtu.val ∧ f.tos = 0) :
    IpEvolvedInv c e4 e6 r4 r6 g4 g6
      { s with host := { s.host with icmp := ic' } } { q with owed := q.owed ++ [f] } :=
  { hinv with
    pmax := hinv.pmax.frame rfl rfl rfl
    routeCache := ⟨hinv.routeCache.last4_empty, hinv.routeCache.last6_valid⟩
    owed := howes
    icmpCountHalf := by rw [hcnt]; exact hinv.icmpCountHalf
    icmpSizeMtu := by rw [hsz]; exact hinv.icmpSizeMtu
    icmpSizeMax := by rw [hsz]; exact hinv.icmpSizeMax
    owedWire := fun g hg => by
      rcases List.mem_append.mp hg with hg | hg
      · exact hinv.owedWire g hg
      · rw [List.mem_singleton.mp hg]; exact hwire
    ringFrozen := by show q.ring = ic'.count.val; rw [hcnt]; exact hinv.ringFrozen }

end EvolvedInvHelpers


#print axioms ipEvolvedRfc_clock_eq
#print axioms IpEvolvedAt.snoc_routed
#print axioms kept_evolved_append
#print axioms close_evolved_at_clock
#print axioms controlOnly_of_evolvedAt
#print axioms runs_normal_of_whole
#print axioms hostConfigWithStatic_v6_eq
#print axioms hostConfigWithStatic_v4_eq
#print axioms ipEvolvedInv_of_hostSameCore
#print axioms IpEvolvedInv.reasm_merged
#print axioms IpEvolvedInv.with_set_now_later
#print axioms IpEvolvedInv.with_set_now
#print axioms IpEvolvedInv.with_limit4
#print axioms IpEvolvedInv.with_owed_sub
#print axioms IpEvolvedInv.with_owed_push

end StackGlue.Poll

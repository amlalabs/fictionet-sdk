import StackProofs.Top.Glue.PollNativeRoutedStepSettings
import StackProofs.Top.Glue.PollNativeRoutedLiftExpire
import StackProofs.Top.Glue.PollNativeRoutedLiftHeader
import StackProofs.Top.Glue.PollEntryIpNativePrepareStages

/-! Native `Ip.prepare` stages 1–7 (`want_wake`, conditional `set_now`,
`ident4_wake`, `path_mtu_clock`, `settle_owed`, `Ip.expire`, and front/retry
dispatch) over `IpNativeRoutedAt` across the full `68..65535` device MTU range
under ONLY `r4 = [] ∨ NoStaleRoute4` (ZERO `Routes4NoBcastTie`, ZERO `redirGw4`,
ZERO `noRedir4`, preserving `ConfiguredPaths` and `IpNativeStaticRoutes6Clean`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open IpLayerFrontFitting IpLayerExpire IpLayerPmtu
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedLiftPrepareStages

variable {R MB : Usize}

theorem ipNativeRouted_runs_append
    {c₀ : Config}
    {initial : IpEvolvedState → Prop}
    {l es : List IpNativeRoutedEv} {st st' : IpEvolvedState}
    (h1 : Machines.Rfc.Runs initial (IpNativeRoutedStep c₀) l st)
    (h2 : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es st') :
    Machines.Rfc.Runs initial (IpNativeRoutedStep c₀) (l ++ es) st' :=
  runs_trans h1 h2

/-- Embed normal host events in the routed history. -/
theorem runs_native_normal_to_routed
    {c₀ : Config} {g4 : List U32} {g6 : List U128}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {st : IpEvolvedState} {es : List Whole.Ev} {q' : Whole.State}
    (hHost : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (hRuns : Machines.Rfc.Runs (· = st.q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) es q')
    (hNr : ∀ e ∈ es, ¬ e.Reconfig) (hNs : ∀ e ∈ es, ¬ e.SetsHost)
    (other : ∀ e ∈ es, endsReasm4 e = false) :
    Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) (es.map (fun e => .evolved (.normal e))) { st with q := q' } := by
  induction hRuns with
  | nil hi => subst hi; exact .nil rfl
  | @snoc pre q0 q1 e hpre hs ih =>
    have hnr_pre : ∀ x ∈ pre, ¬ x.Reconfig := fun x hx => hNr x (List.mem_append_left _ hx)
    have hnr_e : ¬ e.Reconfig := hNr e (List.mem_append_right _ (by simp))
    have hns_pre : ∀ x ∈ pre, ¬ x.SetsHost := fun x hx => hNs x (List.mem_append_left _ hx)
    have hnow : (st.hosts c₀).now q0 = (st.hosts c₀).now st.q := by
      clear ih hs hnr_e hNr hNs hnr_pre other
      induction hpre with
      | nil hi => subst hi; rfl
      | snoc _ hs0 ih0 =>
        exact (Whole.step_now hs0 (hns_pre _ (by simp))).trans
          (ih0 fun x hx => hns_pre x (List.mem_append_left _ hx))
    have hHost0 : ({ st with q := q0 } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 g4 g6 := by
      exact hnow.trans hHost
    rw [List.map_append, List.map_singleton]
    exact (ih hnr_pre hns_pre fun x hx => other x (List.mem_append_left _ hx)).snoc ⟨(IpEvolvedStep.normal (hNs e (List.mem_append_right _ (List.mem_singleton_self _))) q1 hnr_e (by
      change Whole.Step (({ st with q := q0 } : IpEvolvedState).hostConfig c₀) ipChoices q0 e q1
      rw [hHost0]; exact hs)), IpEvolvedEv.noEnd4 (other e (List.mem_append_right _ (by simp)))⟩

/-- Restore the original route table across consecutive native owed drops. -/
theorem runs_outTooBig_restore_routes_ps {cfg : HostConfig} {ch : Choices}
    {q0 q1 : Whole.State} {evs : List Whole.Ev} {rs : List RouteEntry}
    (hrun : Machines.Rfc.Runs (· = q0) (Whole.Step cfg ch) evs q1)
    (hevs : ∀ ev ∈ evs, ∃ t f, ev = .outTooBig t f) :
    Machines.Rfc.Runs (· = { q0 with paths := { q0.paths with routes := rs } })
      (Whole.Step cfg ch) evs { q1 with paths := { q1.paths with routes := rs } } := by
  induction hrun with
  | nil h => subst h; exact .nil rfl
  | snoc hpre hstep ih =>
    rename_i es qa qb e
    obtain ⟨t, f, rfl⟩ := hevs e (List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨rest, hf⟩ := step_out_too_big_facts hstep
    have hstep' : Whole.Step cfg ch { qa with paths := { qa.paths with routes := rs } }
        (.outTooBig t f) { qb with paths := { qb.paths with routes := rs } } :=
      StepOutTooBigFacts.step {
        owed_head := hf.owed_head, is_ipv6 := hf.is_ipv6
        too_big := hf.too_big, state_eq := by rw [hf.state_eq] }
    exact .snoc (ih fun ev hm => hevs ev (List.mem_append_left _ hm)) hstep'

private theorem runs_nil_eq_ps {S E : Type} {init : S → Prop} {step : S → E → S → Prop} {s : S}
    (h : Machines.Rfc.Runs init step [] s) : init s := by
  generalize hl : ([] : List E) = l at h
  cases h with
  | nil hi => exact hi
  | snoc _ _ => exact absurd hl.symm (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))

/-- Postcondition of `Ip.prepare` stages 1–7 on `IpNativeRoutedAt` before closing
`aged` / `now_eq`. -/
structure RoutedPrepareStagesPostFor
    (c₀ : Config) (g4 : List U32) (g6 : List U128)
    (initial : IpEvolvedState → Prop)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (s : StackDriven.IpState R MB) (l : List IpNativeRoutedEv) (st : IpEvolvedState) (now : U64)
    (o : Option (layer.Header (Frame U32))) (s3 : StackDriven.IpState R MB)
    (st1 st2 : IpEvolvedState) (E : List IpNativeRoutedEv) : Prop where
  prep_ok : (ipTakes R MB).LayerInst.prepare s now = ok (o, s3)
  runs_E : Machines.Rfc.Runs initial (IpNativeRoutedStep c₀) (l ++ E) st2
  sil_E : ∀ e ∈ E, ipNativeRoutedBelow c₀ e = [] ∧ ipNativeRoutedAbove c₀ e = [] ∧
    ipNativeRoutedUp c₀ e = [] ∧ ipNativeRoutedDown c₀ e = [] ∧ ipNativeRoutedTime c₀ e = some (callNow now).val
  meta_eq : st2.gateway4 = st.gateway4 ∧ st2.addrs4 = st.addrs4 ∧ st2.routes4 = st.routes4 ∧
    st2.routes6 = st.routes6 ∧ st2.q.six = st.q.six ∧ st2.q.paths.routes = st.q.paths.routes
  same : st2.SameSettings st
  aged_nil : E = [] → st2.q.aged = st.q.aged
  hostConfig2 : st2.hostConfig c₀ = hostOf c e4 e6 g4 g6
  inv3 : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s3 st2.q
  inv6_2 : ReasmV6Inv (hostOf c e4 e6 g4 g6) st2.q.reasm
  redir_eq : redirOf s3.host = redirOf s.host
  now_or : s3.host.now = s.host.now ∨ s3.host.now = callNow now
  moves_now : E ≠ [] → s3.host.now = callNow now
  not_due : ∀ kr ∈ st2.q.reasm, (callNow now).val < kr.2.deadline
  o_nil_if_owed_nil : st2.q.owed = [] → o = none
  owed_of_left : LeftOwed (ipMem R MB) s.host (callNow now) → st1.q.owed ≠ []
  some_of_owed : s.deferred_at = core.num.U64.MAX → s.retry = none → st2.q.owed ≠ [] → o.isSome
  owed_extra : ∃ extra, st2.q.owed = st1.q.owed ++ extra ∧ ∀ f ∈ extra, f.bytes.length ≤ 1280
  head_fit : ∀ f rest, st1.q.owed = f :: rest →
    ∃ (q1 : icmp.Icmp (IpArena R MB) (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
        (Std.Array routes.Route4 8#usize) (Std.Array routes.Route6 8#usize)
        (Std.Array reasm.Slot 4#usize) (Std.Array U8 R) (Std.Array icmp.Message 4#usize)
        (Std.Array U8 MB) (Std.Array PathMtu4 61#usize) (Std.Array Pmtu6 61#usize))
      (entries active : Slice Pmtu6),
      Owes (ipMem R MB) q1 (f :: rest) ∧
      (ipMem R MB).coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref s3.host.pmtu6 = ok entries ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6)
        entries { «end» := owedCount s3.host } = ok active ∧
      IpHeadFitsAt (ipMem R MB) q1 active s3.host.payload_max.2 (callNow now) s3.host.config.path_mtu_expiry_ms.2 ∧
      (callNow now = s3.host.now ∨ active.length = 0)
  /-- Each end of an IPv6 reassembly has its reason, or its route. -/
  explained : IpNativeStaticRoutes6Clean r6 st.q.paths → TimerRun c₀ st E st2

abbrev RoutedPrepareStagesPost
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (s : StackDriven.IpState R MB) (l : List IpNativeRoutedEv) (st : IpEvolvedState) (now : U64)
    (o : Option (layer.Header (Frame U32))) (s3 : StackDriven.IpState R MB)
    (st1 st2 : IpEvolvedState) (E : List IpNativeRoutedEv) : Prop :=
  RoutedPrepareStagesPostFor c₀ st.groups4 st.groups6 (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor)
    c e4 e6 r4 r6 s l st now o s3 st1 st2 E

/-- Stages 1–7 of `Ip.prepare` over `IpNativeRoutedAt` under ONLY
`r4 = [] ∨ NoStaleRoute4` across the full `68..65535` device MTU range. -/
theorem ipNativeRouted_prepare_stages_from
    {c₀ : Config} {g4 : List U32} {g6 : List U128}
    {initial : IpEvolvedState → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {st : IpEvolvedState}
    (now : U64)
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s st.q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) st.q.reasm)
    (hHost : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (hCfg : c = { st.settings c₀ with gateway4 := st.gateway4, gateway6 := c.gateway6 })
    (hAddr : st.addrs4 = e4) (hR4 : st.routes4 = r4) (hR6 : st.routes6 = r6)
    (hSpec : IpLayerRuns.SpecInv st.q)
    (runs : Machines.Rfc.Runs initial (IpNativeRoutedStep c₀) l st)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    (hClk : s.host.now.val ≤ callTime now) :
    ∃ o s3 st1 st2 E,
      RoutedPrepareStagesPostFor c₀ g4 g6 initial c e4 e6 r4 r6 s l st now o s3 st1 st2 E := by
  have hMtu : c.mtu = c₀.mtu := by rw [hCfg]
  have hnow_lt := hinv.nowBelowMax
  have hcall_eq : (callNow now).val = callTime now := callNow_val now
  have hn_le : (callNow now).val ≤ U64.max - 1 := by rw [hcall_eq]; unfold callTime; omega
  have hmin : min (callNow now).val (U64.max - 1) = (callNow now).val := Nat.min_eq_left hn_le
  have hcall_lt : (callNow now).val < U64.max := by omega
  have hmax64 : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  -- Stage 1: `want_wake`.
  obtain ⟨ww1, hwakePost⟩ := prepare_want_wake_spec s.host.want_wake (callNow now) s.host.now
  let h0 := { s.host with want_wake := ww1 }
  have hinv0 : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := h0 } st.q :=
    { hinv with
      pmax := hinv.pmax.frame rfl rfl rfl
      routeCache := ⟨hinv.routeCache.last4_empty, hinv.routeCache.last6_valid⟩ }
  -- Stage 2: conditional `Host.set_now`.
  obtain ⟨h0r, hset_step, h0r_ww, h0r_idw, h0r_icmp, h0r_pm6, h0r_pme, h0r_hp6, h0r_pmax, h0r_cfg,
      h0r_red, h0r_ge, h0r_or, hinv0r⟩ :
      ∃ h0r,
        (if (h0.routes4_len ||| h0.routes6_len) != 0#usize then Host.set_now (ipMem R MB) h0 (callNow now) else ok h0) = ok h0r ∧
        h0r.want_wake = ww1 ∧ h0r.ident4_wake = s.host.ident4_wake ∧ h0r.icmp = s.host.icmp ∧
        h0r.pmtu6 = s.host.pmtu6 ∧ h0r.path_mtu_entries = s.host.path_mtu_entries ∧
        h0r.has_pmtu6 = s.host.has_pmtu6 ∧ h0r.payload_max = s.host.payload_max ∧
        h0r.config = s.host.config ∧ redirOf h0r = redirOf s.host ∧
        s.host.now.val ≤ h0r.now.val ∧ (h0r.now = s.host.now ∨ h0r.now = callNow now) ∧
        IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := h0r } st.q := by
    by_cases hempty : r4 = [] ∧ r6 = []
    · have hor0 : (h0.routes4_len ||| h0.routes6_len) = 0#usize := hinv.toEvolvedCleared.routes_or_eq_zero_iff.mpr hempty
      exact ⟨h0, by simp [hor0], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, le_rfl, Or.inl rfl, hinv0⟩
    · have hor_ne : ((h0.routes4_len ||| h0.routes6_len) != 0#usize) = true := by
        simp only [bne_iff_ne, ne_eq]; intro h0z; exact hempty (hinv.toEvolvedCleared.routes_or_eq_zero_iff.mp h0z)
      obtain ⟨h0r, hset, hnow_r, _, _, hinv_r⟩ := hinv0.set_now_monotone now hClk
      have hset_raw := hset; rw [set_now_route_cache_eq] at hset
      have h0r_def := Result.ok_injective hset
      exact ⟨h0r, by rw [ite_eq_left hor_ne]; exact hset_raw,
        by rw [← h0r_def], by rw [← h0r_def], by rw [← h0r_def], by rw [← h0r_def],
        by rw [← h0r_def], by rw [← h0r_def], by rw [← h0r_def], by rw [← h0r_def],
        by rw [← h0r_def]; rfl, by rw [hnow_r, hcall_eq]; exact hClk, Or.inr hnow_r, hinv_r⟩
  have h0r_le : h0r.now.val ≤ (callNow now).val := h0r_or.elim (fun h1 => by rw [h1]; omega) (fun h1 => by rw [h1])
  -- Stage 3: `ident4_wake`.
  obtain ⟨h0p, _, idDue, idIdle⟩ := prepare_identification_clock (ipMem R MB) h0r (callNow now) hcall_lt
  let idWake := if identificationDue h0r (callNow now) then 0#u64 else h0r.ident4_wake
  have idPost : h0p = { h0r with now := h0p.now, ident4_wake := idWake } := by
    by_cases due : identificationDue h0r (callNow now)
    · obtain ⟨_, _, hs⟩ := idDue due; rw [hs, show idWake = 0#u64 from ite_eq_left due]
    · rw [idIdle due, show idWake = h0r.ident4_wake from ite_eq_right due]
  have idClockLe : h0r.now.val ≤ h0p.now.val := by
    by_cases due : identificationDue h0r (callNow now)
    · obtain ⟨_, t, hs⟩ := idDue due; rw [hs, t]; exact Nat.le_max_right _ _
    · rw [idIdle due]
  have h0p_or : h0p.now = s.host.now ∨ h0p.now = callNow now := by
    by_cases due : identificationDue h0r (callNow now)
    · obtain ⟨t, ht, hs⟩ := idDue due; right; rw [hs]; exact UScalar.eq_of_val_eq (by rw [ht]; omega)
    · rw [idIdle due]; exact h0r_or
  have h0p_le : h0p.now.val ≤ (callNow now).val := h0p_or.elim (fun h1 => by rw [h1]; omega) (fun h1 => by rw [h1])
  have hinv0p : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := h0p } st.q := by
    have hc := hinv0r.with_now idClockLe (by omega)
    rw [idPost]
    exact { hc with
      pmax := hc.pmax.frame rfl rfl rfl
      routeCache := ⟨hc.routeCache.last4_empty, hc.routeCache.last6_valid⟩
      ident4Deadline := by
        show idWake.val ≤ h0p.now.val + U64.max / 2
        dsimp only [idWake]; split_ifs
        · exact Nat.zero_le _
        · exact hc.ident4Deadline }
  -- Stage 4: `Host.path_mtu_clock` + silent `.evolved (.normal (.age ...))`.
  obtain ⟨h0c, st_a, es_age, hclk_run, hc_shape, hinvc, hrun_a, hsil_a, hqa_shape, hqa_aged,
      hc_pmtu6_now, hc_or, hc_ge, hage_now, hend_a⟩ :
      ∃ h0c st_a es_age,
        Host.path_mtu_clock (ipMem R MB) h0p (callNow now) = ok h0c ∧
        h0c = { h0r with now := h0c.now, ident4_wake := idWake } ∧
        IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := h0c } st_a.q ∧
        Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es_age st_a ∧
        (∀ e ∈ es_age, ipNativeRoutedBelow c₀ e = [] ∧ ipNativeRoutedAbove c₀ e = [] ∧
          ipNativeRoutedUp c₀ e = [] ∧ ipNativeRoutedDown c₀ e = [] ∧ ipNativeRoutedTime c₀ e = some (callNow now).val) ∧
        (st_a.gateway4 = st.gateway4 ∧ st_a.addrs4 = st.addrs4 ∧ st_a.routes4 = st.routes4 ∧
          st_a.routes6 = st.routes6 ∧
          st_a.q = { st.q with
            pmtu4 := st_a.q.pmtu4
            paths := { st.q.paths with paths := st_a.q.paths.paths }
            aged := st_a.q.aged }) ∧
        (h0c.has_pmtu6 = true → st_a.q.aged = max (callNow now).val h0c.now.val) ∧
        (h0c.has_pmtu6 = true → h0c.now = callNow now) ∧
        (h0c.now = s.host.now ∨ h0c.now = callNow now) ∧
        h0p.now.val ≤ h0c.now.val ∧ (es_age ≠ [] → h0c.now = callNow now) ∧
        (∀ e ∈ es_age, ∀ a, TimerEvent c₀ a e) := by
    by_cases learned : (h0p.has_pmtu4 || h0p.has_pmtu6) = true
    · obtain ⟨eff, hc, htickPost⟩ := host_tick_val (ipMem R MB) h0p (callNow now)
      have hhc := htickPost.host_eq; subst hc
      have heff_eq : eff = callNow now := UScalar.eq_of_val_eq (by rw [htickPost.eff_val, hmin]; omega)
      subst heff_eq
      have hinv_c := hinv0p.with_now h0p_le hcall_lt
      obtain ⟨k4, k6, qa, hStepA, hInvA, hqaEq⟩ :=
        hinv_c.age_step (callNow now).val (Nat.le_trans hinv.agedLe (by omega)) le_rfl
      have hStepNat : IpNativeRoutedStep c₀ st (.evolved (.normal (.age (callNow now).val k4 k6))) { st with q := qa } :=
        ⟨(IpEvolvedStep.normal id qa (by simp [Whole.Ev.Reconfig]) (by
          change Whole.Step (st.hostConfig c₀) ipChoices st.q _ qa; rw [hHost]; exact hStepA)), IpEvolvedEv.noEnd4 rfl⟩
      have hqa_aged_val : qa.aged = (callNow now).val := by rw [hqaEq]
      refine ⟨{ h0p with now := callNow now }, { st with q := qa }, [.evolved (.normal (.age (callNow now).val k4 k6))],
        by rw [IpLayerPmtu.path_mtu_clock_eq, ite_eq_left learned, htickPost.run, bind_ok]; rfl,
        by rw [idPost], hInvA, (Machines.Rfc.Runs.nil (init := (· = st)) rfl).snoc hStepNat,
        (fun e he => by simp only [List.mem_singleton] at he; subst he; exact ⟨rfl, rfl, rfl, rfl, rfl⟩),
        ⟨rfl, rfl, rfl, rfl, by rw [hqa_aged_val]; exact hqaEq⟩,
        (fun _ => by rw [hqa_aged_val]; show (callNow now).val = max (callNow now).val (callNow now).val; omega),
        (fun _ => rfl), Or.inr rfl, h0p_le, fun _ => rfl,
        fun e he _ => by simp only [List.mem_singleton] at he; subst he; exact .clock ..⟩
    · refine ⟨h0p, st, [], by rw [IpLayerPmtu.path_mtu_clock_eq, ite_eq_right learned],
        idPost, hinv0p, .nil rfl, (fun _ h => nomatch h),
        ⟨rfl, rfl, rfl, rfl, rfl⟩, (fun h6 => absurd (by simp [h6]) learned),
        (fun h6 => absurd (by simp [h6]) learned), h0p_or, le_rfl, fun h => absurd rfl h, fun _ h => nomatch h⟩
  have same_a := ipNativeRoutedRuns_same hrun_a fun e he => ⟨_, (hsil_a e he).2.2.2.2⟩
  have hHost_a : st_a.hostConfig c₀ = hostOf c e4 e6 g4 g6 := by
    exact (same_a.hostConfig hqa_shape.1 hqa_shape.2.1 (by rw [hqa_shape.2.2.2.2])).trans hHost
  have hc_le : h0c.now.val ≤ (callNow now).val := hc_or.elim (fun h1 => by rw [h1]; omega) (fun h1 => by rw [h1])
  have hc_red : redirOf h0c = redirOf s.host := by rw [hc_shape]; exact h0r_red
  -- Stage 5: conditional `Host.settle_owed` (via `hinvc.toEvolvedCleared` + route restoration).
  obtain ⟨h1, st1, es_drop, hset_ok, hinv1, hrun_d, hsil_d, hst1_meta, h1_pm6, h1_hp6, h1_pme,
      h1_pmax, h1_cfg, h1_red, h1_or, h1_ge, hdrop_now, h1_head_fit, h1_owed_of_left, hend_d⟩ :
      ∃ h1 st1 es_drop,
        (if h0c.icmp.len != 0#usize then Host.settle_owed (ipMem R MB) h0c (callNow now) else ok h0c) = ok h1 ∧
        IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := h1 } st1.q ∧
        Machines.Rfc.Runs (· = st_a) (IpNativeRoutedStep c₀) es_drop st1 ∧
        (∀ e ∈ es_drop, ipNativeRoutedBelow c₀ e = [] ∧ ipNativeRoutedAbove c₀ e = [] ∧
          ipNativeRoutedUp c₀ e = [] ∧ ipNativeRoutedDown c₀ e = [] ∧ ipNativeRoutedTime c₀ e = some (callNow now).val) ∧
        (st1.gateway4 = st.gateway4 ∧ st1.addrs4 = st.addrs4 ∧ st1.routes4 = st.routes4 ∧
          st1.routes6 = st.routes6 ∧ st1.q = { st_a.q with owed := st1.q.owed }) ∧
        h1.pmtu6 = h0c.pmtu6 ∧ h1.has_pmtu6 = h0c.has_pmtu6 ∧ h1.path_mtu_entries = h0c.path_mtu_entries ∧
        h1.payload_max = h0c.payload_max ∧ h1.config = h0c.config ∧ redirOf h1 = redirOf s.host ∧
        (h1.now = s.host.now ∨ h1.now = callNow now) ∧ h0c.now.val ≤ h1.now.val ∧
        (es_drop ≠ [] → h1.now = callNow now) ∧
        (st1.q.owed ≠ [] → ∃ entries active,
          (ipMem R MB).coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref h1.pmtu6 = ok entries ∧
          core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6)
            entries { «end» := owedCount h1 } = ok active ∧
          IpHeadFitsAt (ipMem R MB) h1.icmp active h1.payload_max.2 (callNow now) h1.config.path_mtu_expiry_ms.2) ∧
        (LeftOwed (ipMem R MB) s.host (callNow now) → st1.q.owed ≠ []) ∧
        (∀ e ∈ es_drop, ∀ a, TimerEvent c₀ a e) := by
    obtain ⟨P⟩ := ipNativeEvolvedInv_settle_owed (callNow now) (callNow now).val hinvc.toEvolvedCleared hqa_aged
    have hmax_c : core.cmp.impls.OrdU64.max (callNow now) h0c.now = callNow now :=
      UScalar.eq_of_val_eq (by rw [core.cmp.impls.OrdU64.max_val]; omega)
    have hmax_s : core.cmp.impls.OrdU64.max (callNow now) s.host.now = callNow now :=
      UScalar.eq_of_val_eq (by rw [core.cmp.impls.OrdU64.max_val]; exact Nat.max_eq_left (by omega))
    have owedOfLeft (left : LeftOwed (ipMem R MB) s.host (callNow now)) : P.state.owed ≠ [] := by
      obtain ⟨entries, active, head, ring, readEntries, readActive, front, positive⟩ := left
      have sameEntries : h0c.pmtu6 = s.host.pmtu6 := by rw [hc_shape]; exact h0r_pm6
      have sameCount : owedCount h0c = owedCount s.host := by
        unfold owedCount; rw [hc_shape]; change (if h0r.has_pmtu6 then h0r.path_mtu_entries.2 else 0#usize) = _; rw [h0r_pme, h0r_hp6]
      have sameRing : h0c.icmp = s.host.icmp := by rw [hc_shape]; exact h0r_icmp
      have sameMax : h0c.payload_max = s.host.payload_max := by rw [hc_shape]; exact h0r_pmax
      have sameConfig : h0c.config = s.host.config := by rw [hc_shape]; exact h0r_cfg
      have pEntries := P.entries_read
      change (ipMem R MB).coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref h0c.pmtu6 = ok P.entries at pEntries
      rw [sameEntries, readEntries] at pEntries; have entriesEq := Result.ok_injective pEntries
      have pActive := P.active_read
      change core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6)
        P.entries { «end» := owedCount h0c } = ok P.active at pActive
      rw [← entriesEq, sameCount, readActive] at pActive; have activeEq := Result.ok_injective pActive
      obtain ⟨pHead, pFront⟩ := P.frontRun
      change icmp.Icmp.front_fitting (ipMem R MB) h0c.icmp P.active h0c.payload_max.2
        (core.cmp.impls.OrdU64.max (callNow now) h0c.now, h0c.config.path_mtu_expiry_ms.2) = ok (pHead, P.ring) at pFront
      rw [hmax_s] at front; rw [sameRing, ← activeEq, sameMax, sameConfig, hmax_c, front] at pFront
      have sameRing' : ring = P.ring := congrArg Prod.snd (Result.ok_injective pFront)
      intro empty
      have len := P.inv.owed.frames_len; change P.state.owed.length = P.ring.len.val at len
      rw [empty, List.length_nil, ← sameRing'] at len; omega
    by_cases hlen0 : h0c.icmp.len = 0#usize
    · have hqnil : st_a.q.owed = [] := by
        have := hinvc.owed.frames_len; rw [hlen0] at this; exact List.eq_nil_of_length_eq_zero (by simpa using this)
      exact ⟨h0c, st_a, [], by simp [hlen0], hinvc, .nil rfl, (fun _ h => nomatch h),
        ⟨hqa_shape.1, hqa_shape.2.1, hqa_shape.2.2.1, hqa_shape.2.2.2.1, rfl⟩,
        rfl, rfl, rfl, rfl, rfl, hc_red, hc_or, le_rfl, (fun h => absurd rfl h),
        fun hne => absurd hqnil hne, fun left => by
          have drops : [] = P.drops ++ P.state.owed := hqnil.symm.trans P.settled.owedEq
          exact absurd (List.append_eq_nil_iff.mp drops.symm).2 (owedOfLeft left), fun _ h => nomatch h⟩
    · have hne0 : (h0c.icmp.len != 0#usize) = true := by simp [hlen0]
      have hclk_or : P.clock = s.host.now ∨ P.clock = callNow now := by
        by_cases hd : P.drops = []
        · rw [P.none_dropped hd]; exact hc_or
        · right; exact UScalar.eq_of_val_eq (by rw [P.now_eq hd, hmin]; exact Nat.max_eq_left hc_le)
      have hclk_ge : h0c.now.val ≤ P.clock.val := by
        by_cases hd : P.drops = []
        · rw [P.none_dropped hd]
        · rw [P.now_eq hd, hmin]; exact Nat.le_max_right _ _
      have hclk_lt : P.clock.val < U64.max := hclk_or.elim (fun h1 => by rw [h1]; exact hnow_lt) (fun h1 => by rw [h1]; exact hcall_lt)
      have hrun_settle : Host.settle_owed (ipMem R MB) h0c (callNow now) = ok { h0c with icmp := P.ring, now := P.clock } := by
        obtain ⟨head, frontRun⟩ := P.frontRun
        have heff := native_settle_owed_eq_of_front (host := h0c) P.entries_read P.active_read frontRun
        have heffC := native_settle_owed_eq_of_front
          (host := { h0c with redirect4_set := false, last4 := (0#u32, none) })
          P.entries_read P.active_read frontRun
        have hP := P.run; rw [heffC] at hP
        by_cases hchg : (P.ring.len != h0c.icmp.len) = true
        · simp only [hchg, ↓reduceIte] at hP ⊢
          obtain ⟨effT, hT, tick⟩ := host_tick_val (ipMem R MB) { h0c with icmp := P.ring } (callNow now)
          obtain ⟨effC, hC, tickC⟩ := host_tick_val (ipMem R MB)
            { h0c with redirect4_set := false, last4 := (0#u32, none), icmp := P.ring } (callNow now)
          rw [tickC.run, bind_ok, tickC.host_eq] at hP
          have hclkEq : effC = P.clock := congrArg Host.now (Result.ok_injective hP)
          have heffEq : effT = effC := UScalar.eq_of_val_eq (tick.eff_val.trans tickC.eff_val.symm)
          rw [heff, ite_eq_left hchg, tick.run, bind_ok, tick.host_eq]
          exact congrArg (fun t : U64 => ok { h0c with icmp := P.ring, now := t }) (heffEq.trans hclkEq)
        · simp only [hchg, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hP ⊢
          have hclkEq : h0c.now = P.clock := congrArg Host.now hP
          rw [heff, ite_eq_right hchg]
          exact congrArg (fun t : U64 => ok { h0c with icmp := P.ring, now := t }) hclkEq
      let q_restored : Whole.State := { P.state with paths := { P.state.paths with routes := st_a.q.paths.routes } }
      have hq_rest_eq : q_restored = { st_a.q with owed := P.state.owed } := by
        dsimp only [q_restored]; rw [P.settled.stateEq]
      have hrun_rest : Machines.Rfc.Runs (· = st_a.q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
          (P.drops.map (Whole.Ev.outTooBig (callNow now).val)) q_restored := by
        have hlift := runs_outTooBig_restore_routes_ps (rs := st_a.q.paths.routes) P.settled.runs
          (fun ev hm => by obtain ⟨f, _, rfl⟩ := List.mem_map.mp hm; exact ⟨(callNow now).val, f, rfl⟩)
        have hqa_id : { ({ st_a.q with paths := { st_a.q.paths with routes := [] } } : Whole.State) with
            paths := { ({ st_a.q with paths := { st_a.q.paths with routes := [] } } : Whole.State).paths with
              routes := st_a.q.paths.routes } } = st_a.q := by cases st_a.q; cases ‹HostPaths›; rfl
        rwa [hqa_id] at hlift
      have hrun_nat := runs_native_normal_to_routed hHost_a hrun_rest (by
        intro e he; obtain ⟨f, _, rfl⟩ := List.mem_map.mp he; simp [Whole.Ev.Reconfig]) (by
        intro e he; obtain ⟨f, _, rfl⟩ := List.mem_map.mp he; simp [Whole.Ev.SetsHost])
        (by intro e he; obtain ⟨f, _, rfl⟩ := List.mem_map.mp he; rfl)
      have hinv1_r : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := { h0c with icmp := P.ring, now := P.clock } } q_restored := by
        have hnow_inv := hinvc.with_now hclk_ge hclk_lt
        have hsi := P.inv
        have hring_cnt : P.ring.count = h0c.icmp.count :=
          UScalar.eq_of_val_eq ((by rw [P.settled.stateEq] at hsi; exact hsi.ringFrozen.symm : P.ring.count.val = st_a.q.ring).trans hinvc.ringFrozen)
        rw [hq_rest_eq]
        exact { hnow_inv with
          pmax := hnow_inv.pmax.frame rfl rfl rfl, owed := hsi.owed
          routeCache := ⟨hnow_inv.routeCache.last4_empty, hnow_inv.routeCache.last6_valid⟩
          icmpCountHalf := by show P.ring.count.val + P.ring.count.val ≤ _; rw [hring_cnt]; exact hnow_inv.icmpCountHalf
          icmpSizeMtu := hsi.icmpSizeMtu, icmpSizeMax := hsi.icmpSizeMax, owedWire := hsi.owedWire
          ringFrozen := by show st_a.q.ring = P.ring.count.val; rw [hring_cnt]; exact hnow_inv.ringFrozen }
      have hpf : IpHeadFitsAt (ipMem R MB) P.ring P.active h0c.payload_max.2 (callNow now) h0c.config.path_mtu_expiry_ms.2 := by
        have h := P.headFits; rw [hmax_c] at h; exact h
      refine ⟨{ h0c with icmp := P.ring, now := P.clock }, { st_a with q := q_restored },
        (P.drops.map (Whole.Ev.outTooBig (callNow now).val)).map (fun e => .evolved (.normal e)),
        by simp [hne0, hrun_settle], hinv1_r, hrun_nat,
        (fun e he => by
          obtain ⟨ev, hev, rfl⟩ := List.mem_map.mp he; obtain ⟨f, _, rfl⟩ := List.mem_map.mp hev
          exact ⟨rfl, rfl, rfl, rfl, rfl⟩),
        ⟨hqa_shape.1, hqa_shape.2.1, hqa_shape.2.2.1, hqa_shape.2.2.2.1, hq_rest_eq⟩,
        rfl, rfl, rfl, rfl, rfl, hc_red, hclk_or, hclk_ge,
        (fun hne => by
          have hd : P.drops ≠ [] := fun h0 => hne (by simp [h0])
          exact UScalar.eq_of_val_eq (by rw [P.now_eq hd, hmin]; exact Nat.max_eq_left hc_le)),
        fun _ => ⟨P.entries, P.active, P.entries_read, P.active_read, hpf⟩, owedOfLeft, fun e he _ => by
          obtain ⟨ev, hev, rfl⟩ := List.mem_map.mp he; obtain ⟨f, _, rfl⟩ := List.mem_map.mp hev; exact .tooBig ..⟩
  have h1_le : h1.now.val ≤ (callNow now).val := h1_or.elim (fun h1' => by rw [h1']; omega) (fun h1' => by rw [h1'])
  have same1 := (ipNativeRoutedRuns_same hrun_d fun e he => ⟨_, (hsil_d e he).2.2.2.2⟩).trans same_a
  have hHost1 : st1.hostConfig c₀ = hostOf c e4 e6 g4 g6 := by
    exact (same1.hostConfig hst1_meta.1 hst1_meta.2.1
      (by rw [hst1_meta.2.2.2.2, hqa_shape.2.2.2.2])).trans hHost
  have hq1_reasm : st1.q.reasm = st.q.reasm := by rw [hst1_meta.2.2.2.2, hqa_shape.2.2.2.2]
  have hinv6_1 : ReasmV6Inv (hostOf c e4 e6 g4 g6) st1.q.reasm := by rw [hq1_reasm]; exact hinv6
  have hns1 : r4 = [] ∨ NoStaleRoute4 (redirOf h1) st1.q.paths := by
    rw [h1_red]
    have hroutes_eq : st1.q.paths.routes = st.q.paths.routes := by rw [hst1_meta.2.2.2.2, hqa_shape.2.2.2.2]
    exact hns.imp id (fun h0 e he => h0 e (by rw [← hroutes_eq]; exact he))
  have hunf1 : ∀ kr ∈ st1.q.reasm, ¬ ∃ n z, Finished kr.2 n z := fun kr hkr ⟨n, z, hfin⟩ => by
    have hsp := hSpec.2 kr.1 kr.2 n z (hq1_reasm ▸ hkr) hfin
    rw [hinv.heldNone] at hsp; simp at hsp
  -- Stage 6: conditional `Ip.expire`.
  obtain ⟨s2, st2, es_exp, hexp_ok, hinv2, hinv6_2, h2_red, hrun_e, hsil_e, hst2_meta,
      h2_pm6, h2_hp6, h2_pme, h2_pmax, h2_cfg, h2_def, h2_ret, h2_or, h2_ge, hexp_now,
      h2_ndue, h2_extra, hexpl_e⟩ :
      ∃ s2 st2 es_exp,
        (if s.reasm.earliest != core.num.U64.MAX then do
           let eff ← if callNow now > h1.now then ok (callNow now) else ok h1.now
           let i2 ← reasm.Reassembly.wake (ipMem R MB) s.reasm
           if i2 <= eff then Ip.expire (ipMem R MB) { s with host := h1 } eff
           else ok { s with host := h1 }
         else ok { s with host := h1 }) = ok s2 ∧
        IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s2 st2.q ∧
        ReasmV6Inv (hostOf c e4 e6 g4 g6) st2.q.reasm ∧
        redirOf s2.host = redirOf s.host ∧
        Machines.Rfc.Runs (· = st1) (IpNativeRoutedStep c₀) es_exp st2 ∧
        (∀ e ∈ es_exp, ipNativeRoutedBelow c₀ e = [] ∧ ipNativeRoutedAbove c₀ e = [] ∧
          ipNativeRoutedUp c₀ e = [] ∧ ipNativeRoutedDown c₀ e = [] ∧ ipNativeRoutedTime c₀ e = some (callNow now).val) ∧
        (st2.gateway4 = st.gateway4 ∧ st2.addrs4 = st.addrs4 ∧ st2.routes4 = st.routes4 ∧
          st2.routes6 = st.routes6 ∧ st2.q.six = st.q.six ∧ st2.q.aged = st_a.q.aged ∧
          st2.q.paths = st_a.q.paths) ∧
        s2.host.pmtu6 = h1.pmtu6 ∧ s2.host.has_pmtu6 = h1.has_pmtu6 ∧
        s2.host.path_mtu_entries = h1.path_mtu_entries ∧ s2.host.payload_max = h1.payload_max ∧
        s2.host.config = h1.config ∧ s2.deferred_at = s.deferred_at ∧ s2.retry = s.retry ∧
        (s2.host.now = s.host.now ∨ s2.host.now = callNow now) ∧ h1.now.val ≤ s2.host.now.val ∧
        (es_exp ≠ [] → s2.host.now = callNow now) ∧
        (∀ kr ∈ st2.q.reasm, (callNow now).val < kr.2.deadline) ∧
        (∃ extra, st2.q.owed = st1.q.owed ++ extra ∧ ∀ f ∈ extra, f.bytes.length ≤ 1280) ∧
        (IpNativeStaticRoutes6Clean r6 st1.q.paths → TimerRun c₀ st1 es_exp st2) := by
    obtain ⟨rcfg1, hreasm1⟩ := hinv1.reasm
    obtain ⟨hwake_r, hiff_r, _⟩ := reasm_wake_spec (ipMem R MB) rcfg1 s.reasm st1.q.reasm hreasm1
    have hsix1 : st1.q.six = st.q.six := by rw [hst1_meta.2.2.2.2, hqa_shape.2.2.2.2]
    have haged1 : st1.q.aged = st_a.q.aged := by rw [hst1_meta.2.2.2.2]
    have hpaths1 : st1.q.paths = st_a.q.paths := by rw [hst1_meta.2.2.2.2]
    by_cases hearl_max : s.reasm.earliest = core.num.U64.MAX
    · have hq1_nil : st1.q.reasm = [] := hiff_r.mpr (by rw [hearl_max, hmax64])
      exact ⟨{ s with host := h1 }, st1, [], by simp [hearl_max], hinv1, hinv6_1, h1_red, .nil rfl,
        (fun _ h => nomatch h),
        ⟨hst1_meta.1, hst1_meta.2.1, hst1_meta.2.2.1, hst1_meta.2.2.2.1, hsix1, haged1, hpaths1⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, h1_or, le_rfl, (fun h => absurd rfl h),
        (fun kr hkr => by rw [hq1_nil] at hkr; cases hkr), ⟨[], by simp, fun _ h => nomatch h⟩, fun _ => .nil rfl⟩
    · have hne_max : (s.reasm.earliest != core.num.U64.MAX) = true := by simp [hearl_max]
      have heff_ok : (if callNow now > h1.now then ok (callNow now) else ok h1.now) = ok (callNow now) := by
        split_ifs with hgt
        · rfl
        · congr 1; exact UScalar.eq_of_val_eq (by have : ¬ h1.now.val < (callNow now).val := hgt; omega)
      by_cases hdue : s.reasm.earliest ≤ callNow now
      · obtain ⟨s2, st2, es2, hp⟩ := ipNativeRoutedInv_expire (callNow now)
          (by rw [hCfg]) ((congrArg Config.any_ip (same1.settings c₀)).trans (by rw [hCfg])) hHost1
          (hst1_meta.2.1.trans hAddr) (hst1_meta.2.2.1.trans hR4) (hst1_meta.2.2.2.1.trans hR6)
          hinv1 hinv6_1 hns1 hunf1 h1_le hcall_lt
        have h2_or' : s2.host.now = s.host.now ∨ s2.host.now = callNow now := by
          by_cases he : es2 = []
          · rw [(hp.none_expired he).1]; exact h1_or
          · exact Or.inr (hp.now_eq he)
        have h2_ge' : h1.now.val ≤ s2.host.now.val := by
          by_cases he : es2 = []
          · rw [(hp.none_expired he).1]
          · rw [hp.now_eq he]; exact h1_le
        exact ⟨s2, st2, es2, by simp only [hne_max, ↓reduceIte, heff_ok, bind_ok, hwake_r, hdue, hp.run],
          hp.inv, hp.inv6, hp.redir_eq.trans h1_red, hp.runs, hp.silent,
          ⟨hp.sameMeta.1.trans hst1_meta.1, hp.sameMeta.2.1.trans hst1_meta.2.1,
           hp.sameMeta.2.2.1.trans hst1_meta.2.2.1, hp.sameMeta.2.2.2.1.trans hst1_meta.2.2.2.1,
           hp.sameMeta.2.2.2.2.1.trans hsix1, hp.sameMeta.2.2.2.2.2.1.trans haged1,
           hp.sameMeta.2.2.2.2.2.2.trans hpaths1⟩,
          hp.pmtu6_eq, hp.has_pmtu6_eq, hp.path_mtu_entries_eq, hp.payload_max_eq, hp.config_eq,
          hp.deferred_eq, hp.retry_eq, h2_or', h2_ge', hp.now_eq, hp.not_due, hp.owed_grows, hp.explained⟩
      · have hgt_eff : (callNow now).val < s.reasm.earliest.val := Nat.lt_of_not_ge hdue
        have hndue : ∀ kr ∈ st1.q.reasm, (callNow now).val < kr.2.deadline := by
          intro kr hkr
          obtain ⟨hle, _⟩ := ipNativeEvolvedInv_earliest_le_first_timeout hinv1.toEvolvedCleared kr hkr
          exact lt_of_lt_of_le hgt_eff hle
        exact ⟨{ s with host := h1 }, st1, [], by simp only [hne_max, ↓reduceIte, heff_ok, bind_ok, hwake_r, hdue],
          hinv1, hinv6_1, h1_red, .nil rfl, (fun _ h => nomatch h),
          ⟨hst1_meta.1, hst1_meta.2.1, hst1_meta.2.2.1, hst1_meta.2.2.2.1, hsix1, haged1, hpaths1⟩,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, h1_or, le_rfl, (fun h => absurd rfl h), hndue,
          ⟨[], by simp, fun _ h => nomatch h⟩, fun _ => .nil rfl⟩
  -- Stage 7: assemble `Ip.prepare` body and front/retry/deferral dispatch.
  have hprep_body : (ipTakes R MB).LayerInst.prepare s now = (do
      let h1' ← if h0c.icmp.len != 0#usize then Host.settle_owed (ipMem R MB) h0c (callNow now) else ok h0c
      let self1 ←
        if s.reasm.earliest != core.num.U64.MAX then do
          let eff ← if (callNow now) > h1'.now then ok (callNow now) else ok h1'.now
          let i2 ← reasm.Reassembly.wake (ipMem R MB) s.reasm
          if i2 <= eff then Ip.expire (ipMem R MB) { s with host := h1' } eff
          else ok { s with host := h1' }
        else ok { s with host := h1' }
      let o ← icmp.Icmp.front (ipMem R MB) self1.host.icmp
      match o with
      | none => ok (none, self1)
      | some unit =>
        match self1.retry with
        | none =>
          if self1.deferred_at = core.cmp.impls.OrdU64.max (callNow now) self1.host.now then ok (none, self1)
          else ok (o, self1)
        | some p5 =>
          let b3 ← icmp.same_hop p5.1 unit.requested.next_hop
          if b3 then
            match p5.2 with
            | .At «at» =>
              if core.cmp.impls.OrdU64.max (callNow now) self1.host.now >= «at» then do
                let self2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked (ipMem R MB) self1
                ok (o, self2)
              else ok (none, self1)
            | .OnLowerProgress => ok (none, self1)
          else do
            let self2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked (ipMem R MB) self1
            ok (o, self2)) := by
    change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare (ipMem R MB) s now = _
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
    rw [call_time_eq, bind_ok, hwakePost.run, bind_ok]; simp only [lift, bind_ok]
    rw [show { s.host with want_wake := ww1 } = h0 from rfl]
    rw [show (s.host.routes4_len ||| s.host.routes6_len) = (h0.routes4_len ||| h0.routes6_len) from rfl, hset_step, bind_ok]
    by_cases hnone : h0r.ident4_wake = 0#u64
    · have idle : h0p = h0r := idIdle (fun due => due.1 (congrArg UScalar.val hnone))
      rw [idle] at hclk_run
      rw [ite_eq_right (show ¬ (h0r.ident4_wake != 0#u64) = true by simp [hnone]), bind_ok]
      change (Host.path_mtu_clock (ipMem R MB) h0r (callNow now) >>= _) = _; rw [hclk_run, bind_tc_ok]; rfl
    · have armed : (h0r.ident4_wake != 0#u64) = true := by simp [hnone]
      rw [ite_eq_left armed]
      obtain ⟨eff, ticked, tick⟩ := host_tick_val (ipMem R MB) h0r (callNow now)
      have tickState (due : identificationDue h0r (callNow now)) : h0p = { ticked with ident4_wake := 0#u64 } := by
        obtain ⟨t, ht, eq⟩ := idDue due
        have te : t = eff := UScalar.eq_of_val_eq (by rw [ht, tick.eff_val, hmin, Nat.max_comm])
        rw [eq, te, tick.host_eq]
      have nz : h0r.ident4_wake.val ≠ 0 := fun h => hnone (UScalar.eq_of_val_eq h)
      by_cases hcall : h0r.ident4_wake ≤ callNow now
      · have hs := tickState ⟨nz, Nat.le_trans hcall (Nat.le_max_left _ _)⟩
        rw [ite_eq_left hcall, tick.run, bind_ok]; change Aeneas.Std.bind (ok _) _ = _; rw [bind_ok]
        change (Host.path_mtu_clock (ipMem R MB) { ticked with ident4_wake := 0#u64 } (callNow now) >>= _) = _
        rw [← hs, hclk_run, bind_tc_ok]; rfl
      · by_cases hcur : h0r.ident4_wake ≤ h0r.now
        · have hs := tickState ⟨nz, Nat.le_trans hcur (Nat.le_max_right _ _)⟩
          rw [ite_eq_right hcall, ite_eq_left hcur, tick.run, bind_ok]; change Aeneas.Std.bind (ok _) _ = _; rw [bind_ok]
          change (Host.path_mtu_clock (ipMem R MB) { ticked with ident4_wake := 0#u64 } (callNow now) >>= _) = _
          rw [← hs, hclk_run, bind_tc_ok]; rfl
        · have idle : h0p = h0r := idIdle (by intro due; rcases le_max_iff.mp due.2 with h1' | h2'; exact hcall h1'; exact hcur h2')
          rw [idle] at hclk_run; rw [ite_eq_right hcall, ite_eq_right hcur, bind_ok]
          change (Host.path_mtu_clock (ipMem R MB) h0r (callNow now) >>= _) = _; rw [hclk_run, bind_tc_ok]; rfl
  rw [hset_ok, bind_ok, hexp_ok, bind_ok] at hprep_body
  obtain ⟨o0, hfront, hnil_o, hcons_o⟩ := front_spec (ipMem R MB) s2.host.icmp st2.q.owed hinv2.owed
  rw [hfront, bind_ok] at hprep_body
  let eff2 := core.cmp.impls.OrdU64.max (callNow now) s2.host.now
  let cleared := { s2 with deferred_at := core.num.U64.MAX, retry := none }
  have hunb : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked (ipMem R MB) s2 = ok cleared :=
    IpEffect.ip_unblocked_effect (ipMem R MB) s2
  obtain ⟨o, s3, hprep, hstate, ho_empty⟩ :
      ∃ o s3, (ipTakes R MB).LayerInst.prepare s now = ok (o, s3) ∧
        (s3 = s2 ∨ s3 = cleared) ∧ (o0 = none → o = none) := by
    cases hfc : o0 with
    | none => exact ⟨none, s2, by simpa only [hfc] using hprep_body, Or.inl rfl, fun _ => rfl⟩
    | some hd =>
      rw [hfc] at hprep_body
      cases hretry : s2.retry with
      | none =>
        by_cases blocked : s2.deferred_at = eff2
        · exact ⟨none, s2, by simpa only [hretry, eff2, blocked, ↓reduceIte] using hprep_body, Or.inl rfl, fun _ => rfl⟩
        · exact ⟨some hd, s2, by simpa only [hretry, eff2, blocked, ↓reduceIte] using hprep_body, Or.inl rfl, fun h => nomatch h⟩
      | some held =>
        obtain ⟨hop, retry⟩ := held
        rw [hretry] at hprep_body; dsimp only at hprep_body
        rw [IpLayerDropTo.same_hop_spec, bind_ok] at hprep_body; simp only [decide_eq_true_eq] at hprep_body
        cases retry with
        | At target =>
          by_cases matching : addrOf hop = addrOf hd.requested.next_hop
          · by_cases reached : eff2 ≥ target
            · exact ⟨some hd, cleared, by simpa only [eff2, matching, reached, ↓reduceIte, hunb, bind_ok] using hprep_body, Or.inr rfl, fun h => nomatch h⟩
            · exact ⟨none, s2, by simpa only [eff2, matching, reached, ↓reduceIte] using hprep_body, Or.inl rfl, fun _ => rfl⟩
          · exact ⟨some hd, cleared, by simpa only [matching, ↓reduceIte, hunb, bind_ok] using hprep_body, Or.inr rfl, fun h => nomatch h⟩
        | OnLowerProgress =>
          by_cases matching : addrOf hop = addrOf hd.requested.next_hop
          · exact ⟨none, s2, by simpa only [matching, ↓reduceIte] using hprep_body, Or.inl rfl, fun _ => rfl⟩
          · exact ⟨some hd, cleared, by simpa only [matching, ↓reduceIte, hunb, bind_ok] using hprep_body, Or.inr rfl, fun h => nomatch h⟩
  have hs3_host : s3.host = s2.host := by rcases hstate with rfl | rfl <;> rfl
  have hinv3 : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s3 st2.q := by
    rcases hstate with rfl | rfl
    · exact hinv2
    · exact { hinv2 with
        pmax := hinv2.pmax.frame rfl rfl rfl
        routeCache := ⟨hinv2.routeCache.last4_empty, hinv2.routeCache.last6_valid⟩ }
  let E := es_age ++ es_drop ++ es_exp
  have hrun_E : Machines.Rfc.Runs initial (IpNativeRoutedStep c₀) (l ++ E) st2 := by
    have h1 := ipNativeRouted_runs_append runs hrun_a
    have h2 := ipNativeRouted_runs_append h1 hrun_d
    have h3 := ipNativeRouted_runs_append h2 hrun_e
    simpa only [E, List.append_assoc] using h3
  have hsil_E : ∀ e ∈ E, ipNativeRoutedBelow c₀ e = [] ∧ ipNativeRoutedAbove c₀ e = [] ∧
      ipNativeRoutedUp c₀ e = [] ∧ ipNativeRoutedDown c₀ e = [] ∧ ipNativeRoutedTime c₀ e = some (callNow now).val := by
    intro e he; simp only [E, List.mem_append] at he
    rcases he with (h1 | h2) | h3
    · exact hsil_a e h1
    · exact hsil_d e h2
    · exact hsil_e e h3
  have same2 := (ipNativeRoutedRuns_same hrun_e fun e he => ⟨_, (hsil_e e he).2.2.2.2⟩).trans same1
  have hHost2 : st2.hostConfig c₀ = hostOf c e4 e6 g4 g6 := by
    exact (same2.hostConfig hst2_meta.1 hst2_meta.2.1 hst2_meta.2.2.2.2.1).trans hHost
  have hnow_le_call : s.host.now.val ≤ (callNow now).val := by rw [hcall_eq]; exact hClk
  have hE_moves_now : E ≠ [] → s2.host.now = callNow now := by
    intro hne
    have hdisj : es_age ≠ [] ∨ es_drop ≠ [] ∨ es_exp ≠ [] := by
      by_cases h1 : es_age = []
      · by_cases h2 : es_drop = []
        · exact Or.inr (Or.inr fun h3 => hne (by simp [E, h1, h2, h3]))
        · exact Or.inr (Or.inl h2)
      · exact Or.inl h1
    rcases hdisj with h1 | h2 | h3
    · have h1c := hage_now h1
      have hge_call : (callNow now).val ≤ s2.host.now.val := by have := h1_ge.trans h2_ge; rw [h1c] at this; exact this
      rcases h2_or with hs | hc
      · exact UScalar.eq_of_val_eq (by rw [hs] at hge_call ⊢; omega)
      · exact hc
    · have h2d := hdrop_now h2
      rcases h2_or with hs | hc
      · exact UScalar.eq_of_val_eq (by rw [h2d, hs] at h2_ge; rw [hs]; omega)
      · exact hc
    · exact hexp_now h3
  refine ⟨o, s3, st1, st2, E, {
    prep_ok := hprep, runs_E := hrun_E, sil_E := hsil_E
    meta_eq := ⟨hst2_meta.1, hst2_meta.2.1, hst2_meta.2.2.1, hst2_meta.2.2.2.1, hst2_meta.2.2.2.2.1,
      by rw [hst2_meta.2.2.2.2.2.2, hqa_shape.2.2.2.2]⟩
    same := same2
    aged_nil := fun hEnil => by
      have ha_nil : es_age = [] := by have : es_age ++ es_drop ++ es_exp = [] := hEnil; simp at this; exact this.1
      have hst_a_eq : st_a = st := runs_nil_eq_ps (init := (· = st)) (ha_nil ▸ hrun_a)
      rw [hst2_meta.2.2.2.2.2.1, hst_a_eq]
    hostConfig2 := hHost2, inv3 := hinv3, inv6_2 := hinv6_2, redir_eq := by rw [hs3_host]; exact h2_red
    now_or := by rw [hs3_host]; exact h2_or
    moves_now := fun hne => by rw [hs3_host]; exact hE_moves_now hne
    not_due := h2_ndue, o_nil_if_owed_nil := fun hq0 => ho_empty (hnil_o hq0)
    owed_of_left := h1_owed_of_left
    some_of_owed := by
      intro openTime openRetry nonempty
      have openTime2 := h2_def.trans openTime; have openRetry2 := h2_ret.trans openRetry
      have nb : s2.deferred_at ≠ eff2 := by
        intro eq
        have value := congrArg (fun t : U64 => t.val) (openTime2.symm.trans eq)
        change core.num.U64.MAX.val = eff2.val at value; rw [hmax64] at value
        have maxEq : eff2.val = max (callNow now).val s2.host.now.val := core.cmp.impls.OrdU64.max_val _ _
        have s2Lt := hinv2.nowBelowMax; omega
      obtain ⟨frame, rest, head⟩ := List.exists_cons_of_ne_nil nonempty
      obtain ⟨hd, eq, _⟩ := hcons_o frame rest head
      have run : (ipTakes R MB).LayerInst.prepare s now = ok (some hd, s2) := by
        simpa only [eq, openRetry2, eff2, nb, ↓reduceIte] using hprep_body
      have output : o = some hd := (Prod.mk.inj (Result.ok_injective (hprep.symm.trans run))).1
      rw [output]; rfl
    owed_extra := h2_extra
    head_fit := fun f rest hq1 => by
      obtain ⟨entries, active, hEnt, hAct, hFits1⟩ := h1_head_fit (by simp [hq1])
      have hEnt3 : (ipMem R MB).coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref s3.host.pmtu6 = ok entries := by
        rw [hs3_host, h2_pm6]; exact hEnt
      have hAct3 : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6)
          entries { «end» := owedCount s3.host } = ok active := by
        have hcnt_eq : owedCount s3.host = owedCount h1 := by unfold owedCount; rw [hs3_host, h2_hp6, h2_pme]
        rw [hcnt_eq]; exact hAct
      have hClock : callNow now = s3.host.now ∨ active.length = 0 := by
        cases hhp : s3.host.has_pmtu6 with
        | true =>
          left
          have hh0c : h0c.has_pmtu6 = true := by rw [← h1_hp6, ← h2_hp6, ← hs3_host]; exact hhp
          have hnow0c := hc_pmtu6_now hh0c
          have hge_call : (callNow now).val ≤ s2.host.now.val := by have := h1_ge.trans h2_ge; rw [hnow0c] at this; exact this
          rw [hs3_host]; rcases h2_or with hs | hc
          · exact UScalar.eq_of_val_eq (by rw [hs] at hge_call ⊢; omega)
          · exact hc.symm
        | false =>
          right
          have hh1f : h1.has_pmtu6 = false := by rw [← h2_hp6, ← hs3_host]; exact hhp
          have howed0 : owedCount h1 = 0#usize := by unfold owedCount; simp [hh1f]
          rw [howed0] at hAct
          obtain ⟨act', hact', _, hact_l⟩ := ok_of_spec
            (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := 0#usize } entries (Nat.zero_le _))
          have hEq : active = act' := Library.ok_inj (hAct.symm.trans hact')
          rw [hEq]; simpa using hact_l
      exact ⟨h1.icmp, entries, active, hq1 ▸ hinv1.owed, hEnt3, hAct3,
        by rw [hs3_host, h2_pmax, h2_cfg]; exact hFits1, hClock⟩
    explained := fun clean => runs_trans
      (runs_trans (TimerRun.of_events hrun_a hend_a) (TimerRun.of_events hrun_d hend_d))
      (hexpl_e (clean.of_same_routes (by rw [hst1_meta.2.2.2.2, hqa_shape.2.2.2.2]))) }⟩

theorem ipNativeRoutedAt_prepare_stages
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64)
    (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    (hClk : s.host.now.val ≤ callTime now) :
    ∃ o s3 st1 st2 E,
      RoutedPrepareStagesPost c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l st now o s3 st1 st2 E := by
  exact ipNativeRouted_prepare_stages_from now atSt.inv atSt.v6_entries atSt.hostConfig_eq
    atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq
    (ipNativeRoutedRuns_specInv atSt.runsInit) atSt.runs hns hClk

end RoutedLiftPrepareStages

#print axioms ipNativeRoutedAt_prepare_stages

end StackGlue.Poll

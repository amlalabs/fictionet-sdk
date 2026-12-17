import StackProofs.Top.Glue.PollEntryIpNativePreparedUnsent
import StackProofs.Top.Glue.PollEntryIpNativePreparedEmit
import StackProofs.Top.Glue.PollEntryIpAdmittedClockSpec
import StackProofs.Top.Glue.PollIpWantClockFrame
import StackProofs.Top.Glue.PollDeviceGrantLengths
import StackProofs.Top.Glue.PollEntryIpConfiguredHeaderV4

/-! Ordinary native IP laws and the admitted-clock specification for the full device MTU range. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams (IpSend)
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section NativeOrdinaryAndAdmitted

variable {R MB : Usize}

theorem IpNativeEvolvedInv.with_deferred {times : IpTimes} {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeEvolvedInv (times := times) (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) (d : U64) :
    IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with deferred_at := d } q :=
  { h with pmax := h.pmax.frame rfl rfl rfl
           routeCache := ⟨h.routeCache.last4_empty, h.routeCache.last6_valid⟩ }

theorem IpNativeEvolvedInv.with_retry {times : IpTimes} {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeEvolvedInv (times := times) (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q)
    (d : U64) (retry : Option (addresses.Address × layer.Retry)) :
    IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with deferred_at := d, retry := retry } q :=
  { h with pmax := h.pmax.frame rfl rfl rfl
           routeCache := ⟨h.routeCache.last4_empty, h.routeCache.last6_valid⟩ }

theorem IpNativeEvolvedInv.with_failed_v6 {times : IpTimes} {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeEvolvedInv (times := times) (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) (tok : U64) :
    IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with failed_v6 := tok } q :=
  { h with pmax := h.pmax.frame rfl rfl rfl
           routeCache := ⟨h.routeCache.last4_empty, h.routeCache.last6_valid⟩ }

theorem IpNativeEvolvedAt.hostConfig_eq
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    st.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
  unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
  rw [atSt.addrs4Eq]
  exact hostsOfConfig_now atSt.cfgBase atSt.inv.six

theorem IpNativeEvolvedAt.runsInit
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ l st :=
  runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩)
    atSt.runs

theorem IpNativeEvolvedAt.snoc_normal
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {st : IpEvolvedState} {q' : Whole.State} {ev : Whole.Ev}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hStep : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q ev q')
    (hNr : ¬ ev.Reconfig) :
    Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀)
      (l ++ [.normal ev]) { st with q := q' } :=
  .snoc atSt.runs ⟨q', (Whole.hostStep_iff hNr).2 (by
    change Whole.Step (st.hostConfig c₀) ipChoices st.q ev q'
    rw [atSt.hostConfig_eq]; exact hStep), rfl⟩

private theorem native_forall₂_snoc {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} {x : α} {y : β}
    (h : List.Forall₂ R xs ys) (hxy : R x y) : List.Forall₂ R (xs ++ [x]) (ys ++ [y]) := by
  induction h with
  | nil => exact .cons hxy .nil
  | cons hab _ ih => exact .cons hab ih

theorem IpNativeEvolvedRel.with_retry
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (d : U64) (retry : Option (addresses.Address × layer.Retry)) :
    IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor { s with deferred_at := d, retry := retry } l h := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  exact ⟨c, e4, e6, r4, r6, st, { atSt with inv := atSt.inv.with_retry d retry }⟩

/-- Native deferral updates retry state and records the lower wait without an IP event. -/
theorem ipNativeEvolvedRel_prepared_deferred
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (now : U64) (frame : fictionet_interface_packets.Frame U32)
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ s' es, (ipTakes R MB).LayerInst.deferred s now = ok s' ∧
      DeferredThen r RfcFormIpReading.ipReading (IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor)
        s' l es h frame now ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨d, write, _⟩ := IpEffect.ip_deferred_effect (ipMem R MB) s now
  obtain ⟨c, e4, e6, r4, r6, state, post⟩ := rel.with_retry d none
  refine ⟨_, [], write, ⟨?_, Or.inl (fun _ member => by cases member)⟩,
    (fun _ member => by cases member), fun hrec => by simpa using hrec⟩
  rw [List.append_nil]
  exact ⟨c, e4, e6, r4, r6, state, { post with kept :=
    ⟨post.kept.allowed, by simpa [tookBelow_append, tookBelow, RfcFormIpReading.ipReading] using post.kept.below,
      by simpa [tookAbove_append, tookAbove] using post.kept.above,
      by simpa [ups_append, ups, Ev.asUp, List.filterMap_cons, List.filterMap_nil] using post.kept.up,
      by simpa [downs_append, downs, Ev.asDown, List.filterMap_cons, List.filterMap_nil] using post.kept.down⟩ }⟩

theorem IpNativeEvolvedRel.set_acquiring4_step
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) (enabled : Bool) :
    ∃ s', Ip.set_acquiring4 (ipMem R MB) s enabled = ok s' ∧
      IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s'
        (l ++ [.normal (.setAcquiring4 enabled)]) (h ++ [.above (.call (.acquiring enabled))]) := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  let s' : StackDriven.IpState R MB :=
    { s with host := { s.host with acquiring4 := if enabled then .OnLink else .No } }
  have hSet : Ip.set_acquiring4 (ipMem R MB) s enabled = ok s' := by
    unfold Ip.set_acquiring4; cases enabled <;> rfl
  let q' : Whole.State := { st.q with acquiring4 := enabled }
  have hRuns' := atSt.snoc_normal (q' := q') (ev := .setAcquiring4 enabled) rfl (by simp [Whole.Ev.Reconfig])
  have hRunsInit' : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [.normal (.setAcquiring4 enabled)])
      { st with q := q' } :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩)
      hRuns'
  have hInv' : IpNativeEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q' := { atSt.inv with
    pmax := atSt.inv.pmax.frame rfl rfl rfl
    routeCache := ⟨atSt.inv.routeCache.last4_empty, atSt.inv.routeCache.last6_valid⟩
    acquiring4 := by cases enabled <;> rfl }
  have hB : ipEvolvedBelow c₀ (.normal (.setAcquiring4 enabled)) = [] := rfl
  have hA : ipEvolvedAbove c₀ (.normal (.setAcquiring4 enabled)) = [.setAcquiring4 enabled] := rfl
  have hU : ipEvolvedUp c₀ (.normal (.setAcquiring4 enabled)) = [] := rfl
  have hD : ipEvolvedDown c₀ (.normal (.setAcquiring4 enabled)) = [] := rfl
  have hKept' : Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
      (l ++ [.normal (.setAcquiring4 enabled)]) (h ++ [.above (.call (.acquiring enabled))]) := by
    refine ⟨⟨_, hRunsInit'⟩, ?_, ?_, ?_, ?_⟩
    · simpa [tookBelow_append, tookBelow, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, hB,
        List.flatMap_append] using atSt.kept.below
    · simpa [tookAbove_append, tookAbove, RfcFormIpReading.ipReading, ipNativeEvolvedRfc,
        Machines.Rfc.ofSteps, hA, List.flatMap_append] using
        congrArg (· ++ [Whole.FromTransport.setAcquiring4 enabled]) atSt.kept.above
    · simpa [Machines.Rfc.madeUp, ups_append, ups, Ev.asUp, List.filterMap_cons, List.filterMap_nil,
        ipNativeEvolvedRfc, Machines.Rfc.ofSteps, hU, List.flatMap_append] using atSt.kept.up
    · simpa [Machines.Rfc.madeDown, downs_append, downs, Ev.asDown, List.filterMap_cons,
        List.filterMap_nil, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, hD, List.flatMap_append] using
        atSt.kept.down
  exact ⟨s', hSet, c, e4, e6, r4, r6, { st with q := q' }, {
    cfgBase := atSt.cfgBase, addrs4Eq := atSt.addrs4Eq, routes4Eq := atSt.routes4Eq
    routes6Eq := atSt.routes6Eq, runs := hRuns', inv := hInv', v6_entries := atSt.v6_entries
    kept := hKept'
    now_eq := by
      show s.host.now.val = _
      rw [atSt.now_eq, IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero]
    aged := atSt.aged }⟩

theorem ipNativeEvolvedRel_acquireStep
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop) :
    IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        Ip.set_acquiring4 (ipMem R MB) ip (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) active => acquiringEnabled link.medium active)
      (fun active => IpEvolvedEv.normal (.setAcquiring4 active))
      RfcFormIpReading.IpCall.acquiring
      (IpNativeEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor) :=
  fun link _ _ _ active rel => rel.set_acquiring4_step (acquiringEnabled link.medium active)

theorem ipNativeEvolvedRel_call_maxSizes
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (now : U64) (query : U32 × U32 × U8)
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ ans es, Ip.max_sizes4 (ipMem R MB) s now query = ok ans ∧
      IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s (l ++ es)
        (h ++ [.above (.call (.maxSizes query)), .up (.answer (.sizes ans))]) ∧
      r.At (r.clock l now) es ∧ Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) := by
  intro r
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  obtain ⟨ans, hans, hstep⟩ := ipNativeEvolvedInv_max_sizes4 now query atSt.inv atSt.aged
  let ev : IpEvolvedEv :=
    .normal (.maxSizes ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩
      ans.1.val ans.2.val)
  have hRuns' := atSt.snoc_normal hstep (by simp [Whole.Ev.Reconfig])
  have hRunsInit' : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev]) st :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩)
      hRuns'
  have hB : ipEvolvedBelow c₀ ev = [] := rfl
  have hA : ipEvolvedAbove c₀ ev = [.maxSizes ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩] := rfl
  have hU : ipEvolvedUp c₀ ev = [.maxSizes ans.1.val ans.2.val] := rfl
  have hD : ipEvolvedDown c₀ ev = [] := rfl
  have hKept' : Kept r RfcFormIpReading.ipReading (l ++ [ev])
      (h ++ [.above (.call (.maxSizes query)), .up (.answer (.sizes ans))]) := by
    refine ⟨⟨st, hRunsInit'⟩, ?_, ?_, ?_, ?_⟩
    · simpa [tookBelow_append, tookBelow, r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, hB, List.flatMap_append]
        using atSt.kept.below
    · simpa [tookAbove_append, tookAbove, RfcFormIpReading.ipReading, r, ipNativeEvolvedRfc,
        Machines.Rfc.ofSteps, hA, List.flatMap_append] using
        congrArg (· ++ [Whole.FromTransport.maxSizes
          ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩]) atSt.kept.above
    · simpa [Machines.Rfc.madeUp, ups_append, ups, Ev.asUp, List.filterMap_cons, List.filterMap_nil,
        r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, hU, List.flatMap_append]
        using native_forall₂_snoc atSt.kept.up (by simp [RfcFormIpReading.ipReading])
    · simpa [Machines.Rfc.madeDown, downs_append, downs, Ev.asDown, List.filterMap_cons, List.filterMap_nil,
        r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, hD, List.flatMap_append] using atSt.kept.down
  have hAt : r.At (r.clock l now) [ev] := fun x hx _ ht => by
    simp only [List.mem_singleton] at hx; subst hx; cases ht
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  exact ⟨ans, [ev], hans, ⟨c, e4, e6, r4, r6, st, {
    cfgBase := atSt.cfgBase, addrs4Eq := atSt.addrs4Eq, routes4Eq := atSt.routes4Eq
    routes6Eq := atSt.routes6Eq, runs := hRuns', inv := atSt.inv, v6_entries := atSt.v6_entries
    kept := hKept'
    now_eq := by rw [atSt.now_eq, IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero]
    aged := atSt.aged }⟩, hAt,
    ipNativeEvolved_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
      hRunsInit' atSt.inv.heldNone (fun f hf => by rw [← hMtu]; exact atSt.inv.owedWire f hf) hAt⟩

theorem ipNativeEvolvedRel_call_pathTooBig
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (now : U64) (t : fictionet_interface_datagrams.TooBig)
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ s' es, Ip.path_too_big (ipMem R MB) s now t = ok s' ∧
      IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es)
        (h ++ [.above (.call (.pathTooBig t)), .up (.answer .taken)]) ∧
      r.At (r.clock l now) es ∧ Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) := by
  intro r
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
    simp only [Machines.Rfc.clock, Machines.callTime, r, atSt.now_eq]
  obtain ⟨eff, _, htickPost⟩ := host_tick_val (ipMem R MB) s.host now
  have htick_ok := htickPost.run
  have heff_v := htickPost.eff_val
  have htick_eq := htickPost.host_eq; subst htick_eq
  have heff_ge : s.host.now.val ≤ eff.val := by omega
  have heff_clk : eff.val = r.clock l now := by rw [hclk, heff_v]; omega
  have hinvT := atSt.inv.with_now heff_ge (by have := atSt.inv.nowBelowMax; omega)
  have hnowT : min now.val (U64.max - 1) ≤ eff.val := by omega
  obtain ⟨k4, k6, qa, hStepA, hInvA, hShapeA⟩ :=
    hinvT.age_step eff.val (by rw [atSt.aged]; exact heff_ge) (le_refl _)
  have htickT : Host.tick (ipMem R MB) { s.host with now := eff } now =
      ok (eff, { s.host with now := eff }) := by
    rw [host_tick_spec]
    have hng : ¬ (callNow now > eff) := fun hgt => by
      have h1 : eff.val < (callNow now).val := hgt; rw [callNow_val] at h1; omega
    simp [hng]
  have hsame : Ip.path_too_big (ipMem R MB) s now t =
      Ip.path_too_big (ipMem R MB) { s with host := { s.host with now := eff } } now t := by
    unfold Ip.path_too_big; rw [htick_ok, htickT]
  have hfam : ∃ s' q',
      Ip.path_too_big (ipMem R MB) { s with host := { s.host with now := eff } } now t = ok s' ∧
      s'.host.now = eff ∧
      Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices qa
        (.pathTooBig eff.val (RfcFormIpReading.ipReportOf t)) q' ∧
      IpNativeEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q' ∧ q'.reasm = qa.reasm ∧ q'.aged = qa.aged := by
    cases hdest : t.destination with
    | V4 d => exact ipNativeEvolvedInv_path_report_v4 now t d hdest hInvA (by rw [hShapeA]) hnowT
    | V6 d => exact ipNativeEvolvedInv_path_report_v6 now t d hdest hInvA (by rw [hShapeA]) hnowT
  obtain ⟨s', q', hrunT, hnow', hStepP, hInv', hreasm', haged'⟩ := hfam
  let eva : IpEvolvedEv := .normal (.age eff.val k4 k6)
  let evp : IpEvolvedEv := .normal (.pathTooBig eff.val (RfcFormIpReading.ipReportOf t))
  have hRunsA := atSt.snoc_normal hStepA (by simp [Whole.Ev.Reconfig])
  have hHostA : ({ st with q := qa } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
    unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
    rw [atSt.addrs4Eq]; exact hostsOfConfig_now atSt.cfgBase hInvA.six
  have hRunsP : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀)
      (l ++ [eva, evp]) { st with q := q' } := by
    rw [show l ++ [eva, evp] = (l ++ [eva]) ++ [evp] by simp]
    exact .snoc hRunsA ⟨q', (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 (by
      change Whole.Step (({ st with q := qa } : IpEvolvedState).hostConfig c₀) ipChoices qa _ q'
      rw [hHostA]; exact hStepP), rfl⟩
  have hRunsInit' : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [eva, evp]) { st with q := q' } :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩)
      hRunsP
  have hBA : ipEvolvedBelow c₀ eva = [] := rfl
  have hAA : ipEvolvedAbove c₀ eva = [] := rfl
  have hUA : ipEvolvedUp c₀ eva = [] := rfl
  have hDA : ipEvolvedDown c₀ eva = [] := rfl
  have hBP : ipEvolvedBelow c₀ evp = [] := rfl
  have hAP : ipEvolvedAbove c₀ evp = [.pathTooBig (RfcFormIpReading.ipReportOf t)] := rfl
  have hUP : ipEvolvedUp c₀ evp = [.pathTaken] := rfl
  have hDP : ipEvolvedDown c₀ evp = [] := rfl
  have hKept' : Kept r RfcFormIpReading.ipReading (l ++ [eva, evp])
      (h ++ [.above (.call (.pathTooBig t)), .up (.answer .taken)]) := by
    refine ⟨⟨_, hRunsInit'⟩, ?_, ?_, ?_, ?_⟩
    · simpa [tookBelow_append, tookBelow, r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, hBA, hBP, List.flatMap_append]
        using atSt.kept.below
    · simpa [tookAbove_append, tookAbove, RfcFormIpReading.ipReading, r, ipNativeEvolvedRfc,
        Machines.Rfc.ofSteps, hAA, hAP, List.flatMap_append] using
        congrArg (· ++ [Whole.FromTransport.pathTooBig (RfcFormIpReading.ipReportOf t)]) atSt.kept.above
    · simpa [Machines.Rfc.madeUp, ups_append, ups, Ev.asUp, List.filterMap_cons, List.filterMap_nil,
        r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, hUA, hUP, List.flatMap_append]
        using native_forall₂_snoc atSt.kept.up (by simp [RfcFormIpReading.ipReading])
    · simpa [Machines.Rfc.madeDown, downs_append, downs, Ev.asDown, List.filterMap_cons, List.filterMap_nil,
        r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, hDA, hDP, List.flatMap_append] using atSt.kept.down
  have hAt : r.At (r.clock l now) [eva, evp] := by
    intro x hx tx htx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> (
      change some eff.val = some tx at htx; injection htx with htx; omega)
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  exact ⟨s', [eva, evp], by rw [hsame, hrunT], ⟨c, e4, e6, r4, r6, { st with q := q' }, {
    cfgBase := atSt.cfgBase, addrs4Eq := atSt.addrs4Eq, routes4Eq := atSt.routes4Eq
    routes6Eq := atSt.routes6Eq, runs := hRunsP, inv := hInv'
    v6_entries := by rw [hreasm', hShapeA]; exact atSt.v6_entries
    kept := hKept'
    now_eq := by
      rw [show l ++ [eva, evp] = (l ++ [eva]) ++ [evp] by simp, IpLayerTop.latest_append,
        IpLayerTop.latest_append, latest_singleton_some _ _ eff.val rfl,
        latest_singleton_some _ _ eff.val rfl, ← atSt.now_eq, hnow']; omega
    aged := by rw [haged', hShapeA, hnow'] }⟩, hAt,
    ipNativeEvolved_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
      hRunsInit' hInv'.heldNone (fun f hf => by rw [← hMtu]; exact hInv'.owedWire f hf) hAt⟩

theorem ipNativeEvolvedRel_call_spec
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (now : U64) (q : RfcFormIpReading.IpCall)
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (adm : (StackIpLessons.ipApi (ipMem R MB)).admits s q) :
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ a s' es, (StackIpLessons.ipApi (ipMem R MB)).call s now q = ok (a, s') ∧
      IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es)
        (h ++ [.above (.call q), .up (.answer a)]) ∧
      r.At (r.clock l now) es ∧ Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) := by
  cases q with
  | maxSizes query =>
    obtain ⟨ans, es, hcall, hrel', hAt, hOn⟩ := ipNativeEvolvedRel_call_maxSizes now query rel
    exact ⟨.sizes ans, s, es, by simp [StackIpLessons.ipApi, IpLayerTop.ipTransportApi, hcall],
      hrel', hAt, hOn⟩
  | pathTooBig report =>
    obtain ⟨s', es, hcall, hrel', hAt, hOn⟩ := ipNativeEvolvedRel_call_pathTooBig now report rel
    exact ⟨.taken, s', es, by simp [StackIpLessons.ipApi, IpLayerTop.ipTransportApi, hcall],
      hrel', hAt, hOn⟩
  | acquiring _ => exact False.elim adm

theorem ipNativeEvolvedRel_pull_spec
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (now : U64) (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ p s' es, (ipTakes R MB).pull s now = ok (p, s') ∧
      IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) (h ++ Machines.Calls.pulled p) ∧
      r.At (r.clock l now) es ∧ Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) ∧
      ∀ x, p = .Up x → ∀ why, RfcFormIpReading.ipBackUp why x →
        ∃ s'' es', (ipTakes R MB).refused s' now why = ok s'' ∧
          IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s'' (l ++ es ++ es')
            (h ++ [.up (.record x), .above (.refusal why)]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          Machines.Calls.OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) :=
  ⟨.Nothing, s, [], pull_spec (ipMem R MB) s now,
    (by simpa [Machines.Calls.pulled] using rel), (fun _ hmem => by cases hmem),
    (fun hrec => by simpa using hrec), (fun _ h => by cases h)⟩

theorem ipNativeEvolvedRel_unblocked_spec
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    ∃ s', (ipTakes R MB).LayerInst.unblocked s = ok s' ∧
      IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s' l h :=
  ⟨_, IpEffect.ip_unblocked_effect (ipMem R MB) s, rel.with_retry core.num.U64.MAX none⟩

theorem ipNativeEvolvedRel_lower_progress
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    ∃ s', (ipTakes R MB).LayerInst.lower_progress s = ok s' ∧
      IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s' l h := by
  rcases IpEffect.ip_lower_progress_effect (ipMem R MB) s with kept | cleared
  · exact ⟨s, kept, rel⟩
  · exact ⟨_, cleared, rel.with_retry _ _⟩

/-- The first due time IP keeps is not after that of any open reassembly, each by its own timeout. -/
theorem ipNativeEvolvedInv_earliest_le_life
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} {times : IpTimes}
    (hinv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q) :
    ∀ kr ∈ q.reasm,
      s.reasm.earliest.val ≤ kr.2.first + times.life kr.1 kr.2.first ∧
      s.reasm.earliest.val < U64.max := by
  intro kr hkr
  obtain ⟨rCfg, life, hTo, hReasm⟩ := hinv.slots
  obtain ⟨ss, bs, hsl⟩ := hReasm.wf.memSlices
  obtain ⟨hearl, _, hqr_act⟩ := hReasm.matchSlices ss bs hsl.slots_ref hsl.memory_ref
  obtain ⟨i, hs⟩ := hqr_act kr.1 kr.2 hkr
  have hmem_take : (ss.val[i]'hs.lt_len) ∈ ss.val.take s.reasm.count.val := by
    have htl : i < (ss.val.take s.reasm.count.val).length := by
      have hcnt := hsl.count_le; simp only [Slice.length] at hcnt
      have hlt := hs.lt_count; rw [List.length_take]; omega
    have heq : (ss.val.take s.reasm.count.val)[i]'htl = ss.val[i]'hs.lt_len := List.getElem_take
    rw [← heq]; exact List.getElem_mem htl
  have hle := minWake_le_mem _ _ hmem_take hs.active
  have hdl := hs.slot_matches.deadlineEq
  have hwake : slotWake (ss.val[i]'hs.lt_len).deadline ≤ (ss.val[i]'hs.lt_len).deadline.val := by
    unfold slotWake; split_ifs <;> omega
  have hwake_lt : slotWake (ss.val[i]'hs.lt_len).deadline < U64.max := by
    unfold slotWake; split_ifs
    · have : 2 ≤ U64.max := by simp [U64.max, U64.numBits]
      omega
    · have : (ss.val[i]'hs.lt_len).deadline.val ≤ U64.max := by scalar_tac
      omega
  rw [hearl]
  have hfirst : (ss.val[i]'hs.lt_len).deadline.val ≤
      kr.2.first + times.life kr.1 kr.2.first := by
    rw [hdl, ← hTo _ _ hkr]; exact Nat.min_le_right _ _
  exact ⟨by omega, by omega⟩

theorem ipNativeEvolvedInv_earliest_le_first_timeout
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) :
    ∀ kr ∈ q.reasm,
      s.reasm.earliest.val ≤ kr.2.first + FictionetSpec.Ip.Host.timeout (hostOf c e4 e6 g4 g6) kr.1 ∧
      s.reasm.earliest.val < U64.max := fun kr inside =>
  have le := ipNativeEvolvedInv_earliest_le_life hinv kr inside
  ⟨le.1.trans (by cases kr.1 <;> exact le_refl _), le.2⟩

theorem ipNativeEvolvedRel_wake_spec
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ w, (ipTakes R MB).LayerInst.wake s = ok w ∧
      (r.Recoverable l (r.latest l) → ∀ t, ¬ r.Recoverable l t → w.val ≠ U64.max ∧ w.val < t) := by
  intro r
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  obtain ⟨w, hw_ok, hrun⟩ := IpEffect.ip_wake_effect (ipMem R MB) s
    (let ⟨o, read, _⟩ := front_spec (ipMem R MB) s.host.icmp st.q.owed atSt.inv.owed; ⟨o, read⟩)
  refine ⟨w, hw_ok, fun hrec t hnot => ?_⟩
  obtain ⟨hlog, _⟩ := ipNativeEvolved_not_overdue_of_recoverable atSt.runsInit
    (fun k r0 hm _ => atSt.inv.sound k r0 hm) (r.latest l) hrec
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  have hov : st.q.Overdue (st.hostConfig c₀) t := by
    by_contra hno
    exact hnot (ipNativeEvolved_recoverable_of_not_overdue atSt.runsInit hlog atSt.inv.heldNone
      (fun f hf => by rw [← hMtu]; exact atSt.inv.owedWire f hf) t hno)
  obtain ⟨k, r0, hm, _, hlt⟩ := hov
  rw [atSt.hostConfig_eq] at hlt
  obtain ⟨hle, hlt_max⟩ := ipNativeEvolvedInv_earliest_le_first_timeout atSt.inv (k, r0) hm
  dsimp only at hle
  have hwe := hrun.le_earliest
  exact ⟨fun h => by omega, by omega⟩

/-- Native IP wait follows from successful header readback. It records no RFC event. -/
theorem ipNativeEvolvedRel_want_of_header
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (now : U64) (rq : IpSend U32 Unit)
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (header : ∃ o v, (ipTakes R MB).LayerInst.header s rq = ok (o, v)) :
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ s' es, (ipTakes R MB).LayerInst.want s now rq = ok s' ∧
      IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) h ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨o, v, header⟩ := header
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header _ _ _ = _ at header
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header at header
  obtain ⟨_, rawHeader, _⟩ := Library.bind_ok_inv header
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  obtain ⟨s', wanted, frame⟩ :=
    ip_want_of_header (e4 := e4) (e6 := e6) (g4 := g4) (g6 := g6) (q := st.q)
      now rq atSt.inv.cfgEq atSt.inv.nowBelowMax atSt.inv.ident4Clock
      atSt.inv.ident4Deadline atSt.inv.pmtu4 ⟨_, rawHeader⟩
  have next : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s' l h := by
    rcases frame with rfl | ⟨wake, deadline, bound, updated⟩
    · exact ⟨c, e4, e6, r4, r6, st, atSt⟩
    · subst s'
      exact ⟨c, e4, e6, r4, r6, st, { atSt with inv := { atSt.inv with
        pmax := atSt.inv.pmax.frame rfl rfl rfl
        routeCache := ⟨atSt.inv.routeCache.last4_empty, atSt.inv.routeCache.last6_valid⟩
        ident4Deadline := bound } }⟩
  exact ⟨s', [], wanted, by simpa using next, (fun _ member => by cases member),
    (fun recoverable => by simpa using recoverable)⟩

/-- The arrival, header and prepare continuations needed by native IP at the poll clock. -/
structure IpNativeAdmittedOperations (R MB : Usize)
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    (headerReady : Option (StackDriven.IpState R MB → Prop) := none) : Prop where
  arrive : ∀ {s l h} (now : U64) (b : fictionet_interface_packets.ToIp (Slice U8)),
      IpNativeEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h →
      s.host.now.val ≤ callTime now →
      let m := ipTakes R MB
      let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
      let Rel := IpNativeEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor
      ∃ a s', m.arrive s now b = ok (a, s') ∧ Hands RfcFormIpReading.ipBack b a ∧
        ((∃ es, (a ≠ .Held → Rel s' (l ++ es) (h ++ .below b :: answer a)) ∧
          r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
          (a = .Held → HeldThen m r RfcFormIpReading.ipBackUp Rel s' (l ++ es) (h ++ [.below b]) now) ∧
          ∀ u, a = .Up u → ∀ why, RfcFormIpReading.ipBackUp why u →
            ∃ s'' es', m.refused s' now why = ok s'' ∧
              Rel s'' (l ++ es ++ es') (h ++ .below b :: answer a ++ [.above (.refusal why)]) ∧
              r.At (r.clock (l ++ es) now) es' ∧
              OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∨
         (a = .Done ∧ (OwesPrepare m s now ∨ HeldBack m s now) ∧
          ∃ es, r.controlOnly (l ++ es) (RfcFormIpReading.ipReading.below (downs h) (.record b)) ∧
            Rel s' (l ++ es) (h ++ [.offered b]) ∧
            r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)))
  header : ∀ {s l h} (rq : IpSend U32 Unit),
      IpNativeEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h →
      let m := ipTakes R MB
      let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
      let Rel := IpNativeEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor
      IpHeaderGuard headerReady s (∃ o, Host.header_for (ipMem R MB) s.host rq = ok o ∧
        (∀ hd, o = .Now hd →
          (∀ (now : U64), s.host.now.val ≤ callTime now →
            ∀ (out : Slice U8), hd.len.val ≤ out.length → out.length - hd.len.val = rq.payload.val →
            ∃ s'' out' es, m.LayerInst.wrap s now rq out = ok (s'', out') ∧
              out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
              Rel s'' (l ++ es)
                (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
                       .down (.unit hd.requested out'.val)]) ∧
              r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)) ∧
          ∀ f selected, ∃ g, headerRefusal m.LayerInst s hd.len selected f = ok g ∧
            ∀ now : U64, ∃ es,
              Rel s (l ++ es) (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]) ∧
              r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)) ∧
        (o = .Later → ∀ (now : U64) s'', m.LayerInst.want s now rq = ok s'' →
          ((∃ s₀, m.LayerInst.prepare s₀ now = ok (none, s)) ∨
            ∃ waiting, m.LayerInst.header s'' rq = ok (.Later, waiting)) →
          Busy m s'' now ∧ ∀ s3, m.LayerInst.prepare s'' now = ok (none, s3) →
            ∃ w, m.LayerInst.wake s3 = ok w ∧ w.val ≠ U64.max) ∧
        (∀ f, o = .Never f → ∀ now : U64, ∃ es,
          Rel s (l ++ es) (h ++ [.above (.request rq), .up (.never f)]) ∧
          r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)))
  prepare : ∀ {s l h} (now : U64),
      IpNativeEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h →
      s.host.now.val ≤ callTime now →
      let m := ipTakes R MB
      let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
      let Rel := IpNativeEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor
      ∃ o s' es, m.LayerInst.prepare s now = ok (o, s') ∧
        Rel s' (l ++ es) h ∧ r.At (r.clock l now) es ∧
        (∀ hd, o = some hd →
          OnTime r l es (r.clock l now) (r.clock l now) ∧
          (1280 < s'.host.config.mtu.val → IpNativePreparedFrameFits c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) h)) ∧
        (o = none → OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
          ((∃ s'', m.pull s' now = ok (.Nothing, s'')) →
            (∀ w : U64, m.LayerInst.wake s' = ok w → r.clock l now < w.val →
              ¬ r.Due (l ++ es) (r.clock l now)) ∧
            ∀ w : U64, m.LayerInst.wake s' = ok w → w.val = U64.max →
              r.Recoverable (l ++ es) (r.latest (l ++ es)) →
                QuietEnd true m s' (r.Finished (l ++ es))))

/-- Assemble native IP replay with separate header totality and an optional
condition for the corresponding protocol transition. -/
theorem ipNativeEvolvedRel_admittedClockSpec_with_header_guard
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    {headerReady : Option (StackDriven.IpState R MB → Prop)}
    (operations : IpNativeAdmittedOperations R MB c₀ e4₀ g4 g6 six₀ ctor headerReady)
    (headerTotal : ∀ {s l h} (rq : IpSend U32 Unit),
      IpNativeEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h →
      ∃ o, Host.header_for (ipMem R MB) s.host rq = ok o) :
    IpAdmittedClockSpec R MB (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
      RfcFormIpReading.ipMaxPacketLen RfcFormIpReading.ipBack RfcFormIpReading.ipBackUp
      (IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor)
      (fun rq n => n = rq.payload.val) (fun rd n => n = rd.bytes.val) true none headerReady where
  kept := fun rel => rel.kept
  arriveAt := fun now b rel hclk => operations.arrive now b rel hclk
  call := fun now q adm rel => ipNativeEvolvedRel_call_spec now q rel adm
  pull := fun now rel => ipNativeEvolvedRel_pull_spec now rel
  headerDecision := fun rq rel => by
    obtain ⟨o, ran⟩ := headerTotal rq rel
    have decision := layer_header_of_host ran
    refine ⟨o, _, decision, rel, decision, fun hd isNow => ?_⟩
    subst o
    obtain ⟨headerBound, least, _⟩ := IpLayerPads.header_shape (ipMem R MB) _ rq hd ran
    exact ⟨headerBound.trans (by decide), by rw [least]; exact Nat.zero_le _⟩
  header := fun rq rel => IpHeaderGuard.map (fun raw => by
    obtain ⟨o, header, ready, later, never⟩ := raw
    have decision := layer_header_of_host header
    refine ⟨o, _, decision, rel, decision, ?_, later, never⟩
    intro hd isReady
    subst o
    obtain ⟨headerBound, least, bytes⟩ := IpLayerPads.header_shape (ipMem R MB) _ rq hd header
    refine ⟨headerBound.trans (by decide), by rw [least]; exact Nat.zero_le _, ?_, (ready hd rfl).2⟩
    intro now clock out fits sized
    obtain ⟨next, out', events, wrapped, payload, live, atTime, onTime⟩ :=
      (ready hd rfl).1 now clock out fits sized
    have length := ip_wrap_length wrapped
    have noPadding : pad hd.least.val out'.val = out'.val :=
      pad_of_le (by rw [least]; exact Nat.zero_le _)
    refine ⟨next, out', events, wrapped, length, payload, ?_, ?_, atTime, onTime⟩
    · rw [noPadding]
      change out'.length = hd.requested.bytes.val
      change out.length - hd.len.val = rq.payload.val at sized
      rw [length, bytes]
      omega
    · simpa only [noPadding] using live) (operations.header rq rel)
  want := fun now rq rel => by
    obtain ⟨o, header⟩ := headerTotal rq rel
    exact ipNativeEvolvedRel_want_of_header now rq rel ⟨o, _, layer_header_of_host header⟩
  prepareAt := fun {_ l h} now rel hclk => by
    obtain ⟨offer, written, events, prepare, reached, atTime, ready, idle⟩ :=
      operations.prepare now rel hclk
    refine ⟨offer, written, events, prepare, reached, atTime, ?_, idle⟩
    intro hd offered
    subst offer
    have front := ip_prepare_some_front prepare
    have unsent := fun why => ipNativeEvolvedRel_prepared_unsent now why reached front
    have deferred := ipNativeEvolvedRel_prepared_deferred now hd.requested reached
    obtain ⟨timely, fitLarge⟩ := ready hd rfl
    have fits : IpNativePreparedFrameFits c₀ e4₀ g4 g6 six₀ ctor written (l ++ events) h := by
      by_cases small : written.host.config.mtu.val ≤ 1280
      · exact ipNativePreparedFrameFits_of_mtu_le_1280 small
      · exact fitLarge (by omega)
    have emit := fun input inputLength => ipNativeEvolvedRel_prepared_emit now input reached front fits inputLength
    obtain ⟨_, _, _, _, _, state, post⟩ := reached
    obtain ⟨candidate, read, empty, nonempty⟩ :=
      front_spec (ipMem R MB) written.host.icmp state.q.owed post.inv.owed
    have candidateEq := Library.ok_inj (read.symm.trans front)
    cases queue : state.q.owed with
    | nil => rw [empty queue] at candidateEq; cases candidateEq
    | cons frame rest =>
      obtain ⟨actual, actualEq, size, bounded, _, bytes, _, _⟩ := nonempty frame rest queue
      have same := Option.some.inj (actualEq.symm.trans candidateEq)
      refine ⟨same ▸ bounded.trans post.inv.icmpSizeMax, same ▸ size.trans bytes.symm,
        timely, ?_, (by simpa only [List.append_assoc] using unsent), deferred⟩
      intro input inputLength
      obtain ⟨next, output, more, wrote, nextRel, moreAt, moreTime⟩ := emit input inputLength
      exact ⟨next, output, more, wrote, (ip_emit_length wrote).trans inputLength,
        (by simpa only [List.append_assoc] using nextRel), moreAt, moreTime⟩
  unblocked := fun rel => ipNativeEvolvedRel_unblocked_spec rel
  wake := fun rel => ipNativeEvolvedRel_wake_spec rel

/-- The native IP specification uses the ordinary native laws and the admitted
protocol continuations. Header size and wrap length follow from the successful
native operations at any supported device MTU. -/
theorem ipNativeEvolvedRel_admittedClockSpec
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    (operations : IpNativeAdmittedOperations R MB c₀ e4₀ g4 g6 six₀ ctor) :
    IpAdmittedClockSpec R MB (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
      RfcFormIpReading.ipMaxPacketLen RfcFormIpReading.ipBack RfcFormIpReading.ipBackUp
      (IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor)
      (fun rq n => n = rq.payload.val) (fun rd n => n = rd.bytes.val) true none :=
  ipNativeEvolvedRel_admittedClockSpec_with_header_guard c₀ e4₀ g4 g6 six₀ ctor operations
    (fun rq rel => by
      obtain ⟨o, header, _⟩ := operations.header rq rel
      exact ⟨o, header⟩)

end NativeOrdinaryAndAdmitted

#print axioms IpNativeEvolvedRel.set_acquiring4_step
#print axioms ipNativeEvolvedRel_acquireStep
#print axioms ipNativeEvolvedRel_call_maxSizes
#print axioms ipNativeEvolvedRel_call_pathTooBig
#print axioms ipNativeEvolvedRel_call_spec
#print axioms ipNativeEvolvedRel_pull_spec
#print axioms ipNativeEvolvedRel_unblocked_spec
#print axioms ipNativeEvolvedRel_lower_progress
#print axioms ipNativeEvolvedInv_earliest_le_life
#print axioms ipNativeEvolvedInv_earliest_le_first_timeout
#print axioms ipNativeEvolvedRel_wake_spec
#print axioms ipNativeEvolvedRel_want_of_header
#print axioms ipNativeEvolvedRel_prepared_deferred
#print axioms ipNativeEvolvedRel_admittedClockSpec

end StackGlue.Poll

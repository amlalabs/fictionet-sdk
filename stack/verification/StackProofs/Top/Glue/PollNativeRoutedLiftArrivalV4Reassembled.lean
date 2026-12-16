import StackProofs.Top.Glue.PollNativeRoutedLiftArrival

/-! Routed RFC observation of native reassembled IPv4 Redirect completion. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerV4 IpLayerV6 IpLayerTop IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- A reached reassembly history and the native gathering state at synchronous
completion. The model holds the finished key, and the native gathering slot
has yet to run its completion call. -/
structure IpNativeRoutedReassemblyAt
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (r4 : List routes.Route4) (r6 : List routes.Route6)
    (s : StackDriven.IpState R MB) (l : List IpNativeRoutedEv) (h : List IpEv) (st : IpEvolvedState) : Prop where
  cfgBase : c = { st.settings c₀ with gateway4 := st.gateway4, gateway6 := c.gateway6 }
  addrs4Eq : st.addrs4 = e4
  routes4Eq : st.routes4 = r4
  routes6Eq : st.routes6 = r6
  runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀) l st
  gathering : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s { st.q with held := none }
  clean6 : IpNativeStaticRoutes6Clean r6 st.q.paths
  v6_entries : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) st.q.reasm
  kept : Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h
  now_eq : s.host.now.val = (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest l
  aged : st.q.aged = s.host.now.val

/-- The active reassembled Redirect records its exact internal routed event.
The caller's previously recorded fragment input remains the only lower input. -/
theorem ipNativeRoutedAt_reassembled_redirect_history
    {c₀ : Config} {e4₀ : List Cidr4} {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (atSt : IpNativeRoutedReassemblyAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    {rCfg : HostConfig} (hto : ∀ k0, timeout rCfg k0 = timeout (hostOf c e4 e6 st.groups4 st.groups6) k0)
    (hreasm : ReasmInv (ipMem R MB) rCfg s.reasm st.q.reasm)
    (now : U64) (atIdx : Usize) (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : (ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length) (hgath : (ss.val[atIdx.val]'hvl).phase = .Gathering)
    (hv4 : (ss.val[atIdx.val]'hvl).key.version = .V4) (k : Key) (r : Reassembly) (z : Zero)
    (hmem : (k, r) ∈ st.q.reasm) (hmatch : SlotMatches rCfg s.reasm.data_max.val bs atIdx.val (ss.val[atIdx.val]'hvl) k r)
    (htot_ne : (ss.val[atIdx.val]'hvl).total ≠ reasm.UNKNOWN) (hfin : Finished r (ss.val[atIdx.val]'hvl).total.val z)
    (hreasm_body : Reassembles r.fragments (ss.val[atIdx.val]'hvl).total.val
      (wire (slotDataBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).total.val)))
    (hredir_full : ∀ ecnVal,
      let body0 := wire (slotDataBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).total.val)
      let full := reassembledEcn4 z.header body0.length ecnVal ++ body0
      v4Protocol full = 1 ∧ 8 ≤ (payload4 full).length ∧ ChecksumVerifies (payload4 full) ∧ byteAt (payload4 full) 0 = 5) :
    let t := s.host.now.val
    let rfc := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    let reasmRest := st.q.reasm.filter (fun e => decide (e.1 ≠ k))
    ∃ s', RoutedReassembledRedirectPost c e4 e6 r4 r6 st.groups4 st.groups6 s { st.q with held := none } now t atIdx k s' ∧
      ((∃ w link, s'.host = s.host ∧
        Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q
          (.completeReasm4 k w link .none) { st.q with reasm := reasmRest, held := none }) ∨
      ∃ w link sender msg act paths owed sg,
        RoutedRedirect4Post c e4 e6 r4 r6 st.groups4 st.groups6 { s with reasm := s'.reasm }
          { st.q with reasm := reasmRest, held := none } t w link sender msg s'.host act paths owed sg ∧
        let ev := IpNativeRoutedEv.routedRedirect4 t (some k) w link act sg
        let next := { st with q := { st.q with paths := paths, owed := owed, reasm := reasmRest, held := none } }
        IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ [ev]) h next ∧
        rfc.At t [ev] ∧ OnTime rfc l [ev] t t) := by
  dsimp only
  let ready := { st with q := { st.q with held := none } }
  have reachedConfig : ready.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
    change st.hostConfig c₀ = _
    unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
    rw [atSt.addrs4Eq]
    exact hostsOfConfig_now atSt.cfgBase atSt.gathering.six
  have prefixInit : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st :=
    runs_start_imp (fun _ hi =>
      ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) atSt.runs
  have heldKey : st.q.held = some k := (ipNativeRoutedRuns_specInv prefixInit).2 k r _ z hmem hfin
  obtain ⟨s', post, result⟩ := native_v4_reassembled_redirect_routed_step
    reachedConfig atSt.routes4Eq atSt.routes6Eq rfl atSt.gathering hns hto hreasm
    now atIdx hat ss bs hss hbs hvl hgath hv4 k r z hmem hmatch htot_ne hfin hreasm_body hredir_full
  refine ⟨s', post, ?_⟩
  rcases result with silent | ⟨w, link, sender, msg, act, paths, owed, sg, routed, step⟩
  · obtain ⟨w, link, unchanged, silentStep⟩ := silent
    have before : { st.q with held := some k } = st.q := by
      rw [← heldKey]
    change Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices { st.q with held := some k }
      (.completeReasm4 k w link .none)
      { st.q with reasm := st.q.reasm.filter (fun e => decide (e.1 ≠ k)), held := none } at silentStep
    exact Or.inl ⟨w, link, unchanged, before ▸ silentStep⟩
  refine Or.inr ⟨w, link, sender, msg, act, paths, owed, sg, routed, ?_⟩
  let t := s.host.now.val
  let rfc := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  let ev := IpNativeRoutedEv.routedRedirect4 t (some k) w link act sg
  let next := { st with q := { st.q with
    paths := paths
    owed := owed
    reasm := st.q.reasm.filter (fun e => decide (e.1 ≠ k))
    held := none } }
  have stepNext : IpNativeRoutedStep c₀ st ev next := by
    obtain ⟨entry, total, zero, payload, ecn, paths', owed', member, version, finished, fits, reassembles,
      ecnExact, wireEq, linkEq, protocol, accepted, recv, route, answer, rerouted, keepV6, stateEq⟩ := step
    refine ⟨entry, total, zero, payload, ecn, paths', owed', member, version, finished, fits, reassembles,
      ecnExact, wireEq, linkEq, protocol, accepted, recv, route, answer, rerouted, keepV6, ?_⟩
    simpa only [next, ready, heldKey, reduceCtorEq, ↓reduceIte] using stateEq
  have actualInv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' next.q := by
    rw [post.state_fields]
    exact routed.inv
  have runs := atSt.runs.snoc stepNext
  have init : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev]) next :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) runs
  have observations : Kept rfc RfcFormIpReading.ipReading (l ++ [ev]) h := by
    have kept := kept_native_routed_append (xs := []) init atSt.kept
      (by simp [ev, ipNativeRoutedBelow, tookBelow])
      (by simp [ev, ipNativeRoutedAbove, tookAbove])
      (by simp [ev, ipNativeRoutedUp, ups])
      (by simp [ev, ipNativeRoutedDown, downs])
    simpa only [List.append_nil] using kept
  have clean : IpNativeStaticRoutes6Clean r6 next.q.paths := by
    have before : IpNativeStaticRoutes6Clean st.routes6 st.q.paths := by
      rw [atSt.routes6Eq]
      exact atSt.clean6
    have after := ipNativeRoutedStep_preserves_routes6Clean stepNext before (by
      intro e no
      dsimp only [ev] at no
      cases no)
    simpa only [next, atSt.routes6Eq] using after
  have latest : s'.host.now.val = rfc.latest (l ++ [ev]) := by
    rw [post.now_kept, IpLayerTop.latest_append, latest_singleton_some rfc ev t rfl, ← atSt.now_eq]
    exact (Nat.max_self _).symm
  have reached : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ [ev]) h next :=
    { cfgBase := atSt.cfgBase
      addrs4Eq := atSt.addrs4Eq
      routes4Eq := atSt.routes4Eq
      routes6Eq := atSt.routes6Eq
      runs := runs
      inv := actualInv
      clean6 := clean
      v6_entries := reasmV6Inv_filter atSt.v6_entries _
      kept := observations
      now_eq := latest
      aged := by rw [post.now_kept]; exact atSt.aged }
  have timed : rfc.At t [ev] := by
    intro e member time when
    rw [List.mem_singleton] at member
    subst e
    exact (Option.some.inj when).symm
  have mtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  exact ⟨reached, timed, ipNativeRouted_onTime_of_runs prefixInit
    (fun key entry member _ => atSt.gathering.sound key entry member) reached.runsInit
    reached.inv.heldNone (fun frame member => by rw [← mtu]; exact reached.inv.owedWire frame member) timed⟩

/-- The silent native completion closes the same held history, preserving
the returned reassembly table without adding a new input observation. -/
theorem ipNativeRoutedAt_reassembled_silent_history
    {c₀ : Config} {e4₀ : List Cidr4} {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s s' : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    {now : U64} {atIdx : Usize} {k : Key} {w : List UInt8} {link : StackBoundary.LinkCast}
    (atSt : IpNativeRoutedReassemblyAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (post : RoutedReassembledRedirectPost c e4 e6 r4 r6 st.groups4 st.groups6 s { st.q with held := none }
      now s.host.now.val atIdx k s')
    (sameHost : s'.host = s.host)
    (completed : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q (.completeReasm4 k w link .none)
      { st.q with reasm := st.q.reasm.filter (fun e => decide (e.1 ≠ k)), held := none }) :
    let ev := IpNativeRoutedEv.evolved (.normal (.completeReasm4 k w link .none))
    let next := { st with q := { st.q with
      reasm := st.q.reasm.filter (fun e => decide (e.1 ≠ k))
      held := none } }
    let rfc := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    let t := s.host.now.val
    IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ [ev]) h next ∧
    rfc.At t [ev] ∧ OnTime rfc l [ev] t t := by
  dsimp only
  let ev := IpNativeRoutedEv.evolved (.normal (.completeReasm4 k w link .none))
  let rest := st.q.reasm.filter (fun e => decide (e.1 ≠ k))
  let next := { st with q := { st.q with reasm := rest, held := none } }
  let rfc := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  let t := s.host.now.val
  have actualInv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' next.q := by
    rcases post.outcome with ⟨_, _, _, _, inv, _⟩ | ⟨_, _, _, _, _, _, _, _, redirect, _, _⟩
    · exact inv
    · have final := redirect.inv
      obtain ⟨cfg, timeoutEq, reasm⟩ := final.reasm
      have count : s'.reasm.count = s.reasm.count :=
        UScalar.eq_of_val_eq (final.slotsFrozen.symm.trans atSt.gathering.slotsFrozen)
      have dataMax : s'.reasm.data_max = s.reasm.data_max :=
        UScalar.eq_of_val_eq (Option.some.inj (final.reassemblyData4.symm.trans atSt.gathering.reassemblyData4))
      have holding : s'.reasm.holding = s.reasm.holding :=
        final.holdNone.trans (count.trans atSt.gathering.holdNone.symm)
      rw [post.state_fields, sameHost]
      exact atSt.gathering.with_reasm_eq timeoutEq s'.reasm rest reasm count dataMax holding
        (fun key entry member => atSt.gathering.sound key entry (List.mem_filter.mp member).1)
        (fun src dst protocol id entry member =>
          atSt.gathering.v4Live src dst protocol id entry (List.mem_filter.mp member).1)
  have step : IpNativeRoutedStep c₀ st ev next := by
    refine ⟨next.q, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 ?_, rfl⟩
    change Whole.Step (st.hostConfig c₀) ipChoices st.q _ next.q
    have cfg : st.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
      unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
      rw [atSt.addrs4Eq]
      exact hostsOfConfig_now atSt.cfgBase atSt.gathering.six
    rw [cfg]
    exact completed
  have runs := atSt.runs.snoc step
  have startToInit (state : IpEvolvedState) (start : ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor state) :
      ipEvolvedStart c₀ e4₀ g4 g6 six₀ (fun _ => True) state :=
    ⟨start.1, start.2.1, start.2.2.1, start.2.2.2.1, start.2.2.2.2.1, start.2.2.2.2.2.1, trivial⟩
  have prefixInit : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st := runs_start_imp startToInit atSt.runs
  have init : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev]) next := runs_start_imp startToInit runs
  have observations : Kept rfc RfcFormIpReading.ipReading (l ++ [ev]) h := by
    have kept := kept_native_routed_append (xs := []) init atSt.kept
      (by simp [ev, ipNativeRoutedBelow, ipEvolvedBelow, tookBelow, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [ev, ipNativeRoutedAbove, ipEvolvedAbove, tookAbove, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [ev, ipNativeRoutedUp, ipEvolvedUp, ups, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [ev, ipNativeRoutedDown, ipEvolvedDown, downs, Whole.whole, Machines.Rfc.ofSteps])
    simpa only [List.append_nil] using kept
  have timed : rfc.At t [ev] := by
    intro e member time when
    rw [List.mem_singleton] at member
    subst e
    cases when
  have latest : s'.host.now.val = rfc.latest (l ++ [ev]) := by
    rw [sameHost, IpLayerTop.latest_append, latest_singleton_none _ _ rfl, ← atSt.now_eq, Nat.max_zero]
  have reached : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ [ev]) h next :=
    { cfgBase := atSt.cfgBase
      addrs4Eq := atSt.addrs4Eq
      routes4Eq := atSt.routes4Eq
      routes6Eq := atSt.routes6Eq
      runs := runs
      inv := actualInv
      clean6 := atSt.clean6
      v6_entries := reasmV6Inv_filter atSt.v6_entries _
      kept := observations
      now_eq := latest
      aged := by rw [sameHost]; exact atSt.aged }
  have mtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  exact ⟨reached, timed, ipNativeRouted_onTime_of_runs prefixInit
    (fun key entry member _ => atSt.gathering.sound key entry member) init
    reached.inv.heldNone (fun frame member => by rw [← mtu]; exact reached.inv.owedWire frame member) timed⟩

end StackGlue.Poll

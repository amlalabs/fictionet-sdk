import StackProofs.Top.Glue.PollNativeUnifiedIpPrepared

/-! The native emit of an owed frame, with the frame and the queue it leaves. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerPmtu IpLayerPathReport IpLayerV4 IpLayerV6 IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerSix IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private theorem unified_forall₂_snoc {α β : Type} {P : α → β → Prop}
    {xs : List α} {ys : List β} {x : α} {y : β}
    (h : List.Forall₂ P xs ys) (hxy : P x y) : List.Forall₂ P (xs ++ [x]) (ys ++ [y]) := by
  induction h with
  | nil => exact .cons hxy .nil
  | cons hab _ ih => exact .cons hab ih

/-- The frame that leaves is the head of the owed queue: its octets, its stored
next hop and its Type of Service. The queue then holds only the rest. -/
theorem ipNativeUnifiedAt_owed_emit
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {state : IpEvolvedState}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv}
    {hd : layer.Header (Frame U32)} (now : U64) (out : Slice U8)
    (related : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h state)
    (front : icmp.Icmp.front (ipMem R MB) s.host.icmp = ok (some hd))
    (fits : IpNativeUnifiedPreparedFrameFits c₀ e4₀ g4 g6 six₀ ctor s l h)
    (length : out.length = hd.len.val) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    let eff := max (Machines.callTime now) s.host.now.val
    ∃ frame rest s' out' keep4 keep6 after,
      state.q.owed = frame :: rest ∧
      (ipTakes R MB).LayerInst.emit s now out = ok (s', out') ∧
      out'.length = hd.len.val ∧
      RfcFormIpReading.ipReading.down (.unit hd.requested out'.val) (.frame frame) ∧
      IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s'
        (l ++ [.evolved (.configuredOut eff frame), .evolved (.normal (.age eff keep4 keep6))])
        (h ++ [.down (.unit hd.requested out'.val)]) after ∧
      after.q.owed = rest ∧
      r.At (r.clock l now)
        [.evolved (.configuredOut eff frame), .evolved (.normal (.age eff keep4 keep6))] ∧
      OnTime r l [.evolved (.configuredOut eff frame), .evolved (.normal (.age eff keep4 keep6))]
        (r.clock l now) (r.clock l now) := by
  intro r eff
  let stSh : IpEvolvedState := { state with q := withShadowQSix state.q s.host.six e6 }
  have hHeldEq : state.q.six.held = stSh.q.six.held := related.inv.six.held
  have hDefEq : state.q.six.defaultRouter = stSh.q.six.defaultRouter := by
    change state.q.six.defaultRouter = (shadowQSixOf e6 s.host.six).defaultRouter
    unfold Whole.Six.defaultRouter shadowQSixOf
    rw [related.inv.six.gateway, related.inv.six.router]
  have hCfgSh : stSh.hostConfig c₀ = state.hostConfig c₀ :=
    (IpEvolvedState.hostConfig_withSix c₀ stSh state.q.six hHeldEq hDefEq).symm
  obtain ⟨sSh', out', frame, keep4, keep6, afterSh, ranSh, sized, hdown, step1Sh, stepAgeSh,
      invSh', hRoutesSh', hReasmSh', hNowSh', hAgedSh'⟩ :=
    ipNativeRoutedInv_prepared_emit (st := stSh) now out related.cfgBase related.addrs4Eq
      related.inv.shadowRouted front length (fun fr rest hq h6 => by
        rw [hCfgSh]; exact fits related fr rest hq h6)
  have ran : (ipTakes R MB).LayerInst.emit s now out =
      ok ({ s with host := { s.host with now := sSh'.host.now, icmp := sSh'.host.icmp } }, out') := by
    obtain ⟨s', ranReal, hSix', hLim', hShEq'⟩ :=
      sixLim_transport_swap (f := fun s0 => (ipTakes R MB).LayerInst.emit s0 now out)
        (fun s0 x lim => ip_layer_emit_sixLim (ipMem R MB) s0 now out x lim) ranSh
    have hEqS' : s' = { s with host := { s.host with now := sSh'.host.now, icmp := sSh'.host.icmp } } := by
      have h1 : (ipTakes R MB).LayerInst.emit s now out = ok (s', out') := ranReal
      change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit (ipMem R MB) s now out = _ at h1
      unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit at h1
      obtain ⟨eff, _, htk⟩ := host_tick_val (ipMem R MB) s.host now
      rw [htk.run, bind_ok, htk.host_eq] at h1
      obtain ⟨⟨ic', o'⟩, hpop, hfin⟩ := Library.bind_ok_inv h1
      have hState : { s with host := { s.host with now := eff, icmp := ic' } } = s' :=
        congrArg Prod.fst (Library.ok_inj hfin)
      rw [← hState] at hShEq' ⊢
      have hNowEq : eff = sSh'.host.now := congrArg (·.host.now) hShEq'
      have hIcmpEq : ic' = sSh'.host.icmp := congrArg (·.host.icmp) hShEq'
      rw [hNowEq, hIcmpEq]
    rw [← hEqS']; exact ranReal
  let s' : StackDriven.IpState R MB :=
    { s with host := { s.host with now := sSh'.host.now, icmp := sSh'.host.icmp } }
  have hShMatch : withShadowSix s' e6 = sSh' := by
    obtain ⟨s1, ran1, hSix1, _, hShEq1⟩ :=
      sixLim_transport_swap (f := fun s0 => (ipTakes R MB).LayerInst.emit s0 now out)
        (fun s0 x lim => ip_layer_emit_sixLim (ipMem R MB) s0 now out x lim) ranSh
    have hEq1 : s1 = s' := (Prod.mk.inj (Library.ok_inj (ran1.symm.trans ran))).1
    rw [← hEq1]; exact hShEq1
  have ⟨hSix1, step1⟩ := ipNativeRoutedStep_lift_six (ev := .evolved (.configuredOut _ frame))
    trivial hHeldEq hDefEq step1Sh
  have ⟨hSix2, stepAge⟩ := ipNativeRoutedStep_lift_six (ev := .evolved (.normal (.age _ keep4 keep6)))
    (by simp [IpNativeRoutedEv.PreservesSix, IpEvolvedEv.PreservesSix, Whole.Ev.Reconfig])
    (hHeldEq.trans (congrArg Whole.Six.held hSix1.symm))
    (hDefEq.trans (congrArg Whole.Six.defaultRouter hSix1.symm)) stepAgeSh
  let effVal := max (Machines.callTime now) s.host.now.val
  let ev : IpNativeRoutedEv := .evolved (.configuredOut effVal frame)
  let ageEvent : IpNativeRoutedEv := .evolved (.normal (.age effVal keep4 keep6))
  let after : IpEvolvedState := { afterSh with q := { afterSh.q with six := state.q.six } }
  have hRuns : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀)
      (l ++ [ev, ageEvent]) after := by
    rw [show l ++ [ev, ageEvent] = (l ++ [ev]) ++ [ageEvent] by simp]
    exact (related.runs.snoc step1).snoc stepAge
  have hRunsInit : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev, ageEvent]) after :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩)
      hRuns
  have effClock : effVal = r.clock l now := by
    rw [show r.clock l now = max (Machines.callTime now) (r.latest l) by rfl, ← related.now_eq]
  have hAt : r.At (r.clock l now) [ev, ageEvent] := by
    intro event member t timedEvent
    rcases List.mem_cons.mp member with rfl | member
    · change some effVal = some t at timedEvent
      exact (Option.some.inj timedEvent).symm.trans effClock
    · obtain rfl := List.mem_singleton.mp member
      change some effVal = some t at timedEvent
      exact (Option.some.inj timedEvent).symm.trans effClock
  have hB : [ev, ageEvent].flatMap (ipNativeRoutedBelow c₀) = [] := rfl
  have hA : [ev, ageEvent].flatMap (ipNativeRoutedAbove c₀) = [] := rfl
  have hU : [ev, ageEvent].flatMap (ipNativeRoutedUp c₀) = [] := rfl
  have hD : [ev, ageEvent].flatMap (ipNativeRoutedDown c₀) = [.frame frame] := rfl
  have hKept : Kept r RfcFormIpReading.ipReading (l ++ [ev, ageEvent])
      (h ++ [.down (.unit hd.requested out'.val)]) := by
    refine ⟨⟨_, hRunsInit⟩, ?_, ?_, ?_, ?_⟩
    · simpa [tookBelow_append, tookBelow, r, ipNativeRoutedRfc, Machines.Rfc.ofSteps,
        hB, List.flatMap_append] using related.kept.below
    · simpa [tookAbove_append, tookAbove, r, ipNativeRoutedRfc, Machines.Rfc.ofSteps,
        hA, List.flatMap_append] using related.kept.above
    · simpa [Machines.Rfc.madeUp, ups_append, ups, Ev.asUp, List.filterMap_cons, List.filterMap_nil,
        r, ipNativeRoutedRfc, Machines.Rfc.ofSteps, hU, List.flatMap_append] using related.kept.up
    · simpa [Machines.Rfc.madeDown, downs_append, downs, Ev.asDown, List.filterMap_cons,
        List.filterMap_nil, r, ipNativeRoutedRfc, Machines.Rfc.ofSteps, hD, List.flatMap_append] using
        unified_forall₂_snoc related.kept.down hdown
  have hInvUni' : IpNativeUnifiedInv c e4 e6 r4 r6 state.groups4 state.groups6 s' after.q :=
    related.inv.of_shadowStep (s' := s') (qSh' := afterSh.q) rfl rfl (hSix2.trans hSix1) (hShMatch.symm ▸ invSh')
  have hMtu : c.mtu = c₀.mtu := by rw [related.cfgBase]
  have first : state.q.owed = frame :: state.q.owed.tail := by
    obtain ⟨⟨rest, queue, _⟩, _⟩ := step1Sh
    change state.q.owed = frame :: rest at queue
    rw [queue]; rfl
  have left : after.q.owed = state.q.owed.tail := by
    obtain ⟨⟨⟨_, _, ⟨_, _, aged⟩, stateEq⟩, _⟩, _⟩ := stepAgeSh
    change afterSh.q.owed = _
    rw [stateEq, aged]
    rfl
  refine ⟨frame, state.q.owed.tail, s', out', keep4, keep6, after, first, ran, sized.trans length, hdown,
    ?_, left, hAt, ?_⟩
  · obtain ⟨⟨⟨_, _, _, stateEq⟩, _⟩, _⟩ := stepAgeSh
    have hShape : afterSh = { stSh with q := afterSh.q } := by
      rw [stateEq]
    exact {
      cfgBase := by show c = { afterSh.settings c₀ with gateway4 := afterSh.gateway4, gateway6 := c.gateway6 }
                    rw [hShape]; exact related.cfgBase
      addrs4Eq := by show afterSh.addrs4 = e4; rw [hShape]; exact related.addrs4Eq
      routes4Eq := by show afterSh.routes4 = r4; rw [hShape]; exact related.routes4Eq
      routes6Eq := by show afterSh.routes6 = r6; rw [hShape]; exact related.routes6Eq, places := related.places.kept (by keeps_places)
      runs := hRuns
      inv := by show IpNativeUnifiedInv c e4 e6 r4 r6 afterSh.groups4 afterSh.groups6 s' after.q
                rw [hShape]; exact hInvUni'
      noStale4 := related.noStale4.imp id (fun hns e hm hv4 => hns e (hRoutesSh' ▸ hm) hv4)
      clean6 := related.clean6.of_same_routes hRoutesSh'
      lt1280NoV6 := related.lt1280NoV6
      v6_entries := by show ReasmV6Inv _ afterSh.q.reasm; rw [hReasmSh']; exact related.v6_entries
      kept := hKept
      control := related.control.after (.snoc (log := [_]) (.snoc (log := []) (.nil rfl) step1) stepAge)
      left := related.left.append (by simp)
      noRedirect := related.noRedirect_after
      hops := related.hops_after (.snoc (log := [_]) (.snoc (log := []) (.nil rfl) step1) stepAge)
      errors := related.errors_after
      now_eq := by
        change sSh'.host.now.val = r.latest (l ++ [ev, ageEvent])
        have hLatest : r.latest [ev, ageEvent] = effVal := by
          change r.latest ([ev] ++ [ageEvent]) = _
          rw [IpLayerTop.latest_append, latest_singleton_some _ _ _ rfl,
            latest_singleton_some _ _ _ rfl, Nat.max_self]
        rw [IpLayerTop.latest_append, hLatest, hNowSh', ← related.now_eq]
        exact (Nat.max_eq_right (Nat.le_max_right _ _)).symm
      aged := by show afterSh.q.aged = sSh'.host.now.val; rw [hAgedSh', hNowSh'] }
  · exact ipNativeRouted_onTime_of_runs related.runsInit
      (fun k a member _ => related.inv.shadowRouted.sound k a member) hRunsInit invSh'.heldNone
      (invSh'.owedFits hMtu) hAt

#print axioms ipNativeUnifiedAt_owed_emit

end StackGlue.Poll

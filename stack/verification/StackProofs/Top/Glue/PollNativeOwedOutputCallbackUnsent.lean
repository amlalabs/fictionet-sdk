import StackProofs.Top.Glue.PollNativeUnifiedIpPrepared

/-! The native drop of an owed frame: no frame leaves. -/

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

/-- A dropped head writes nothing: the log gets the drop, the history gets the
refused request and no frame, and the queue holds only the rest. -/
theorem ipNativeUnifiedAt_owed_unsent
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {state : IpEvolvedState}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv}
    {hd : layer.Header (Frame U32)} (now : U64) (why : SendRefusal)
    (related : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h state)
    (front : icmp.Icmp.front (ipMem R MB) s.host.icmp = ok (some hd)) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ frame rest s' next,
      state.q.owed = frame :: rest ∧
      (ipTakes R MB).LayerInst.unsent s now why = ok s' ∧
      RfcFormIpReading.ipReading.down (.request hd.requested)
        (.request frame.nextHop frame.bytes.length frame.tos) ∧
      IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s'
        (l ++ [.evolved (.configuredOutUnsent frame (RfcFormIpReading.ipSendRefusalOf why))])
        (h ++ [.down (.request hd.requested), .unsent why]) next ∧
      next.q.owed = rest ∧
      r.At (r.clock l now) [.evolved (.configuredOutUnsent frame (RfcFormIpReading.ipSendRefusalOf why))] ∧
      OnTime r l [.evolved (.configuredOutUnsent frame (RfcFormIpReading.ipSendRefusalOf why))]
        (r.clock l now) (r.clock l now) := by
  intro r
  let stSh : IpEvolvedState := { state with q := withShadowQSix state.q s.host.six e6 }
  have hHeldEq : state.q.six.held = stSh.q.six.held := related.inv.six.held
  have hDefEq : state.q.six.defaultRouter = stSh.q.six.defaultRouter := by
    change state.q.six.defaultRouter = (shadowQSixOf e6 s.host.six).defaultRouter
    unfold Whole.Six.defaultRouter shadowQSixOf
    rw [related.inv.six.gateway, related.inv.six.router]
  obtain ⟨sSh', frame, nextSh, ranSh, hreq, stepSh, invSh', hRoutes', hReasm', hNow', hAged'⟩ :=
    ipNativeRoutedInv_prepared_unsent (st := stSh) now why related.cfgBase related.inv.shadowRouted front
  obtain ⟨s', ran, hSix', hLim', hShEq'⟩ :=
    sixLim_transport_state (f := fun s0 => (ipTakes R MB).LayerInst.unsent s0 now why)
      (fun s0 x lim => ip_layer_unsent_sixLim (ipMem R MB) s0 now why x lim) ranSh
  have ⟨hSixStep, step⟩ := ipNativeRoutedStep_lift_six
    (ev := .evolved (.configuredOutUnsent frame (RfcFormIpReading.ipSendRefusalOf why)))
    trivial hHeldEq hDefEq stepSh
  let ev : IpNativeRoutedEv :=
    .evolved (.configuredOutUnsent frame (RfcFormIpReading.ipSendRefusalOf why))
  let next : IpEvolvedState := { nextSh with q := { nextSh.q with six := state.q.six } }
  have hRuns := related.runs.snoc step
  have hRunsInit : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev]) next :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩)
      hRuns
  have hAt : r.At (r.clock l now) [ev] := fun x hx _ ht => by
    simp only [List.mem_singleton] at hx; subst hx; cases ht
  have hKept : Kept r RfcFormIpReading.ipReading (l ++ [ev])
      (h ++ [.down (.request hd.requested), .unsent why]) := by
    refine ⟨⟨_, hRunsInit⟩, ?_, ?_, ?_, ?_⟩
    · simpa [tookBelow_append, tookBelow, r, ipNativeRoutedRfc, Machines.Rfc.ofSteps,
        ipNativeRoutedBelow, ipEvolvedBelow, ev, RfcFormIpReading.ipReading, List.flatMap_append]
        using congrArg (· ++ [Whole.Below.unsent (RfcFormIpReading.ipSendRefusalOf why)]) related.kept.below
    · simpa [tookAbove_append, tookAbove, r, ipNativeRoutedRfc, Machines.Rfc.ofSteps,
        ipNativeRoutedAbove, ipEvolvedAbove, ev, List.flatMap_append] using related.kept.above
    · simpa [Machines.Rfc.madeUp, ups_append, ups, Ev.asUp, List.filterMap_cons, List.filterMap_nil,
        r, ipNativeRoutedRfc, Machines.Rfc.ofSteps, ipNativeRoutedUp, ipEvolvedUp, ev,
        List.flatMap_append] using related.kept.up
    · simpa [Machines.Rfc.madeDown, downs_append, downs, Ev.asDown, List.filterMap_cons,
        List.filterMap_nil, r, ipNativeRoutedRfc, Machines.Rfc.ofSteps, ipNativeRoutedDown,
        ipEvolvedDown, ev, List.flatMap_append] using unified_forall₂_snoc related.kept.down hreq
  have hInvUni' : IpNativeUnifiedInv c e4 e6 r4 r6 state.groups4 state.groups6 s' next.q :=
    related.inv.of_shadowStep (s' := s') (qSh' := nextSh.q) hSix' hLim' hSixStep (hShEq'.symm ▸ invSh')
  have hNowEq : s'.host.now = s.host.now := (congrArg (·.host.now) hShEq').trans hNow'
  have hRedirEq : redirOf s'.host = redirOf s.host := by
    have h1 : redirOf (withShadowSix s' e6).host = redirOf sSh'.host :=
      congrArg (fun x => redirOf x.host) hShEq'
    have h2 : redirOf sSh'.host = redirOf s.host := by
      change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent (ipMem R MB) (withShadowSix s e6) now why = _ at ranSh
      unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent at ranSh
      obtain ⟨ic', _, hfin⟩ := Library.bind_ok_inv ranSh
      have hEq : { withShadowSix s e6 with host := { (withShadowSix s e6).host with icmp := ic' } } = sSh' := Library.ok_inj hfin
      rw [← hEq]
      rfl
    exact h1.trans h2
  have hMtu : c.mtu = c₀.mtu := by rw [related.cfgBase]
  obtain ⟨⟨rest, queue, _, _, stateEq⟩, _⟩ := stepSh
  change state.q.owed = frame :: rest at queue
  have hShape : nextSh = { stSh with q := nextSh.q } := by
    rw [stateEq]
  refine ⟨frame, rest, s', next, queue, ran, hreq, {
    cfgBase := by show c = { nextSh.settings c₀ with gateway4 := nextSh.gateway4, gateway6 := c.gateway6 }
                  rw [hShape]; exact related.cfgBase
    addrs4Eq := by show nextSh.addrs4 = e4; rw [hShape]; exact related.addrs4Eq
    routes4Eq := by show nextSh.routes4 = r4; rw [hShape]; exact related.routes4Eq
    routes6Eq := by show nextSh.routes6 = r6; rw [hShape]; exact related.routes6Eq, places := related.places.kept (by keeps_places)
    runs := hRuns
    inv := by show IpNativeUnifiedInv c e4 e6 r4 r6 nextSh.groups4 nextSh.groups6 s' next.q
              rw [hShape]; exact hInvUni'
    noStale4 := related.noStale4.imp id (fun hns e hm hv4 => by
      rw [hRedirEq]; exact hns e (hRoutes' ▸ hm) hv4)
    clean6 := related.clean6.of_same_routes hRoutes'
    lt1280NoV6 := fun hLt => by rw [hSix']; exact related.lt1280NoV6 hLt
    v6_entries := by show ReasmV6Inv _ nextSh.q.reasm; rw [hReasm']; exact related.v6_entries
    kept := hKept
    control := related.control.step step
    left := related.left.append (by simp)
    noRedirect := related.noRedirect_after hRedirEq.trans
    hops := related.hops_step step
    errors := related.errors_after
    now_eq := by
      rw [hNowEq, related.now_eq, IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero]
    aged := by show nextSh.q.aged = s'.host.now.val; rw [hAged', hNowEq]; exact related.aged }, by show nextSh.q.owed = rest; rw [stateEq], hAt,
    ipNativeRouted_onTime_of_runs related.runsInit
      (fun k a member _ => related.inv.shadowRouted.sound k a member) hRunsInit invSh'.heldNone
      (invSh'.owedFits hMtu) hAt⟩

#print axioms ipNativeUnifiedAt_owed_unsent

end StackGlue.Poll

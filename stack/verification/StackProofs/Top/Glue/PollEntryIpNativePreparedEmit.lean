import StackProofs.Top.Glue.PollEntryIpNativeMinMtuCompat

/-! Replay the prepared ICMP wire output at the clock written by native emit. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open fictionet_interface_packets (Frame)
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

theorem IpNativeEvolvedInv.with_now {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeEvolvedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) {now' : U64}
    (hle : s.host.now.val ≤ now'.val) (hlt : now'.val < U64.max) :
    IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := { s.host with now := now' } } q :=
  { h with
    pmax := h.pmax.frame rfl rfl rfl
    routeCache := h.routeCache.advance_now hle
    limitLeNow := le_trans h.limitLeNow hle
    nowBelowMax := hlt
    ident4Clock := h.ident4Clock.advance hle
    ident4Deadline := le_trans h.ident4Deadline (Nat.add_le_add_right hle _)
    sent4Ids := h.sent4Ids.advance hle
    agedLe := le_trans h.agedLe hle }

theorem IpNativeEvolvedInv.age_step {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeEvolvedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) (t : Nat)
    (after : q.aged ≤ t) (by_now : t ≤ s.host.now.val) :
    ∃ keep4 keep6 qa,
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.age t keep4 keep6) qa ∧
      IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s qa ∧
      qa = { q with pmtu4 := qa.pmtu4, paths := { q.paths with paths := qa.paths.paths },
                    aged := t } := by
  obtain ⟨entries4, view4, cache4, floor4, times4⟩ := h.pmtu4
  obtain ⟨entries6, view6, count6, paths6, table6⟩ := h.pmtu
  let keep4 := IpLayerPmtu.keep4At entries4 t s.host.config.path_mtu_expiry_ms.1
  let keep6 := IpLayerPmtu.keep6At t s.host.config.path_mtu_expiry_ms.2
  let qa : Whole.State :=
    { q with pmtu4 := Whole.Pmtu4Cache.keep q.pmtu4 keep4
             paths := { q.paths with paths := q.paths.paths.filter keep6 }
             aged := t }
  have floor6 : 300000 ≤ s.host.config.path_mtu_expiry_ms.2.val := by
    have := h.expiry6Min; rw [← h.cfgEq] at this; exact this
  have hAged : Whole.Aged q t keep4 keep6 qa :=
    ⟨fun i hdrop hsome => IpLayerPmtu.keep4At_dropped cache4 times4 i hdrop hsome,
     fun e he hdrop => IpLayerPmtu.keep6At_dropped floor6 _ 0 e (paths6 ▸ he) hdrop, rfl⟩
  refine ⟨keep4, keep6, qa, hAged, { h with
    pmax := h.pmax.frame rfl rfl rfl
    paths := by
      obtain ⟨failed, shape, routes, redirect⟩ := h.paths
      exact ⟨failed, fun e he => shape e (List.mem_of_mem_filter he), routes, redirect⟩
    agedLe := by_now
    pmtu := ⟨entries6, view6, count6, by
      change q.paths.paths.filter keep6 = _
      rw [paths6]; exact (IpLayerPmtu.pmtuPaths_held6_age after _).symm, table6⟩
    pmtu4 := ⟨entries4, view4, by
      change IpLayerPmtu.estimates4 (Whole.Pmtu4Cache.keep q.pmtu4 keep4) = _
      rw [IpLayerPmtu.estimates4_keep, cache4]; exact (IpLayerPmtu.ipv4CacheAtN_age after _ _ _).symm,
      floor4, IpLayerPmtu.times4_later after times4⟩ }, rfl⟩

/-- The returned queue head fits the current IPv6 link and selected path limits. -/
def IpNativePreparedFrameFits
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    (s : StackDriven.IpState R MB) (l : List IpEvolvedEv) (h : List IpEv) : Prop :=
  ∀ {c e4 e6 r4 r6 state}, IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h state →
    ∀ frame rest, state.q.owed = frame :: rest →
      (decide (frame.bytes.length ≥ 40 ∧ byteAt frame.bytes 0 / 16 = 6) = true →
        let cfg := state.q.cfg6 (state.hostConfig c₀ g4 g6)
        frame.bytes.length ≤ cfg.mtu6 ∧ frame.bytes.length ≤ state.q.paths.sendLimit cfg (Whole.key6 frame.bytes))

/-- Consume the exact prepared head and record its actual emitted bytes. -/
theorem ipNativeEvolvedRel_prepared_emit
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {hd : layer.Header (Frame U32)} (now : U64) (out : Slice U8)
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (front : icmp.Icmp.front (ipMem R MB) s.host.icmp = ok (some hd))
    (fits : IpNativePreparedFrameFits c₀ e4₀ g4 g6 six₀ ctor s l h)
    (length : out.length = hd.len.val) :
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ s' out' es, (ipTakes R MB).LayerInst.emit s now out = ok (s', out') ∧
      IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es)
        (h ++ [.down (.unit hd.requested out'.val)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  intro r
  obtain ⟨c, e4, e6, r4, r6, state, related⟩ := rel
  obtain ⟨candidate, read, empty, nonempty⟩ :=
    front_spec (ipMem R MB) s.host.icmp state.q.owed related.inv.owed
  have candidateEq := Library.ok_inj (read.symm.trans front)
  cases queue : state.q.owed with
  | nil => rw [empty queue] at candidateEq; cases candidateEq
  | cons frame rest =>
    obtain ⟨actual, actualEq, size, _, hop, _, tos, _⟩ := nonempty frame rest queue
    cases Option.some.inj (actualEq.symm.trans candidateEq)
    obtain ⟨icmp', out', pop⟩ :=
      pop_into_spec (ipMem R MB) s.host.icmp frame rest out (queue ▸ related.inv.owed) (length.trans size)
    obtain ⟨eff, _, tick⟩ := host_tick_val (ipMem R MB) s.host now
    have effVal := tick.eff_val
    have effClock : eff.val = r.clock l now := by
      rw [effVal]; simp only [Machines.Rfc.clock, Machines.callTime, r, related.now_eq]
      exact Nat.max_comm _ _
    have effGe : s.host.now.val ≤ eff.val := by omega
    have effLt : eff.val < U64.max := by have := related.inv.nowBelowMax; omega
    let s' : StackDriven.IpState R MB := { s with host := { s.host with now := eff, icmp := icmp' } }
    have ran : (ipTakes R MB).LayerInst.emit s now out = ok (s', out') := by
      change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit (ipMem R MB) s now out = _
      unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
      rw [tick.run, bind_ok, tick.host_eq]
      change (icmp.Icmp.pop_into (ipMem R MB) s.host.icmp out >>= fun (i, o) =>
        ok ({ s with host := { s.host with now := eff, icmp := i } }, o)) = ok (s', out')
      rw [pop.run, bind_tc_ok]
    let ipv6 := decide (frame.bytes.length ≥ 40 ∧ byteAt frame.bytes 0 / 16 = 6)
    let sent6 := if ipv6 then state.q.sent6 ++ [(source6 frame.bytes, destination6 frame.bytes)]
      else state.q.sent6
    let q : Whole.State := { state.q with owed := rest, sent6 := sent6 }
    let ev : IpEvolvedEv := .configuredOut eff.val frame
    have wireSize := related.inv.owedWire frame (by rw [queue]; simp)
    have mtu : c.mtu = c₀.mtu := by rw [related.cfgBase]
    have step : IpNativeEvolvedStep c₀ g4 g6 state ev { state with q := q } :=
      ⟨rest, queue, by simpa only [mtu] using wireSize.1, wireSize.2, fits related frame rest queue, rfl⟩
    have timed := related.inv.with_now effGe effLt
    have inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s' q :=
      { timed with
        pmax := timed.pmax.frame rfl rfl rfl
        routeCache := ⟨timed.routeCache.last4_empty, timed.routeCache.last6_valid⟩
        owed := pop.owes
        icmpCountHalf := by simpa only [s', pop.count_eq] using timed.icmpCountHalf
        icmpSizeMtu := by simpa only [s', pop.size_eq] using timed.icmpSizeMtu
        icmpSizeMax := by simpa only [s', pop.size_eq] using timed.icmpSizeMax
        owedWire := fun f member => timed.owedWire f (by rw [queue]; exact List.mem_cons_of_mem _ member)
        ringFrozen := by simpa only [q, s', pop.count_eq] using timed.ringFrozen }
    obtain ⟨keep4, keep6, aged, age, agedInv, ageEq⟩ :=
      inv.age_step eff.val timed.agedLe le_rfl
    let ageEvent : IpEvolvedEv := .normal (.age eff.val keep4 keep6)
    let after : IpEvolvedState := { state with q := aged }
    have sameConfig : ({ state with q := q } : IpEvolvedState).hostConfig c₀ g4 g6 =
        hostOf c e4 e6 g4 g6 := by
      unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
      rw [related.addrs4Eq]
      exact hostsOfConfig_now related.cfgBase inv.six
    have stepAge : IpNativeEvolvedStep c₀ g4 g6 { state with q := q } ageEvent after := by
      refine ⟨aged, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 ?_, rfl⟩
      change Whole.Step (({ state with q := q } : IpEvolvedState).hostConfig c₀ g4 g6)
        ipChoices q (.age eff.val keep4 keep6) aged
      rw [sameConfig]
      exact age
    have runs : Rfc.Runs (ipEvolvedStart c₀ e4₀ six₀ ctor) (IpNativeEvolvedStep c₀ g4 g6)
        (l ++ [ev, ageEvent]) after := by
      rw [show l ++ [ev, ageEvent] = (l ++ [ev]) ++ [ageEvent] by simp]
      exact (related.runs.snoc step).snoc stepAge
    have startImp : ∀ st, ipEvolvedStart c₀ e4₀ six₀ ctor st → ipEvolvedStart c₀ e4₀ six₀ (fun _ => True) st :=
      fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩
    have fromStart := runs_start_imp startImp runs
    have wire : RfcFormIpReading.ipReading.down (.unit hd.requested out'.val) (.frame frame) := by
      change frame = _
      cases frame
      simp only [ipAddrOf_eq, IpLayerTop.ipWire_eq_wire, hop, tos, pop.out_wire]
    have history : Kept r RfcFormIpReading.ipReading (l ++ [ev, ageEvent])
        (h ++ [.down (.unit hd.requested out'.val)]) := by
      refine ⟨⟨_, fromStart⟩, ?_, ?_, ?_, ?_⟩
      · simpa [tookBelow_append, tookBelow, r, ipNativeEvolvedRfc, Rfc.ofSteps, ev, ageEvent,
          ipEvolvedBelow, Whole.whole, List.flatMap_append] using related.kept.below
      · simpa [tookAbove_append, tookAbove, r, ipNativeEvolvedRfc, Rfc.ofSteps, ev, ageEvent,
          ipEvolvedAbove, Whole.whole, List.flatMap_append] using related.kept.above
      · simpa [Rfc.madeUp, ups_append, ups, Ev.asUp, List.filterMap_cons, List.filterMap_nil, r,
          ipNativeEvolvedRfc, Rfc.ofSteps, ev, ageEvent, ipEvolvedUp, Whole.whole, List.flatMap_append] using related.kept.up
      · have extended : List.Forall₂ RfcFormIpReading.ipReading.down
            (downs h ++ [.unit hd.requested out'.val]) (r.madeDown l ++ [.frame frame]) := by
          have past := related.kept.down
          change List.Forall₂ RfcFormIpReading.ipReading.down (downs h) (r.madeDown l) at past
          generalize downs h = pastDown at past ⊢
          generalize r.madeDown l = pastModel at past ⊢
          induction past with
          | nil => exact .cons wire .nil
          | cons head _ tail => exact .cons head tail
        simpa [Rfc.madeDown, downs_append, downs, Ev.asDown, List.filterMap_cons, List.filterMap_nil, r,
          ipNativeEvolvedRfc, Rfc.ofSteps, ev, ageEvent, ipEvolvedDown, Whole.whole, List.flatMap_append] using extended
    have timeOut : r.time ev = some eff.val := rfl
    have timeAge : r.time ageEvent = some eff.val := rfl
    have atTime : r.At (r.clock l now) [ev, ageEvent] := by
      intro event member t timedEvent
      rcases List.mem_cons.mp member with rfl | member
      · simpa only [timeOut, Option.some.injEq, effClock] using timedEvent.symm
      · obtain rfl := List.mem_singleton.mp member
        simpa only [timeAge, Option.some.injEq, effClock] using timedEvent.symm
    refine ⟨s', out', [ev, ageEvent], ran, ⟨c, e4, e6, r4, r6, after, ?_⟩, atTime, ?_⟩
    · exact { related with
        runs := runs
        inv := agedInv
        kept := history
        v6_entries := by
          change IpLayerV6.ReasmV6Inv (hostOf c e4 e6 g4 g6) aged.reasm
          have unchanged := congrArg Whole.State.reasm ageEq
          change aged.reasm = state.q.reasm at unchanged
          rw [unchanged]
          exact related.v6_entries
        aged := by
          change aged.aged = eff.val
          exact congrArg Whole.State.aged ageEq
        now_eq := by
          change eff.val = r.latest (l ++ [ev, ageEvent])
          have latest : r.latest [ev, ageEvent] = eff.val := by
            change r.latest ([ev] ++ [ageEvent]) = _
            rw [IpLayerTop.latest_append, latest_singleton_some _ _ _ timeOut,
              latest_singleton_some _ _ _ timeAge, Nat.max_self]
          rw [IpLayerTop.latest_append, latest, ← related.now_eq, Nat.max_eq_right effGe] }
    · exact ipNativeEvolved_onTime_of_runs (runs_start_imp startImp related.runs)
        (fun k a member _ => related.inv.sound k a member) fromStart agedInv.heldNone
        (fun f member => by simpa only [mtu] using agedInv.owedWire f member) atTime

#print axioms IpNativeEvolvedInv.age_step
#print axioms ipNativeEvolvedRel_prepared_emit

end StackGlue.Poll

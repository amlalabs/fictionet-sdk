import StackProofs.Top.Glue.PollEntryIpConfiguredPathsFit
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuCompat
import StackProofs.Top.Glue.PollEntryIpConfiguredSendInv
import StackProofs.Top.Glue.PollIpPrepareIdleStages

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
    have := h.expiry6Min; rw [← h.expiryEq] at this; exact this
  have hAged : Whole.Aged q t keep4 keep6 qa :=
    ⟨fun i hdrop hsome => IpLayerPmtu.keep4At_dropped cache4 times4 i hdrop hsome,
     fun e he hdrop => IpLayerPmtu.keep6At_dropped floor6 _ 0 e (paths6 ▸ he) hdrop, rfl⟩
  refine ⟨keep4, keep6, qa, hAged, { h with
    pmax := h.pmax.frame rfl rfl rfl
    paths := by
      exact { h.paths with learned := fun e he => h.paths.learned e (List.mem_of_mem_filter he) }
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
    (six₀ : StartSix) (ctor : Whole.State → Prop)
    (s : StackDriven.IpState R MB) (l : List IpEvolvedEv) (h : List IpEv) : Prop :=
  ∀ {c e4 e6 r4 r6 state}, IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h state →
    ∀ frame rest, state.q.owed = frame :: rest →
      (decide (frame.bytes.length ≥ 40 ∧ byteAt frame.bytes 0 / 16 = 6) = true →
        let cfg := state.q.cfg6 (state.hostConfig c₀)
        frame.bytes.length ≤ cfg.mtu6 ∧ frame.bytes.length ≤ state.q.paths.sendLimit cfg (Whole.key6 frame.bytes))

/-- At device MTUs up to 1280, the owed wire bound suffices for every IPv6 path. -/
theorem ipNativePreparedFrameFits_of_mtu_le_1280
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (small : s.host.config.mtu.val ≤ 1280) :
    IpNativePreparedFrameFits c₀ e4₀ g4 g6 six₀ ctor s l h := by
  intro c e4 e6 r4 r6 state related frame rest queue _
  have bound := (related.inv.owedWire frame (by rw [queue]; exact List.mem_cons_self)).1
  have mtu : c.mtu.val ≤ 1280 := by rwa [related.inv.mtuEq] at small
  have fits := related.inv.paths.fitsCurrentLink6 (q := state.q) (k := Whole.key6 frame.bytes) rfl
    (le_min bound (bound.trans mtu)) related.inv.pmax.mtu6_floor related.inv.pmax.mtu6_le
  rw [show state.hostConfig c₀ = hostOf c e4 e6 state.groups4 state.groups6 by
    unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
    rw [related.addrs4Eq]
    exact hostsOfConfig_now related.cfgBase related.inv.six (related.inv.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 related.cfgBase))) related.inv.loopback related.inv.timeout4]
  exact Nat.le_min.mp fits

/-- With the PMTU table aligned to the written clock, the native head check
certifies the model's link and path bounds for the returned queue. -/
theorem ipNativePreparedFrameFits_of_head_check
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {entries active : Slice Pmtu6}
    (read : (ipMem R MB).coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref s.host.pmtu6 = ok entries)
    (prefixRead : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6)
      entries { «end» := IpLayerPmtu.owedCount s.host } = ok active)
    (headFits : IpHeadFitsAt (ipMem R MB) s.host.icmp active s.host.payload_max.2
      s.host.now s.host.config.path_mtu_expiry_ms.2) :
    IpNativePreparedFrameFits c₀ e4₀ g4 g6 six₀ ctor s l h := by
  intro c e4 e6 r4 r6 state related frame rest queue ipv6
  have owed := queue ▸ related.inv.owed
  rcases headFits with empty | ⟨first, _, gotFirst, check, _⟩
  · have count := owed.frames_len
    rw [empty] at count
    simp at count
  obtain ⟨buffer, bufferRead, wire⟩ := first_bytes_spec (ipMem R MB) s.host.icmp frame rest owed
  have firstEq := Library.ok_inj (bufferRead.symm.trans gotFirst)
  subst first
  have length : buffer.length = frame.bytes.length := by rw [← wire, wire_length]
  obtain ⟨fixed, parsed, parses⟩ := ok_of_spec
    (Ipv6Write.ipv6_fixed_read ⟨fun _ => false, fun _ => true, fun _ => 0⟩ buffer)
  have decoded : List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) buffer.val = frame.bytes := wire
  rw [decoded] at parses
  have is6 := decide_eq_true_eq.mp ipv6
  cases fixed with
  | none =>
    rcases parses with ⟨short, _⟩ | ⟨_, version⟩
    · omega
    · exact (version.2 (show v6Version frame.bytes = 6 from is6.2)).elim
  | some v6 =>
    obtain ⟨forty, _, _, _, _, _, destination⟩ := parses
    obtain ⟨stored, view, _, _, _⟩ := related.inv.pmtu
    have entriesEq := Library.ok_inj (view.read.symm.trans read)
    subst entries
    obtain ⟨cachePrefix, otherRead, payloadRead, _⟩ := IpLayerPmtu.owed_cache6_spec (ipMem R MB) s.host stored view
    cases Library.ok_inj (otherRead.symm.trans prefixRead)
    obtain ⟨limit, limitRead, limitValue⟩ :=
      ip_payload_max6_of_readback (nativeConfigOk_mtu4_ge_68 related.inv.cfgOk).1 related.inv.pmax related.inv.pmtu
        s.host.now (fun _ => related.aged) v6.destination (source6 frame.bytes) (trafficClass6 frame.bytes)
    simp only [parsed, bind_ok] at check
    change Host.payload_max6 (ipMem R MB) s.host v6.destination = ok limit at limitRead
    rw [payloadRead v6.destination, limitRead, bind_ok] at check
    simp only [lift, bind_ok] at check
    obtain ⟨total, added, checked⟩ := Library.bind_ok_inv check
    have totalValue := UScalar.add_equiv (UScalar.cast .Usize limit) 40#usize
    rw [added] at totalValue
    have accepted : buffer.length ≤ total.val := by
      have yes := Library.ok_inj checked
      exact decide_eq_true_eq.mp yes
    have key : (⟨true, source6 frame.bytes, natBytes 16 v6.destination.val,
        trafficClass6 frame.bytes⟩ : PathKey) = Whole.key6 frame.bytes := by
      show _ = (⟨true, source6 frame.bytes, destination6 frame.bytes, trafficClass6 frame.bytes⟩ : PathKey)
      rw [IpLayerV6.destination6_eq frame.bytes forty, ← destination]
    rw [key] at limitValue
    have modelCfg : state.hostConfig c₀ = hostOf c e4 e6 state.groups4 state.groups6 := by
      unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
      rw [related.addrs4Eq]
      exact hostsOfConfig_now related.cfgBase related.inv.six (related.inv.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 related.cfgBase))) related.inv.loopback related.inv.timeout4
    rw [modelCfg]
    have totalSize : total.val = limit.val + 40 := by
      simpa only [U32.cast_Usize_val_eq, show (40#usize : Usize).val = 40 from rfl] using totalValue.2.1
    exact Nat.le_min.mp (show frame.bytes.length ≤ min (state.q.cfg6 (hostOf c e4 e6 state.groups4 state.groups6)).mtu6
      (state.q.paths.sendLimit (state.q.cfg6 (hostOf c e4 e6 state.groups4 state.groups6)) (Whole.key6 frame.bytes)) by omega)

/-- Consume the exact prepared head and record its actual emitted bytes. -/
theorem ipNativeEvolvedRel_prepared_emit
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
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
    have step : IpNativeEvolvedStep c₀ state ev { state with q := q } :=
      ⟨rest, queue, by simpa only [mtu] using wireSize.1, wireSize.2, fits related frame rest queue, rfl⟩
    have timed := related.inv.with_now effGe effLt
    have inv : IpNativeEvolvedInv c e4 e6 r4 r6 state.groups4 state.groups6 s' q :=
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
    have sameConfig : ({ state with q := q } : IpEvolvedState).hostConfig c₀ =
        hostOf c e4 e6 state.groups4 state.groups6 := by
      unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
      rw [related.addrs4Eq]
      exact hostsOfConfig_now related.cfgBase inv.six (inv.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 related.cfgBase))) inv.loopback inv.timeout4
    have stepAge : IpNativeEvolvedStep c₀ { state with q := q } ageEvent after := by
      refine (IpEvolvedStep.normal id aged (by simp [Whole.Ev.Reconfig]) ?_)
      change Whole.Step (({ state with q := q } : IpEvolvedState).hostConfig c₀)
        ipChoices q (.age eff.val keep4 keep6) aged
      rw [sameConfig]
      exact age
    have runs : Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀)
        (l ++ [ev, ageEvent]) after := by
      rw [show l ++ [ev, ageEvent] = (l ++ [ev]) ++ [ageEvent] by simp]
      exact (related.runs.snoc step).snoc stepAge
    have startImp : ∀ st, ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor st → ipEvolvedStart c₀ e4₀ g4 g6 six₀ (fun _ => True) st :=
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
        places := related.places.kept (by keeps_places)
        runs := runs
        inv := agedInv
        kept := history
        v6_entries := by
          change IpLayerV6.ReasmV6Inv (hostOf c e4 e6 state.groups4 state.groups6) aged.reasm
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
#print axioms ipNativePreparedFrameFits_of_mtu_le_1280
#print axioms ipNativePreparedFrameFits_of_head_check
#print axioms ipNativeEvolvedRel_prepared_emit

end StackGlue.Poll

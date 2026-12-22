import StackProofs.Top.Glue.PollNativeRouteCacheCleanLifts
import StackProofs.Top.Glue.PollNativeRoute6OperativeHeader

/-! Operative `.configuredOut` emission and IPv4 `.routedWrap4` header transitions
preserving `IpNativeCleanRel` across the full `68..65535` native MTU range.

1. `IpNativeCleanHeaderClause`: header specification clause on `IpNativeCleanRel`;
2. `ipNativeCleanRel_prepared_emit`: consumes the actual prepared ICMP head via
   `.configuredOut` + `.normal (.age ..)`, preserving `IpNativeRoutes6CleanLog`;
3. Provenance lifts for `headerRefusal`, `.Later`, `.Never f`, and empty-route
   `IpNativeHeaderRfcPost`;
4. `ipNativeCleanAt_header_v4_now` and `ipNativeCleanAt_header_v4_of_clean`:
   handle both empty and nonempty `r4`, using `.normal (.send4 ..)` when
   `r4 = []` and `.routed (.send4 ..)` / `.routedWrap4 (.send4 ..)` when
   `r4 ≠ []`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section RouteCacheCleanEmitV4

variable {R MB : Usize}

theorem forall₂_snoc_clean {α β : Type} {P : α → β → Prop}
    {xs : List α} {ys : List β} {x : α} {y : β}
    (h : List.Forall₂ P xs ys) (hxy : P x y) : List.Forall₂ P (xs ++ [x]) (ys ++ [y]) := by
  induction h with
  | nil => exact .cons hxy .nil
  | cons hab _ ih => exact .cons hab ih

/-- Exact header specification clause on `IpNativeCleanRel` matching
`IpAdmittedClockSpec.header` across the full `68..65535` MTU range. -/
def IpNativeCleanHeaderClause
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    (s : StackDriven.IpState R MB) (l : List IpEvolvedEv) (h : List IpEv)
    (rq : IpSend U32 Unit) : Prop :=
  let m := ipTakes R MB
  let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
  let Rel := IpNativeCleanRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor
  ∃ o, Host.header_for (ipMem R MB) s.host rq = ok o ∧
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
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now))

/-- Consume the exact prepared ICMP head via operative `.configuredOut` +
`.normal (.age ..)`, preserving `IpNativeCleanRel`. -/
theorem ipNativeCleanRel_prepared_emit
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {hd : layer.Header (Frame U32)} (now : U64) (out : Slice U8)
    (rel : IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (front : icmp.Icmp.front (ipMem R MB) s.host.icmp = ok (some hd))
    (fits : IpNativePreparedFrameFits c₀ e4₀ g4 g6 six₀ ctor s l h)
    (length : out.length = hd.len.val) :
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ s' out' es, (ipTakes R MB).LayerInst.emit s now out = ok (s', out') ∧
      IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es)
        (h ++ [.down (.unit hd.requested out'.val)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  intro r
  obtain ⟨c, e4, e6, r4, r6, state, atC⟩ := rel
  have related := atC.atSt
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
      refine ⟨id, aged, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 ?_, rfl⟩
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
      · simpa [Rfc.madeDown, downs_append, downs, Ev.asDown, List.filterMap_cons, List.filterMap_nil, r,
          ipNativeEvolvedRfc, Rfc.ofSteps, ev, ageEvent, ipEvolvedDown, Whole.whole, List.flatMap_append] using
          forall₂_snoc_clean related.kept.down wire
    have timeOut : r.time ev = some eff.val := rfl
    have timeAge : r.time ageEvent = some eff.val := rfl
    have atTime : r.At (r.clock l now) [ev, ageEvent] := by
      intro event member t timedEvent
      rcases List.mem_cons.mp member with rfl | member
      · simpa only [timeOut, Option.some.injEq, effClock] using timedEvent.symm
      · obtain rfl := List.mem_singleton.mp member
        simpa only [timeAge, Option.some.injEq, effClock] using timedEvent.symm
    have hClean' : IpNativeRoutes6CleanLog (l ++ [ev, ageEvent]) false :=
      ipNativeRoutes6CleanLog_append.mpr ⟨atC.cleanLog, ⟨trivial, trivial, trivial⟩⟩
    refine ⟨s', out', [ev, ageEvent], ran, ⟨c, e4, e6, r4, r6, after, ⟨{ related with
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
          rw [IpLayerTop.latest_append, latest, ← related.now_eq, Nat.max_eq_right effGe] },
      hClean'⟩⟩, atTime, ?_⟩
    exact ipNativeEvolved_onTime_of_runs (runs_start_imp startImp related.runs)
      (fun k a member _ => related.inv.sound k a member) fromStart agedInv.heldNone
      (fun f member => by simpa only [mtu] using agedInv.owedWire f member) atTime

/-! ### Provenance lifts for non-`.Now` header outcomes and `headerRefusal` -/

theorem ipNativeCleanRel_lift_headerRefusal
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {rq : IpSend U32 Unit} {hd : layer.Header (Frame U32)}
    (rel : IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (href : ∀ f selected, ∃ g, headerRefusal (ipTakes R MB).LayerInst s hd.len selected f = ok g ∧
      ∀ now : U64, ∃ es,
        IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s (l ++ es)
          (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]) ∧
        (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).At ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now) es ∧
        OnTime (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) l es
          ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now)
          ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now)) :
    ∀ f selected, ∃ g, headerRefusal (ipTakes R MB).LayerInst s hd.len selected f = ok g ∧
      ∀ now : U64, ∃ es,
        IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s (l ++ es)
          (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]) ∧
        (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).At ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now) es ∧
        OnTime (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) l es
          ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now)
          ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now) := by
  intro f selected
  obtain ⟨g, hRef, hRest⟩ := href f selected
  refine ⟨g, hRef, fun now => ?_⟩
  obtain ⟨es, hPost, hAt, hOn⟩ := hRest now
  refine ⟨es, ipNativeCleanRel_lift_of_no_unit_delta rel hPost ?_, hAt, hOn⟩
  intro ev hm; simp at hm
  rcases hm with rfl | rfl | rfl | rfl <;>
    exact ⟨(fun ⟨_, _, bad⟩ => nomatch bad), (fun ⟨_, _, bad⟩ => nomatch bad)⟩

/-- Lift any `.Later` or `.Never f` `IpNativeHeaderClause` directly to
`IpNativeCleanHeaderClause` by provenance alone. -/
theorem ipNativeCleanHeaderClause_of_evolved_nonNow
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {rq : IpSend U32 Unit} {o}
    (rel : IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (header : Host.header_for (ipMem R MB) s.host rq = ok o)
    (notNow : ∀ hd, o ≠ .Now hd)
    (clause : IpNativeHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq) :
    IpNativeCleanHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq := by
  obtain ⟨o', hEq, _, hLater, hNever⟩ := clause
  have hSame : o' = o := Library.ok_inj (hEq.symm.trans header)
  subst hSame
  refine ⟨o', header, fun hd hNow => (notNow hd hNow).elim, hLater, fun f hNev now => ?_⟩
  obtain ⟨es, hPost, hAt, hOn⟩ := hNever f hNev now
  refine ⟨es, ipNativeCleanRel_lift_of_no_unit_delta rel hPost ?_, hAt, hOn⟩
  intro ev hm; simp at hm
  rcases hm with rfl | rfl <;>
    exact ⟨(fun ⟨_, _, bad⟩ => nomatch bad), (fun ⟨_, _, bad⟩ => nomatch bad)⟩

/-! ### Empty-route `IpNativeHeaderRfcPost` lift into `IpNativeCleanHeaderClause` -/

theorem ipNativeCleanRel_header_of_rfcPost_clean
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {o}
    (atC : IpNativeCleanAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hrfc : IpNativeHeaderRfcPost c e4 e6 r4 r6 st.groups4 st.groups6 s st.q rq o)
    (evolvedClause : IpNativeHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq)
    (stepClean : ∀ (e : Whole.Ev) (q' : Whole.State) (pay : List UInt8),
      Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q e q' →
      (Whole.whole (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ipChoices).above e = [.send (sendOf rq pay)] →
      ipEvolvedEvClean6 (ipEvolvedLogHasRoutes6 l false) (.normal e)) :
    IpNativeCleanHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq := by
  have relBefore : IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s l h := ⟨c, e4, e6, r4, r6, st, atC⟩
  have atSt := atC.atSt
  cases o with
  | Later =>
    exact ipNativeCleanHeaderClause_of_evolved_nonNow relBefore hrfc.header_eq
      (fun _ bad => by cases bad) evolvedClause
  | Never f =>
    exact ipNativeCleanHeaderClause_of_evolved_nonNow relBefore hrfc.header_eq
      (fun _ bad => by cases bad) evolvedClause
  | Now hd =>
    obtain ⟨o', hEq', hNowEv, _, _⟩ := evolvedClause
    have hSame : o' = .Now hd := Library.ok_inj (hEq'.symm.trans hrfc.header_eq)
    subst hSame
    dsimp only [IpNativeCleanHeaderClause]
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
    have hclk (now : U64) : r.clock l now = max (callTime now) s.host.now.val := by
      simp only [Machines.Rfc.clock, r, atSt.now_eq]
    obtain ⟨_, _, hbytes, hwrapSpec, _⟩ := hrfc.now hd rfl
    refine ⟨.Now hd, hrfc.header_eq, ?_, (fun bad => by cases bad), (fun _ bad => by cases bad)⟩
    intro hd' hEqHd
    injection hEqHd with hEqHd
    subst hEqHd
    refine ⟨?_, ipNativeCleanRel_lift_headerRefusal relBefore (hNowEv hd rfl).2⟩
    intro now hMono out hfit hsized
    have houtLen : out.length = hd.requested.bytes.val := by omega
    have ht_eq : r.clock l now = max (callTime now) s.host.now.val := hclk now
    obtain ⟨s', out', e, q1, hwrap, _, hdrop, hStep1, hNr1, hBel1, hAbv1, hUp1, hDwn1,
        hTime1, hs'Now, hq1Reasm, hq1Aged, hInv1⟩ :=
      hwrapSpec now (r.clock l now) out ht_eq houtLen
    have hle_t : st.q.aged ≤ r.clock l now := by rw [atSt.aged, ht_eq]; exact Nat.le_max_right _ _
    obtain ⟨keep4, keep6, q2, hStep2, hInv2, hq2Eq⟩ :=
      hInv1.age_step (r.clock l now) (by rw [hq1Aged]; exact hle_t) (by rw [hs'Now])
    let eva : IpEvolvedEv := .normal (.age (r.clock l now) keep4 keep6)
    let es : List IpEvolvedEv := [.normal e, eva]
    have hRuns1 := atSt.snoc_normal hStep1 hNr1 (by cases e <;> first | exact id | cases hAbv1)
    have hHost1 : ({ st with q := q1 } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
      unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
      rw [atSt.addrs4Eq]; exact hostsOfConfig_now atSt.cfgBase hInv1.six (hInv1.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 atSt.cfgBase))) hInv1.loopback hInv1.timeout4
    have hRuns2 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀)
        (l ++ es) { st with q := q2 } := by
      rw [show l ++ es = (l ++ [.normal e]) ++ [eva] by simp [es]]
      exact .snoc hRuns1 ⟨id, q2, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 (by
        change Whole.Step (({ st with q := q1 } : IpEvolvedState).hostConfig c₀) ipChoices q1 _ q2
        rw [hHost1]; exact hStep2), rfl⟩
    have hRunsInit2 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) { st with q := q2 } :=
      runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩)
        hRuns2
    have hB1 : ipEvolvedBelow c₀ (.normal e) = [] := hBel1
    have hA1 : ipEvolvedAbove c₀ (.normal e) = [.send (sendOf rq (wire (out.val.drop hd.len.val)))] := hAbv1
    have hU1 : ipEvolvedUp c₀ (.normal e) = [] := hUp1
    have hD1 : ipEvolvedDown c₀ (.normal e) = [.frame ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩] := hDwn1
    have hT1 : ipEvolvedTime c₀ (.normal e) = some (r.clock l now) := hTime1
    have hBA : ipEvolvedBelow c₀ eva = [] := rfl
    have hAA : ipEvolvedAbove c₀ eva = [] := rfl
    have hUA : ipEvolvedUp c₀ eva = [] := rfl
    have hDA : ipEvolvedDown c₀ eva = [] := rfl
    have hTA : ipEvolvedTime c₀ eva = some (r.clock l now) := rfl
    have hKept2 : Kept r RfcFormIpReading.ipReading (l ++ es)
        (h ++ [.above (.unit rq (out.val.drop hd.len.val)), .down (.unit hd.requested out'.val)]) := by
      refine ⟨⟨_, hRunsInit2⟩, ?_, ?_, ?_, ?_⟩
      · simpa [es, tookBelow_append, tookBelow, r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps,
          hB1, hBA, List.flatMap_append] using atSt.kept.below
      · simpa [es, tookAbove_append, tookAbove, RfcFormIpReading.ipReading, r,
          ipNativeEvolvedRfc, Machines.Rfc.ofSteps, hA1, hAA, List.flatMap_append, ipSendOf_eq,
          IpLayerSend.ipWire_eq_wire, wire_drop] using
          congrArg (· ++ [Whole.FromTransport.send (sendOf rq (wire (out.val.drop hd.len.val)))])
            atSt.kept.above
      · simpa [es, Machines.Rfc.madeUp, ups_append, ups, Ev.asUp, List.filterMap_cons,
          List.filterMap_nil, r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, hU1, hUA,
          List.flatMap_append] using atSt.kept.up
      · simpa [es, Machines.Rfc.madeDown, downs_append, downs, Ev.asDown, List.filterMap_cons,
          List.filterMap_nil, r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, hD1, hDA,
          List.flatMap_append] using
          forall₂_snoc_clean atSt.kept.down
            (by simp [RfcFormIpReading.ipReading, ipAddrOf_eq, IpLayerSend.ipWire_eq_wire])
    have hAt : r.At (r.clock l now) es := by
      intro x hx t' ht'
      simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact Option.some.inj (ht'.symm.trans hT1)
      · exact Option.some.inj (ht'.symm.trans hTA)
    have hLatest2 : r.latest (l ++ es) = r.clock l now := by
      rw [IpLayerTop.latest_append]
      have hEsLat : r.latest es = r.clock l now := by
        change r.latest ([.normal e] ++ [eva]) = _
        rw [IpLayerTop.latest_append,
          IpLayerTop.latest_singleton_some r (.normal e) (r.clock l now) hT1,
          IpLayerTop.latest_singleton_some r eva (r.clock l now) hTA,
          Nat.max_self]
      rw [hEsLat, ← atSt.now_eq, ht_eq]; omega
    have hV6_2 : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) q2.reasm := by
      rw [hq2Eq]; dsimp only; rw [hq1Reasm]; exact atSt.v6_entries
    have hClean' : IpNativeRoutes6CleanLog (l ++ es) false :=
      ipNativeRoutes6CleanLog_append.mpr ⟨atC.cleanLog,
        ⟨stepClean e q1 (wire (out.val.drop hd.len.val)) hStep1 hAbv1, trivial, trivial⟩⟩
    refine ⟨s', out', es, hwrap, hdrop,
      ⟨c, e4, e6, r4, r6, { st with q := q2 }, ⟨{
        cfgBase := atSt.cfgBase, addrs4Eq := atSt.addrs4Eq
        routes4Eq := atSt.routes4Eq, routes6Eq := atSt.routes6Eq
        runs := hRuns2, inv := hInv2, v6_entries := hV6_2, kept := hKept2
        now_eq := by rw [hs'Now, hLatest2]
        aged := by rw [hq2Eq]; dsimp only; exact hs'Now.symm }, hClean'⟩⟩,
      hAt, ipNativeEvolved_onTime_of_runs atSt.runsInit
        (fun k r0 hm _ => atSt.inv.sound k r0 hm) hRunsInit2 hInv2.heldNone
        (fun f hf => by rw [← hMtu]; exact hInv2.owedWire f hf) hAt⟩

/-! ### Operative IPv4 header preserving `IpNativeCleanRel` -/

/-- Complete IPv4 `.Now` header clause on `IpNativeCleanAt`: uses `.normal (.send4 ..)`
when `r4 = []` and `.routed (.send4 ..)` / `.routedWrap4 (.send4 ..)` when `r4 ≠ []`. -/
theorem ipNativeCleanAt_header_v4_now
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize} {hd : layer.Header (Frame U32)}
    (atC : IpNativeCleanAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (clean4 : IpNativeStaticRoutes4Clean e4 r4 s st.q.paths)
    (destination : rq.destination = .V4 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Now hd)) :
    IpNativeCleanHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq := by
  have relBefore : IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s l h := ⟨c, e4, e6, r4, r6, st, atC⟩
  have atSt := atC.atSt
  by_cases empty : r4 = []
  · subst empty
    obtain ⟨o, hrfc⟩ := ipNativeEvolvedInv_header_v4_rfc atSt.inv atSt.aged destination
    refine ipNativeCleanRel_header_of_rfcPost_clean atC hrfc
      (ipNativeEvolvedAt_header_v4_now atSt clean4 destination header) ?_
    intro e q' pay hStep hAbv
    cases e with
    | send6 now req frames res =>
      change [Whole.FromTransport.send req] = [Whole.FromTransport.send (sendOf rq pay)] at hAbv
      injection hAbv with hSendEq
      injection hSendEq with hReqEq
      have hIs6 : req.ipv6 = true := hStep.1
      have hIs4 : (sendOf rq pay).ipv6 = false := by
        simp [sendOf, RfcFormIpReading.ipSendOf, destination]
      rw [hReqEq, hIs4] at hIs6
      cases hIs6
    | out _ _ =>
      change ([] : List Whole.FromTransport) = [_] at hAbv
      cases hAbv
    | _ => trivial
  · dsimp only [IpNativeCleanHeaderClause]
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
    have hclk (now : U64) : r.clock l now = max (callTime now) s.host.now.val := by
      simp only [Machines.Rfc.clock, r, atSt.now_eq]
    obtain ⟨o, post⟩ := ipNativeEvolvedInv_header_v4 atSt.inv atSt.aged destination
    have hEqO : o = .Now hd := Library.ok_inj (post.header_eq.symm.trans header)
    obtain ⟨_, _, _, hBytes, _, _, _, _⟩ := post.now hd hEqO
    refine ⟨.Now hd, header, ?_, (fun bad => by cases bad), (fun _ bad => by cases bad)⟩
    intro hd' hEqHd
    injection hEqHd with hEqHd
    subst hEqHd
    refine ⟨?_, ?_⟩
    · intro now _ out hfit hsized
      have houtLen : out.length = hd.requested.bytes.val := by omega
      have ht_eq : r.clock l now = max (callTime now) s.host.now.val := hclk now
      obtain ⟨selected, s', out', dg, ev, hwrap, _, _, hdrop, hs'Now, _, hInv1, _, _,
          hStep1, hB1, hA1, hU1, hD1, hT1, hBranch⟩ :=
        ipNativeEvolvedAt_wrap4_operative atSt clean4 empty destination header now out houtLen
      have hEvNoLegacy : ipEvolvedEvNoLegacyCacheWrite ev := by
        rcases hBranch with ⟨_, rfl⟩ | ⟨_, _, ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl⟩⟩
        · unfold sendEv; split <;> trivial
        · trivial
        · trivial
      have hs'Clock : s'.host.now.val = r.clock l now := by rw [hs'Now, ht_eq]
      let q1 : Whole.State := { st.q with
        paths := persistentPathsAfterWrap4 st.q.paths (redirOf s.host) (redirOf s'.host)
        sent4 := st.q.sent4 ++ [(s'.host.now.val, (hostOf c e4 e6 st.groups4 st.groups6).mdl, dg)] }
      have hle_t : q1.aged ≤ r.clock l now := by
        show st.q.aged ≤ r.clock l now
        rw [atSt.aged, ht_eq]; exact Nat.le_max_right _ _
      obtain ⟨keep4, keep6, q2, hStep2, hInv2, hq2Eq⟩ :=
        hInv1.age_step (r.clock l now) hle_t (by rw [hs'Clock])
      let eva : IpEvolvedEv := .normal (.age (r.clock l now) keep4 keep6)
      let es : List IpEvolvedEv := [ev, eva]
      have hRuns1 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor)
          (IpNativeEvolvedStep c₀) (l ++ [ev]) { st with q := q1 } :=
        .snoc atSt.runs hStep1
      have hHost1 : ({ st with q := q1 } : IpEvolvedState).hostConfig c₀ =
          hostOf c e4 e6 st.groups4 st.groups6 := by
        unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
        rw [atSt.addrs4Eq]; exact hostsOfConfig_now atSt.cfgBase hInv1.six (hInv1.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 atSt.cfgBase))) hInv1.loopback hInv1.timeout4
      have hRuns2 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor)
          (IpNativeEvolvedStep c₀) (l ++ es) { st with q := q2 } := by
        rw [show l ++ es = (l ++ [ev]) ++ [eva] by simp [es]]
        exact .snoc hRuns1 ⟨id, q2, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 (by
          change Whole.Step (({ st with q := q1 } : IpEvolvedState).hostConfig c₀)
            ipChoices q1 _ q2
          rw [hHost1]; exact hStep2), rfl⟩
      have hRunsInit2 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) { st with q := q2 } :=
        runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1,
          hi.2.2.2.2.2.1, trivial⟩) hRuns2
      have hT1' : ipEvolvedTime c₀ ev = some (r.clock l now) := by rw [hT1, hs'Clock]
      have hBA : ipEvolvedBelow c₀ eva = [] := rfl
      have hAA : ipEvolvedAbove c₀ eva = [] := rfl
      have hUA : ipEvolvedUp c₀ eva = [] := rfl
      have hDA : ipEvolvedDown c₀ eva = [] := rfl
      have hTA : ipEvolvedTime c₀ eva = some (r.clock l now) := rfl
      have hKept2 : Kept r RfcFormIpReading.ipReading (l ++ es)
          (h ++ [.above (.unit rq (out.val.drop hd.len.val)), .down (.unit hd.requested out'.val)]) := by
        refine ⟨⟨_, hRunsInit2⟩, ?_, ?_, ?_, ?_⟩
        · simpa [es, tookBelow_append, tookBelow, r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps,
            hB1, hBA, List.flatMap_append] using atSt.kept.below
        · simpa [es, tookAbove_append, tookAbove, RfcFormIpReading.ipReading, r,
            ipNativeEvolvedRfc, Machines.Rfc.ofSteps, hA1, hAA, List.flatMap_append,
            ipSendOf_eq, IpLayerSend.ipWire_eq_wire, wire_drop] using
            congrArg (· ++ [Whole.FromTransport.send (sendOf rq (wire (out.val.drop hd.len.val)))])
              atSt.kept.above
        · simpa [es, Machines.Rfc.madeUp, ups_append, ups, Ev.asUp, List.filterMap_cons,
            List.filterMap_nil, r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, hU1, hUA,
            List.flatMap_append] using atSt.kept.up
        · simpa [es, Machines.Rfc.madeDown, downs_append, downs, Ev.asDown, List.filterMap_cons,
            List.filterMap_nil, r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps,
            hD1, hDA, List.flatMap_append] using
            forall₂_snoc_clean atSt.kept.down
              (by simp [RfcFormIpReading.ipReading, ipAddrOf_eq, IpLayerSend.ipWire_eq_wire])
      have hAt : r.At (r.clock l now) es := by
        intro x hx t' ht'
        simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Option.some.inj (ht'.symm.trans hT1')
        · exact Option.some.inj (ht'.symm.trans hTA)
      have hLatest2 : r.latest (l ++ es) = r.clock l now := by
        rw [IpLayerTop.latest_append]
        have hEsLat : r.latest es = r.clock l now := by
          change r.latest ([ev] ++ [eva]) = _
          rw [IpLayerTop.latest_append,
            IpLayerTop.latest_singleton_some r ev (r.clock l now) hT1',
            IpLayerTop.latest_singleton_some r eva (r.clock l now) hTA,
            Nat.max_self]
        rw [hEsLat, ← atSt.now_eq, ht_eq]; omega
      have hV6_2 : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) q2.reasm := by
        rw [hq2Eq]; exact atSt.v6_entries
      have hClean' : IpNativeRoutes6CleanLog (l ++ es) false := by
        refine ipNativeRoutes6CleanLog_append.mpr ⟨atC.cleanLog,
          ipNativeRoutes6CleanLog_of_forall_noLegacy fun x hx => ?_⟩
        simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hEvNoLegacy
        · trivial
      refine ⟨s', out', es, hwrap, hdrop,
        ⟨c, e4, e6, r4, r6, { st with q := q2 }, ⟨{
          cfgBase := atSt.cfgBase, addrs4Eq := atSt.addrs4Eq
          routes4Eq := atSt.routes4Eq, routes6Eq := atSt.routes6Eq
          runs := hRuns2, inv := hInv2, v6_entries := hV6_2, kept := hKept2
          now_eq := by rw [hs'Clock, hLatest2]
          aged := by rw [hq2Eq]; exact hs'Clock.symm }, hClean'⟩⟩,
        hAt, ipNativeEvolved_onTime_of_runs atSt.runsInit
          (fun k r0 hm _ => atSt.inv.sound k r0 hm) hRunsInit2 hInv2.heldNone
          (fun f hf => by rw [← hMtu]; exact hInv2.owedWire f hf) hAt⟩
    · refine ipNativeCleanRel_lift_headerRefusal relBefore (fun f sel => ?_)
      obtain ⟨g, hRef, _, hStepRef⟩ :=
        ipNativeEvolvedAt_headerRefusal_v4 atSt clean4 destination header f sel
      exact ⟨g, hRef, hStepRef⟩

/-- Complete IPv4 header clause on `IpNativeCleanAt` across `68..65535` and
arbitrary live static routes under `IpNativeStaticRoutes4Clean` alone. -/
theorem ipNativeCleanAt_header_v4_of_clean
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize}
    (atC : IpNativeCleanAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (clean4 : IpNativeStaticRoutes4Clean e4 r4 s st.q.paths)
    (destination : rq.destination = .V4 da) :
    IpNativeCleanHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq := by
  have relBefore : IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s l h := ⟨c, e4, e6, r4, r6, st, atC⟩
  obtain ⟨o, hHeader⟩ := ipNativeEvolvedInv_header_totality atC.atSt.inv rq
  cases o with
  | Now hd => exact ipNativeCleanAt_header_v4_now atC clean4 destination hHeader
  | Later =>
    exact ipNativeCleanHeaderClause_of_evolved_nonNow relBefore hHeader
      (fun _ bad => by cases bad)
      (ipNativeEvolvedAt_header_v4_of_clean_complete atC.atSt clean4 destination)
  | Never f =>
    exact ipNativeCleanHeaderClause_of_evolved_nonNow relBefore hHeader
      (fun _ bad => by cases bad)
      (ipNativeEvolvedAt_header_v4_of_clean_complete atC.atSt clean4 destination)

end RouteCacheCleanEmitV4

#print axioms ipNativeCleanRel_prepared_emit
#print axioms ipNativeCleanHeaderClause_of_evolved_nonNow
#print axioms ipNativeCleanAt_header_v4_now
#print axioms ipNativeCleanAt_header_v4_of_clean

end StackGlue.Poll

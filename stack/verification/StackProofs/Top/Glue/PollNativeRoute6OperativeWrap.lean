import StackProofs.Top.Glue.PollAnyIpSend6Header
import StackProofs.Top.Glue.PollNativeStaticRoutes6Clean
import StackProofs.Top.Glue.PollNativeStaticRoute6Replay
import StackProofs.Top.Glue.PollStaticRouteUnsentReplay
import StackProofs.Top.Glue.PollIpv6StaticCacheObligations

/-! Operative IPv6 static-route wrap transition (`IpEvolvedEv.routedWrap6`)
connecting native `Host.header_for = ok (.Now hd)`, `Ip.wrap`, and
`headerRefusal` directly to `IpNativeEvolvedStep` across the full `68..65535`
device MTU range and arbitrary live static routes `r4`/`r6`:
1. Step constructors and route-table persistence laws for `.routedWrap6`;
2. `ipNativeEvolvedAt_wrap6_operative`: lifts any native IPv6 `.Now` wrap at
   any monotonic clock `now` (`s.host.now.val ≤ callTime now`) under
   `Last6Fresh r6 s` alone, retaining `.routed` (`.taken` from a source only
   taken in, `sendEv`) on on-link sends with unchanged persistent routes and emitting `.routedWrap6` on off-link sends while
   preserving `IpNativeStaticRoutes4Clean`, `IpNativeStaticRoutes6Clean`,
   `IpNativeRoutes6CacheCleanStep`, and `Last6Fresh r6`;
3. `ipNativeEvolvedAt_wrap6_offlink_no_preexisting_entry`: concrete witness
   for an off-link IPv6 static-route send whose selected router differs from the
   default router with no preexisting cache entry, proving the on-link event
   cannot preserve `ConfiguredPaths`, `.routedWrap6` succeeds with the static next hop
   on the emitted frame, and the persistent cache still has no entry;
4. `ipNativeEvolvedAt_headerRefusal_v6`: lifts native IPv6 `headerRefusal` into
   `IpNativeEvolvedRel` via `sendEv (.send6Unsent ...)` under
   `IpNativeStaticRoutes6Clean` and `Last6Fresh r6 s`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section NativeRoute6OperativeWrap

variable {R MB : Usize}

/-! ### Step constructors and persistence laws for `.routedWrap6` -/

/-- Construct `IpNativeEvolvedStep` on `.routedWrap6` directly from
`StaticRouteSendReplay` and the longest-prefix IPv6 static-route witness. -/
theorem ipNativeEvolvedStep_routedWrap6_of_replay
    {c₀ : Config}
    {st : IpEvolvedState} {now : Nat} {req : Send} {fr : StackBoundary.Frame}
    {address : TakenAddress} {sg6 : Option U128} {redir : Option (U32 × U32 × U8 × U32)} {q' : Whole.State}
    (taking : ∃ at_ : U64, at_.val = st.q.aged ∧ st.Taking c₀ at_ address none)
    (longest : LongestPrefixRoute6 (st.routes6.map toSpecRoute6) (addr6 req.destination)
      st.q.aged (sg6.map UScalar.bv))
    (replay : StaticRouteSendReplay (hostConfigTaking (hostConfigWithStatic (st.hostConfig c₀) none sg6) address)
      st.q redir true (.send6 now req [fr] .sent) q') :
    IpNativeEvolvedStep c₀ st
      (.routedWrap6 (.send6 now req [fr] .sent) st.q.aged address sg6)
      { st with q := q' } := by
  refine ⟨now, req, fr, q', rfl, rfl, taking, longest, ?_, rfl⟩
  rw [routedWrap6PathView_eq_staticRoutePathView st.q.paths redir]
  exact replay

/-- Every `.routedWrap6` step restores the persistent route list verbatim. -/
theorem ipNativeEvolvedStep_routedWrap6_preserves_routes
    {c₀ : Config}
    {st st' : IpEvolvedState} {ev : Whole.Ev} {lookupNow : Nat} {address : TakenAddress} {sg6 : Option U128}
    (step : IpNativeEvolvedStep c₀ st (.routedWrap6 ev lookupNow address sg6) st') :
    st'.q.paths.routes = st.q.paths.routes := by
  obtain ⟨_, _, _, _, _, _, _, _, ⟨_, _, rfl⟩, rfl⟩ := step
  rfl

/-- Every `.routedWrap6` step preserves persistent route lookup at every key:
if no persistent entry existed before `wrap`, none exists afterward. -/
theorem ipNativeEvolvedStep_routedWrap6_preserves_route_lookup
    {c₀ : Config}
    {st st' : IpEvolvedState} {ev : Whole.Ev} {lookupNow : Nat} {address : TakenAddress} {sg6 : Option U128}
    (step : IpNativeEvolvedStep c₀ st (.routedWrap6 ev lookupNow address sg6) st')
    (k : PathKey) :
    st'.q.paths.route k = st.q.paths.route k := by
  unfold HostPaths.route
  rw [ipNativeEvolvedStep_routedWrap6_preserves_routes step]

/-! ### Operative IPv6 static-route wrap on `IpNativeEvolvedAt` -/

/-- Operative native IPv6 `wrap` on `IpNativeEvolvedAt` for arbitrary live
static routes `r4`/`r6` across the full `68..65535` device MTU range and any
monotonic clock `now` (`s.host.now.val ≤ callTime now`) under `Last6Fresh r6 s`:
- Retains `.routed (.send6 ...)`, or `.taken` from a source only taken in, on on-link
  sends with unchanged persistent routes;
- Emits `.routedWrap6 (.send6 ...)` on off-link sends, binding the real selected
  route and returned frame and restoring the persistent route list verbatim;
- Preserves `IpNativeEvolvedInv`, `IpNativeStaticRoutes4Clean`,
  `IpNativeStaticRoutes6Clean`, `IpNativeRoutes6CacheCleanStep`, and
  `Last6Fresh r6`. -/
theorem ipNativeEvolvedAt_wrap6_operative
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 16#usize} {hd : layer.Header (Frame U32)}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hFresh : Last6Fresh r6 s)
    (destination : rq.destination = .V6 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Now hd))
    (now : U64) (hMono : s.host.now.val ≤ callTime now) (out : Slice U8)
    (outSize : out.length = hd.requested.bytes.val) :
    ∃ (selected : Option U128) (s' : StackDriven.IpState R MB) (out' : Slice U8) (ev : IpEvolvedEv),
      let frame : StackBoundary.Frame :=
        ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
      let after : Whole.State :=
        { st.q with sent6 := st.q.sent6 ++ [(source6 frame.bytes, destination6 frame.bytes)] }
      (ipLayer R MB).wrap s now rq out = ok (s', out') ∧
      out'.length = out.length ∧
      out'.val.drop 40 = out.val.drop 40 ∧
      s'.host.now.val = max (callTime now) s.host.now.val ∧
      Last6Fresh r6 s' ∧
      redirOf s'.host = redirOf s.host ∧
      IpNativeEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' after ∧
      (IpNativeStaticRoutes4Clean e4 r4 s st.q.paths →
        IpNativeStaticRoutes4Clean e4 r4 s' after.paths) ∧
      (IpNativeStaticRoutes6Clean r6 st.q.paths →
        IpNativeStaticRoutes6Clean r6 after.paths) ∧
      LongestPrefixRoute6 (r6.map toSpecRoute6) (addr6 (destination6 frame.bytes))
        st.q.aged (selected.map UScalar.bv) ∧
      destination6 frame.bytes = wire da.val ∧
      IpNativeEvolvedStep c₀ st ev { st with q := after } ∧
      IpNativeRoutes6CacheCleanStep st ev { st with q := after } ∧
      ipEvolvedBelow c₀ ev = [] ∧
      ipEvolvedAbove c₀ ev = [.send (sendOf rq (wire (out.val.drop hd.len.val)))] ∧
      ipEvolvedUp c₀ ev = [] ∧
      ipEvolvedDown c₀ ev = [.frame frame] ∧
      ipEvolvedTime c₀ ev = some s'.host.now.val ∧
      ((direct6 (hostOf c e4 e6 st.groups4 st.groups6) (wire da.val) = true ∧
          ev = sendEv (.send6 s'.host.now.val (sendOf rq (wire (out.val.drop 40))) [frame] .sent)
            s.host.now (senderOf c e4 e6 r4 r6 s.host.now rq) none selected) ∨
       (direct6 (hostOf c e4 e6 st.groups4 st.groups6) (wire da.val) = false ∧
          ev = .routedWrap6 (.send6 s'.host.now.val (sendOf rq (wire (out.val.drop 40))) [frame] .sent)
            st.q.aged (senderOf c e4 e6 r4 r6 s.host.now rq) selected)) := by
  set dst := core.num.U128.from_be_bytes da
  obtain ⟨sa, nh, args, hLenEq, hBytes40, hTos, hNextHop, hConf, hFit, hPay65⟩ :=
    ipNative_header6_now_arguments_of_fresh atSt.inv hFresh atSt.aged destination header
  obtain ⟨selected, hLongest, hHopEq⟩ := hConf
  have houtLen40 : out.length = 40 + rq.payload.val := outSize.trans hBytes40
  obtain ⟨out', hwb⟩ := args.write e4 st.groups4 st.groups6 r4 nh out (by omega) (by omega)
  obtain ⟨host', hWrap, hNow', _, hRedir, hFresh', hInv'⟩ :=
    ipNativeEvolvedInv_wrap6_exact_with_redirect atSt.inv (fun _ => hMono) args.source destination hwb.write_eq
  let s' : StackDriven.IpState R MB := { s with host := host' }
  let frame : StackBoundary.Frame :=
    ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
  let after : Whole.State :=
    { st.q with sent6 := st.q.sent6 ++ [(source6 frame.bytes, destination6 frame.bytes)] }
  have hInvAfter : IpNativeEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' after :=
    { hInv' with pmax := hInv'.pmax.frame rfl rfl rfl }
  have hFrameEq : frame = ⟨natBytes 16 nh.val, wire out'.val, rq.tos.val⟩ := by
    simp only [frame, hNextHop, hTos, (addrOf_v6 nh).2]
  have hDstBytes : destination6 frame.bytes = wire da.val := hwb.destination_eq
  have hDstNat : destination6 frame.bytes = natBytes 16 dst.val := by
    rw [hDstBytes, u128_from_be_bytes_wire]
  have hKeyEq : Whole.key6 frame.bytes = ⟨true, wire sa.val, natBytes 16 dst.val, rq.tos.val⟩ := by
    simp only [Whole.key6, frame, hwb.source_eq, hwb.destination_eq, hwb.traffic_class_eq,
      dst, u128_from_be_bytes_wire]
  have hFrameLen : frame.bytes.length = 40 + rq.payload.val := by
    change (wire out'.val).length = _
    rw [wire_length]
    exact hwb.length_eq.trans houtLen40
  have hNoFrag : chainHasFragment (v6NextHeader frame.bytes) (v6Payload frame.bytes) = false := by
    simp only [frame, hwb.next_header_eq]
    exact chainHasFragment_nonext _ _ args.p0 args.p43 args.p44 args.p51 args.p60
  let req := sendOf rq (wire (out.val.drop 40))
  have hFamily : req.ipv6 = true := by simp [req, RfcFormIpReading.ipSendOf, destination]
  have hDf : Ipv6DontFragmentHonored req [frame] .sent :=
    fun _ _ => Or.inl ⟨rfl, by simp, fun f mem => (List.mem_singleton.mp mem).symm ▸ hNoFrag⟩
  have hNd : Ipv6NdNoFragment req [frame] :=
    fun _ _ f mem => (List.mem_singleton.mp mem).symm ▸ hNoFrag
  have hLongestAged : LongestPrefixRoute6 (r6.map toSpecRoute6) (addr6 (destination6 frame.bytes))
      st.q.aged (selected.map UScalar.bv) := by
    rw [hDstNat, addr6_natBytes, atSt.aged]
    exact hLongest
  have hLongestReq : LongestPrefixRoute6 (st.routes6.map toSpecRoute6) (addr6 req.destination)
      st.q.aged (selected.map UScalar.bv) := by
    have hReqDst : req.destination = natBytes 16 dst.val := by
      simp [req, RfcFormIpReading.ipSendOf, destination, RfcFormIpReading.ipAddrOf,
        IpLayerSend.ipWire_eq_wire, dst, u128_from_be_bytes_wire]
    rw [atSt.routes6Eq, hReqDst, addr6_natBytes, atSt.aged]
    exact hLongest
  let sender := senderOf c e4 e6 r4 r6 s.host.now rq
  let cfg := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 st.groups4 st.groups6) none selected) sender
  have hSent6 : Whole.Sends6 cfg req frame := by rw [hFrameEq]; exact hwb.built
  have hWithin : frame.bytes.length ≤ min (st.q.cfg6 cfg).mtu6
      (st.q.paths.sendLimit (st.q.cfg6 cfg) (Whole.key6 frame.bytes)) := by
    rw [hKeyEq, hFrameLen]; exact hFit
  have hTosFrame : frame.tos = trafficClass6 frame.bytes := by
    simp only [frame, hTos, hwb.traffic_class_eq]
  have hHostCfg : st.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := atSt.hostConfig_eq
  have hLenVal : hd.len.val = 40 := by rw [hLenEq]; rfl
  by_cases hDir : direct6 (hostOf c e4 e6 st.groups4 st.groups6) (wire da.val) = true
  · let ev : IpEvolvedEv :=
      sendEv (.send6 s'.host.now.val req [frame] .sent) s.host.now sender none selected
    have hDirKey : direct (st.q.cfg6 cfg) true (source6 frame.bytes) (destination6 frame.bytes) = true := by
      change direct6 (hostOf c e4 e6 st.groups4 st.groups6) (destination6 frame.bytes) = true
      rw [hDstBytes]; exact hDir
    have hHopOnLink : frame.nextHop = destination6 frame.bytes := by
      have hNatDir : dst.val / 2 ^ 120 = 255 ∨ dst.val / 2 ^ 118 = 1018 ∨
          e6.any (fun cidr => (cidr.address.bv &&& mask6Of cidr.«prefix».val) ==
            (dst.bv &&& mask6Of cidr.«prefix».val)) = true :=
        (direct6_iff c e4 e6 st.groups4 st.groups6 dst).mp (by rw [← hDstNat, hDstBytes]; exact hDir)
      have hHopEq' : hop6Of (selected.getD c.gateway6) e6 dst = some nh := hHopEq.symm
      unfold hop6Of at hHopEq'
      simp only [hNatDir, ↓reduceIte, Option.some.injEq] at hHopEq'
      rw [hFrameEq, ← hHopEq', hDstNat]
    have hFirstOnLink : FirstHop (st.q.cfg6 cfg) st.q.paths (Whole.key6 frame.bytes) frame.nextHop := by
      rw [hHopOnLink]
      exact FirstHop.onLink hDirKey
    have hCacheSame : CacheAfterSend (st.q.cfg6 cfg) st.q.paths (Whole.key6 frame.bytes) frame.nextHop st.q.paths :=
      ⟨rfl, rfl, rfl, fun _ mem => Or.inl mem, fun hRem => by
        change direct (st.q.cfg6 cfg) true (source6 frame.bytes) (destination6 frame.bytes) = false at hRem
        rw [hDirKey] at hRem; cases hRem⟩
    have hWholeStep : Whole.Step cfg ipChoices st.q (.send6 s'.host.now.val req [frame] .sent) after := by
      refine Whole.StepSend6Facts.step (paths := st.q.paths) (sent6Frag' := st.q.sent6Frag)
        ⟨hFamily, by decide, Or.inl ⟨by simp, rfl⟩, hDf, hNd, ?_, rfl⟩
      exact Or.inr (Or.inl ⟨frame, rfl, hSent6,
        ⟨hFirstOnLink, hCacheSame, Or.inl (Nat.le_min.mp hWithin).2, (Nat.le_min.mp hWithin).1, hTosFrame⟩, rfl⟩)
    have hStep : IpNativeEvolvedStep c₀ st ev { st with q := after } := by
      refine atSt.sendView.send6_step (by simp [Whole.Ev.Reconfig]) rfl rfl atSt.aged
        (fun gw hgw => by rw [hgw] at hLongest; exact hLongest) hWholeStep
    exact ⟨selected, s', out', ev, hWrap, hwb.length_eq, hwb.drop_eq, hNow', hFresh', hRedir,
      hInvAfter, fun clean4 => clean4.of_same_redir_routes hRedir rfl, fun clean6 => clean6,
      hLongestAged, hDstBytes, hStep, by unfold ev sendEv; split <;> exact Or.inr rfl, sendEv_reads.1,
      by rw [hLenVal]; exact sendEv_reads.2.1, sendEv_reads.2.2.1, sendEv_reads.2.2.2.1, sendEv_reads.2.2.2.2,
      Or.inl ⟨hDir, rfl⟩⟩
  · have hRemote : direct6 (hostOf c e4 e6 st.groups4 st.groups6) (wire da.val) = false := Bool.eq_false_iff.mpr hDir
    let ev : IpEvolvedEv :=
      .routedWrap6 (.send6 s'.host.now.val req [frame] .sent) st.q.aged sender selected
    have hFirstProv : FirstHop (st.q.cfg6 cfg)
        (staticRoutePathView st.q.paths (redirOf s.host) true) (Whole.key6 frame.bytes) frame.nextHop := by
      rw [hKeyEq, hFrameEq, Whole.firstHop_cfg6]
      exact (firstHop6_taking rfl).mpr (ipv6_provisionalFirstHop_of_hop6Of atSt.inv.paths hHopEq.symm)
    have hReplay := (staticRouteSendReplay_send6 (now := s'.host.now.val) atSt.inv.paths hFamily
      hSent6 hDf hNd hFirstProv (Or.inl (Nat.le_min.mp hWithin).2) (Nat.le_min.mp hWithin).1
      hTosFrame).1
    have hStep : IpNativeEvolvedStep c₀ st ev { st with q := after } := by
      apply ipNativeEvolvedStep_routedWrap6_of_replay (redir := redirOf s.host)
        ⟨s.host.now, atSt.aged.symm, atSt.sendView.taking _⟩ hLongestReq
      simpa only [hHostCfg] using hReplay
    exact ⟨selected, s', out', ev, hWrap, hwb.length_eq, hwb.drop_eq, hNow', hFresh', hRedir,
      hInvAfter, fun clean4 => clean4.of_same_redir_routes hRedir rfl, fun clean6 => clean6,
      hLongestAged, hDstBytes, hStep, trivial, rfl, by rw [hLenVal]; rfl,
      rfl, rfl, rfl, Or.inr ⟨hRemote, rfl⟩⟩

/-! ### Off-link static IPv6 witness separating `.routedWrap6` from `.routed` -/

private theorem routed_send6_singleton_handsLink
    {c₀ : Config}
    {before after : IpEvolvedState} {now : Nat} {clock : U64} {address : TakenAddress}
    {request : Send} {frame : StackBoundary.Frame} {result : StackBoundary.SendResult}
    {sg4 : Option U32} {sg6 : Option U128}
    (hStep : IpNativeEvolvedStep c₀ before
      (sendEv (.send6 now request [frame] result) clock address sg4 sg6) after) :
    HandsLink6 (before.q.cfg6 (hostConfigTaking (hostConfigWithStatic (before.hostConfig c₀) sg4 sg6) address))
      before.q.paths now frame after.q.paths := by
  obtain ⟨afterState, step, rfl⟩ := sendEv_step_inv rfl hStep
  obtain ⟨paths, _, facts⟩ := Whole.step_send6_facts step
  have hAfter : afterState.paths = paths := by rw [facts.state_eq]
  rcases facts.frames_sent with ⟨empty, _⟩ | ⟨sent, hFrame, _, handed, _⟩ |
      ⟨_, _, _, _, _, _, pkts, _, _, _, hLen, hZip, _, _⟩
  · cases empty
  · obtain rfl := (List.cons.inj hFrame).1
    rwa [hAfter]
  · cases pkts with
    | nil => simp at hLen
    | cons p0 rest =>
      have hNil : rest = [] := by
        have : (1 : Nat) = rest.length + 1 := hLen
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hNil
      have hMem : (p0, frame) ∈ [p0].zip [frame] := by simp
      have hHand := (hZip (p0, frame) hMem).2.2
      rwa [hAfter]

/-- Concrete off-link IPv6 static-route witness: when a live static route selects
a next-hop router distinct from the configured default IPv6 router and there is
no preexisting persistent cache entry at `sendKey req`,
1. the static next hop differs from the default router,
2. the emitted frame uses the static next hop,
3. the on-link event of `.send6 ...` cannot preserve `ConfiguredPaths`,
4. `.routedWrap6 (.send6 ...)` succeeds with exact wrapped bytes and route binding, and
5. the persistent route cache still has no entry at `sendKey req`. -/
theorem ipNativeEvolvedAt_wrap6_offlink_no_preexisting_entry
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 16#usize} {hd : layer.Header (Frame U32)}
    {router : U128}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hFresh : Last6Fresh r6 s)
    (destination : rq.destination = .V6 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Now hd))
    (hRemote : direct6 (hostOf c e4 e6 st.groups4 st.groups6) (wire da.val) = false)
    (hRouterHop : hd.requested.next_hop = .V6 (core.num.U128.to_be_bytes router))
    (hDiffDefault : router ≠ c.gateway6)
    (now : U64) (hMono : s.host.now.val ≤ callTime now) (out : Slice U8)
    (outSize : out.length = hd.requested.bytes.val)
    (hNoEntry : st.q.paths.route (sendKey (sendOf rq (wire (out.val.drop 40)))) = none) :
    ∃ (selected : Option U128) (s' : StackDriven.IpState R MB) (out' : Slice U8),
      let req := sendOf rq (wire (out.val.drop 40))
      let frame : StackBoundary.Frame :=
        ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
      let after : Whole.State :=
        { st.q with sent6 := st.q.sent6 ++ [(source6 frame.bytes, destination6 frame.bytes)] }
      (ipLayer R MB).wrap s now rq out = ok (s', out') ∧
      natBytes 16 router.val ≠ natBytes 16 c.gateway6.val ∧
      frame.nextHop = natBytes 16 router.val ∧
      (¬ ∃ q', IpNativeEvolvedStep c₀ st
          (sendEv (.send6 s'.host.now.val req [frame] .sent) s.host.now
            (senderOf c e4 e6 r4 r6 s.host.now rq) none selected)
          { st with q := q' } ∧
        ConfiguredPaths c (redirOf s'.host) q'.paths) ∧
      IpNativeEvolvedStep c₀ st
        (.routedWrap6 (.send6 s'.host.now.val req [frame] .sent) st.q.aged
          (senderOf c e4 e6 r4 r6 s.host.now rq) selected)
        { st with q := after } ∧
      after.paths.route (sendKey req) = none ∧
      (IpNativeStaticRoutes6Clean r6 st.q.paths → IpNativeStaticRoutes6Clean r6 after.paths) := by
  obtain ⟨selected, s', out', ev, hWrap, _, _, _, _, _, _, _, hClean6, _, hDstBytes, hStep, _,
      _, _, _, _, _, hBranch⟩ :=
    ipNativeEvolvedAt_wrap6_operative atSt hFresh destination header now hMono out outSize
  have hEvEq : ev = .routedWrap6 (.send6 s'.host.now.val (sendOf rq (wire (out.val.drop 40)))
      [⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩] .sent)
      st.q.aged (senderOf c e4 e6 r4 r6 s.host.now rq) selected := by
    rcases hBranch with ⟨hDir, _⟩ | ⟨_, hEq⟩
    · rw [hRemote] at hDir; cases hDir
    · exact hEq
  rw [hEvEq] at hStep
  have hBytesDiff : natBytes 16 router.val ≠ natBytes 16 c.gateway6.val := fun hEq =>
    hDiffDefault (UScalar.eq_of_val_eq (natBytes16_inj _ _ (u128_lt router) (u128_lt c.gateway6) hEq))
  have hFrameHop : (⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩ :
      StackBoundary.Frame).nextHop = natBytes 16 router.val := by
    simp only [hRouterHop, (addrOf_v6 router).2]
  refine ⟨selected, s', out', hWrap, hBytesDiff, hFrameHop, ?_, hStep, hNoEntry, hClean6⟩
  rintro ⟨q', hRouted, hPaths'⟩
  have hHand := routed_send6_singleton_handsLink hRouted
  have hRemCfg : direct (st.q.cfg6 (hostConfigTaking (hostConfigWithStatic (st.hostConfig c₀) none selected)
        (senderOf c e4 e6 r4 r6 s.host.now rq)))
      true (source6 (wire out'.val)) (destination6 (wire out'.val)) = false := by
    change direct6 (st.hostConfig c₀) (destination6 (wire out'.val)) = false
    rw [atSt.hostConfig_eq, hDstBytes]
    exact hRemote
  have hFound := hHand.2.1.2.2.2.2 hRemCfg
  have hDefEq := (hPaths'.entries6 _ (List.mem_of_find?_eq_some hFound) rfl).2
  exact hBytesDiff (hFrameHop.symm.trans hDefEq)

/-! ### Operative IPv6 `headerRefusal` under `IpNativeStaticRoutes6Clean` -/

/-- Lift a native IPv6 link refusal (`headerRefusal`) after `Host.header_for = ok (.Now hd)`
into `IpNativeEvolvedRel` across `68..65535` and arbitrary `r4`/`r6` under
`IpNativeStaticRoutes6Clean` and `Last6Fresh r6 s`, emitting
`sendEv (.send6Unsent ...)` directly on unmodified `st.q.paths`. -/
theorem ipNativeEvolvedAt_headerRefusal_v6
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 16#usize} {hd : layer.Header (Frame U32)}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (clean6 : IpNativeStaticRoutes6Clean r6 st.q.paths)
    (hFresh : Last6Fresh r6 s)
    (nonempty : r6 ≠ [])
    (destination : rq.destination = .V6 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Now hd))
    (f : fictionet_interface_datagrams.SendRefusal) (selectedLink : Bool) :
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ g, headerRefusal (ipLayer R MB) s hd.len selectedLink f = ok g ∧
      sendRefusalOf g = sendRefusalOf f ∧
      ∀ now : U64, ∃ es,
        IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s (l ++ es)
          (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨selected, step⟩ := atSt.sendView.unsent6_step (entries := st.q.paths.routes) atSt.inv
    (fun _ chosen src tos => by
      have first := ipv6_provisionalFirstHop_of_hop6Of (e4 := e4) (g4 := st.groups4) (g6 := st.groups6)
        (src := src) (tos := tos) atSt.inv.paths chosen
      rwa [clean6.staticRoutePathView_eq (redirOf s.host) nonempty] at first)
    hFresh atSt.aged destination header
  obtain ⟨g, hRef, hSameReason⟩ := configured_headerRefusal_ok s hd.len f selectedLink
  refine ⟨g, hRef, hSameReason, fun now => ?_⟩
  obtain ⟨below, above, up, down, time⟩ := sendEv_reads
  exact ⟨[_], ipNativeEvolvedRel_headerRefusal_of_step atSt hSameReason
    (step ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now) (sendRefusalOf f)) below above down up time now⟩

end NativeRoute6OperativeWrap

#print axioms ipNativeEvolvedStep_routedWrap6_of_replay
#print axioms ipNativeEvolvedStep_routedWrap6_preserves_routes
#print axioms ipNativeEvolvedStep_routedWrap6_preserves_route_lookup
#print axioms ipNativeEvolvedAt_wrap6_operative
#print axioms ipNativeEvolvedAt_wrap6_offlink_no_preexisting_entry
#print axioms ipNativeEvolvedAt_headerRefusal_v6

end StackGlue.Poll

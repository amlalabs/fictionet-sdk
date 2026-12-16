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
   `Last6Fresh r6 s` alone, retaining `.routed` on on-link sends with unchanged
   persistent routes and emitting `.routedWrap6` on off-link sends while
   preserving `IpNativeStaticRoutes4Clean`, `IpNativeStaticRoutes6Clean`,
   `IpNativeRoutes6CacheCleanStep`, and `Last6Fresh r6`;
3. `ipNativeEvolvedAt_wrap6_offlink_no_preexisting_entry`: concrete witness
   for an off-link IPv6 static-route send whose selected router differs from the
   default router with no preexisting cache entry, proving unmodified `.routed`
   cannot preserve `ConfiguredPaths`, `.routedWrap6` succeeds with the static next hop
   on the emitted frame, and the persistent cache still has no entry;
4. `ipNativeEvolvedAt_headerRefusal_v6`: lifts native IPv6 `headerRefusal` into
   `IpNativeEvolvedRel` via existing `.routed (.send6Unsent ...)` under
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
    {sg6 : Option U128} {redir : Option (U32 × U32 × U8 × U32)} {q' : Whole.State}
    (longest : LongestPrefixRoute6 (st.routes6.map toSpecRoute6) (addr6 req.destination)
      st.q.aged (sg6.map UScalar.bv))
    (replay : StaticRouteSendReplay (hostConfigWithStatic (st.hostConfig c₀) none sg6)
      st.q redir true (.send6 now req [fr] .sent) q') :
    IpNativeEvolvedStep c₀ st
      (.routedWrap6 (.send6 now req [fr] .sent) st.q.aged sg6)
      { st with q := q' } := by
  refine ⟨now, req, fr, q', rfl, rfl, longest, ?_, rfl⟩
  rw [routedWrap6PathView_eq_staticRoutePathView st.q.paths redir]
  exact replay

/-- Every `.routedWrap6` step restores the persistent route list verbatim. -/
theorem ipNativeEvolvedStep_routedWrap6_preserves_routes
    {c₀ : Config}
    {st st' : IpEvolvedState} {ev : Whole.Ev} {lookupNow : Nat} {sg6 : Option U128}
    (step : IpNativeEvolvedStep c₀ st (.routedWrap6 ev lookupNow sg6) st') :
    st'.q.paths.routes = st.q.paths.routes := by
  obtain ⟨_, _, _, _, _, _, _, ⟨_, _, rfl⟩, rfl⟩ := step
  rfl

/-- Every `.routedWrap6` step preserves persistent route lookup at every key:
if no persistent entry existed before `wrap`, none exists afterward. -/
theorem ipNativeEvolvedStep_routedWrap6_preserves_route_lookup
    {c₀ : Config}
    {st st' : IpEvolvedState} {ev : Whole.Ev} {lookupNow : Nat} {sg6 : Option U128}
    (step : IpNativeEvolvedStep c₀ st (.routedWrap6 ev lookupNow sg6) st')
    (k : PathKey) :
    st'.q.paths.route k = st.q.paths.route k := by
  unfold HostPaths.route
  rw [ipNativeEvolvedStep_routedWrap6_preserves_routes step]

/-! ### Direct IPv6 argument extraction on `IpNativeEvolvedInv` from `Last6Fresh` -/

theorem ipNative_header6_now_arguments_of_fresh
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {rq : IpSend U32 Unit} {da : Array U8 16#usize}
    {hd : layer.Header (Frame U32)}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hFresh : Last6Fresh r6 s) (aged : q.aged = s.host.now.val)
    (destination : rq.destination = .V6 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Now hd)) :
    let dst := core.num.U128.from_be_bytes da
    ∃ (sa : Array U8 16#usize) (nh : U128),
      rq.source = .V6 sa ∧
      hd.len = 40#usize ∧
      hd.requested.bytes.val = 40 + rq.payload.val ∧
      hd.requested.tos = rq.tos ∧
      hd.requested.next_hop = .V6 (core.num.U128.to_be_bytes nh) ∧
      ConfiguredHop6 c e6 r6 s.host.now dst (some nh) ∧
      40 + rq.payload.val ≤ min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
        (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6))
          ⟨true, wire sa.val, natBytes 16 dst.val, rq.tos.val⟩) ∧
      rq.payload.val ≤ 65535 ∧
      rq.protocol.val ≠ 0 ∧ rq.protocol.val ≠ 43 ∧ rq.protocol.val ≠ 44 ∧
      rq.protocol.val ≠ 46 ∧ rq.protocol.val ≠ 50 ∧ rq.protocol.val ≠ 51 ∧
      rq.protocol.val ≠ 59 ∧ rq.protocol.val ≠ 60 ∧
      dst.val ≠ 0 ∧ dst.val ≠ 1 ∧
      ¬ (dst.val / 2 ^ 120 = 255 ∧ (dst.val / 2 ^ 112) % 16 = 0) ∧
      (core.num.U128.from_be_bytes sa).val ≠ 1 ∧
      (core.num.U128.from_be_bytes sa).val / 2 ^ 120 ≠ 255 ∧
      (((core.num.U128.from_be_bytes sa).val = 0 ∧ Initialization6Send (sendOf rq []) = true) ∨
       ((core.num.U128.from_be_bytes sa).val ≠ 0 ∧
         e6.any (fun e => e.address == core.num.U128.from_be_bytes sa) = true)) := by
  dsimp only
  set dst := core.num.U128.from_be_bytes da
  obtain ⟨o, post⟩ := ipNativeEvolvedInv_header_v6 inv hFresh aged destination
  have hEqO : o = .Now hd := Library.ok_inj (post.header_eq.symm.trans header)
  obtain ⟨_, _, _, hBytes, hTos, hNowDst, _, _⟩ := post.now hd hEqO
  simp only [destination] at hNowDst
  obtain ⟨sa, nh, hSrcEq, hLenEq, hNextHop, hConf⟩ := hNowDst
  have hBytes40 : hd.requested.bytes.val = 40 + rq.payload.val := by
    rw [hBytes, hLenEq]; rfl
  have hrun := (IpEffect.header_for_effect (ipMem R MB) s.host rq (.Now hd)).mp header
  have hRouteAndLim :
      ∃ nextHop limit,
        Host.route6_for (ipMem R MB) s.host rq dst = ok (.Ok (some nextHop)) ∧
        Host.payload_max6 (ipMem R MB) s.host dst = ok limit ∧
        rq.payload.val ≤ limit.val ∧ rq.payload.val ≤ s.host.payload_max.2.val := by
    cases hrun with
    | unspecified hde _ _ _ _ _ _ | held hde _ _ _ _ _ _ | anyIp hde _ _ _ _ _ _ _ =>
      rw [destination] at hde; cases hde
    | v6 hde hfound hht =>
      obtain rfl := addresses.Address.V6.inj (destination.symm.trans hde)
      have hhop := (IpEffect.hop6_for_effect (ipMem R MB) s.host rq dst _).mp hfound
      cases hhop with
      | noHop _ _ =>
        have htr := (IpEffect.header_to_effect rq v6.HEADER s.host.payload_max.2 none _).mp hht
        cases htr
      | fits hrt hlim hle =>
        have htr := (IpEffect.header_to_effect rq v6.HEADER s.host.payload_max.2 _ _).mp hht
        cases htr with
        | now hlink _ _ =>
          exact ⟨_, _, hrt, hlim, le_of_not_gt hle, le_of_not_gt hlink⟩
    | v6Refused hde hfound =>
      obtain rfl := addresses.Address.V6.inj (destination.symm.trans hde)
      have hhop := (IpEffect.hop6_for_effect (ipMem R MB) s.host rq dst _).mp hfound
      cases hhop with
      | refused hrt =>
        have hrtRun := (IpEffect.route6_for_effect (ipMem R MB) s.host rq dst _).mp hrt
        cases hrtRun with
        | checked _ _ _ _ _ _ _ hpick =>
          cases hpick with
          | lookup _ _ hlu => cases hlu
  obtain ⟨nextHop, limit, hrt0, hlim0, hleLim, hleLink⟩ := hRouteAndLim
  obtain ⟨r6cap, hr6cap, hr6capv⟩ := inv.payload_max6_at s.host.now (fun _ => aged) dst (wire sa.val) rq.tos.val
  have hLimEq : r6cap = limit := Library.ok_inj (hr6cap.symm.trans hlim0)
  rw [hLimEq] at hr6capv
  have hPay65 : rq.payload.val ≤ 65535 := by
    have hpm := inv.pmax.payload6
    omega
  have hFit : 40 + rq.payload.val ≤ min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
      (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6))
        ⟨true, wire sa.val, natBytes 16 dst.val, rq.tos.val⟩) := by
    omega
  have hrtRun := (IpEffect.route6_for_effect (ipMem R MB) s.host rq dst (.Ok (some nextHop))).mp hrt0
  cases hrtRun with
  | checked hse plain hd112 hd120 hd_ok hs120 hs_fine hpick =>
    rename_i sa' high16 high8 first
    obtain rfl := addresses.Address.V6.inj (hSrcEq.symm.trans hse)
    set src := core.num.U128.from_be_bytes sa
    unfold IpEffect.extensionProtocol6 at plain
    push Not at plain
    obtain ⟨hp0, hp43, hp44, hp46, hp50, hp51, hp59, hp60⟩ := plain
    obtain ⟨d112, hd112', hd112v⟩ := ok_of_spec (show dst >>> 112#i32 ⦃ r => r.val = dst.val / 2 ^ 112 ⦄ by
      step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
    obtain ⟨d120, hd120', hd120v⟩ := ok_of_spec (show dst >>> 120#i32 ⦃ r => r.val = dst.val / 2 ^ 120 ⦄ by
      step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
    obtain ⟨s120, hs120', hs120v⟩ := ok_of_spec (show src >>> 120#i32 ⦃ r => r.val = src.val / 2 ^ 120 ⦄ by
      step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
    obtain rfl := Library.ok_inj (hd112'.symm.trans hd112)
    obtain rfl := Library.ok_inj (hd120'.symm.trans hd120)
    obtain rfl := Library.ok_inj (hs120'.symm.trans hs120)
    have hlow4_val : (UScalar.cast .U8 d112 &&& 15#u8).val = (dst.val / 2 ^ 112) % 16 := by
      simp only [UScalar.val_and, UScalar.cast_val_eq, hd112v]
      have h15 : (15#u8 : U8).val = 2 ^ 4 - 1 := rfl
      rw [h15, Nat.and_two_pow_sub_one_eq_mod]
      change (dst.val / 2 ^ 112 % 256) % 16 = _
      omega
    have hd0 : dst.val ≠ 0 := fun h => hd_ok (by
      unfold IpEffect.destinationRefused6
      have h0 : dst = 0#u128 := UScalar.eq_of_val_eq (by rw [h]; rfl)
      simp [h0])
    have hd1 : dst.val ≠ 1 := fun h => hd_ok (by
      unfold IpEffect.destinationRefused6
      have h1 : dst = 1#u128 := UScalar.eq_of_val_eq (by rw [h]; rfl)
      simp [h1])
    have hdmc : ¬ (dst.val / 2 ^ 120 = 255 ∧ (dst.val / 2 ^ 112) % 16 = 0) := by
      rintro ⟨h1, h2⟩
      apply hd_ok
      unfold IpEffect.destinationRefused6
      have hd120eq : d120 = 255#u128 := UScalar.eq_of_val_eq (by rw [hd120v, h1]; rfl)
      have hlow4Eq : (UScalar.cast .U8 d112 &&& 15#u8) = 0#u8 :=
        UScalar.eq_of_val_eq (by rw [hlow4_val, h2]; rfl)
      simp [hd120eq, hlow4Eq]
    have hs1 : src.val ≠ 1 := fun h => hs_fine (by
      unfold IpEffect.sourceRefused6
      have h1 : src = 1#u128 := UScalar.eq_of_val_eq (by rw [h]; rfl)
      simp [h1])
    have hsmc : src.val / 2 ^ 120 ≠ 255 := fun h => hs_fine (by
      unfold IpEffect.sourceRefused6
      have hs120eq : s120 = 255#u128 := UScalar.eq_of_val_eq (by rw [hs120v, h]; rfl)
      simp [hs120eq])
    have hs_ok : (src.val = 0 ∧ Initialization6Send (sendOf rq []) = true) ∨
        (src.val ≠ 0 ∧ e6.any (fun e => e.address == src) = true) := by
      cases hpick with
      | unspecified hzero hinit _ =>
        have hi := initialization6_eq rq rq da [] destination rfl rfl rfl
        have hboot : Initialization6Send (sendOf rq []) = true := Library.ok_inj (hi.symm.trans hinit)
        exact Or.inl ⟨by rw [hzero]; rfl, hboot⟩
      | cached hne hcache _ =>
        rcases hlast6 : s.host.last6 with ⟨lsrc, ldst, lhop⟩
        cases lhop with
        | none => simp [IpEffect.cachedHop6, hlast6] at hcache
        | some nh0 =>
          simp only [IpEffect.cachedHop6, hlast6] at hcache
          split at hcache
          · next hhit =>
            obtain ⟨rfl, rfl⟩ := hhit
            have hany := (inv.routeCache.last6_valid src dst nh0 hlast6).1
            exact Or.inr ⟨fun h => hne (UScalar.eq_of_val_eq (by rw [h]; rfl)),
              by simpa [beq_iff_eq] using hany⟩
          · cases hcache
      | lookup hne _ hlu =>
        cases hlu with
        | held hholds _ =>
          obtain ⟨s6, hs6, hs6le, hs6eq⟩ := inv.addr6
          obtain ⟨b, hb, hbv⟩ := ok_of_spec (holds6_spec (ipMem R MB) s.host s6 hs6 hs6le src)
          have hbTrue : b = true := Library.ok_inj (hb.symm.trans hholds)
          rw [hbTrue, hs6eq] at hbv
          have hany : e6.any (fun e => e.address == src) = true := by
            have hcongr : (e6.any fun e => e.address == src) =
                (e6.any fun e => decide (e.address = src)) :=
              List.any_congr rfl fun e => by by_cases h : e.address = src <;> simp [h]
            rw [hcongr, ← hbv]
          exact Or.inr ⟨fun h => hne (UScalar.eq_of_val_eq (by rw [h]; rfl)), hany⟩
        | anyIp _ hany _ =>
          rw [IpLayerAnyIpOff.any_ip_ours6_off (ipMem R MB) s.host src
            (by rw [inv.cfgEq]; exact inv.anyIpOff)] at hany
          cases Library.ok_inj hany
    exact ⟨sa, nh, hSrcEq, hLenEq, hBytes40, hTos, hNextHop, hConf, hFit, hPay65,
      hp0, hp43, hp44, hp46, hp50, hp51, hp59, hp60, hd0, hd1, hdmc, hs1, hsmc, hs_ok⟩

/-! ### Operative IPv6 static-route wrap on `IpNativeEvolvedAt` -/

/-- Operative native IPv6 `wrap` on `IpNativeEvolvedAt` for arbitrary live
static routes `r4`/`r6` across the full `68..65535` device MTU range and any
monotonic clock `now` (`s.host.now.val ≤ callTime now`) under `Last6Fresh r6 s`:
- Retains `.routed (.send6 ...)` on on-link sends with unchanged persistent routes;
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
          ev = .routed (.send6 s'.host.now.val (sendOf rq (wire (out.val.drop 40))) [frame] .sent)
            st.q.aged none selected) ∨
       (direct6 (hostOf c e4 e6 st.groups4 st.groups6) (wire da.val) = false ∧
          ev = .routedWrap6 (.send6 s'.host.now.val (sendOf rq (wire (out.val.drop 40))) [frame] .sent)
            st.q.aged selected)) := by
  set dst := core.num.U128.from_be_bytes da
  obtain ⟨sa, nh, hSrcEq, hLenEq, hBytes40, hTos, hNextHop, hConf, hFit, hPay65,
      hp0, hp43, hp44, hp46, hp50, hp51, hp59, hp60, hd0, hd1, hdmc, hs1, hsmc, hs_ok⟩ :=
    ipNative_header6_now_arguments_of_fresh atSt.inv hFresh atSt.aged destination header
  obtain ⟨selected, hLongest, hHopEq⟩ := hConf
  have houtLen40 : out.length = 40 + rq.payload.val := outSize.trans hBytes40
  obtain ⟨out', hwb⟩ := ipv6_built_of_write c e4 e6 st.groups4 st.groups6 rq sa da nh out hSrcEq destination
    (by omega) (by omega) hp0 hp43 hp44 hp46 hp50 hp51 hp59 hp60 hd0 hd1 hdmc hs1 hsmc hs_ok
  obtain ⟨host', hWrap, hNow', _, hRedir, hFresh', hInv'⟩ :=
    ipNativeEvolvedInv_wrap6_exact_with_redirect atSt.inv (fun _ => hMono) hSrcEq destination hwb.write_eq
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
    exact chainHasFragment_nonext _ _ hp0 hp43 hp44 hp51 hp60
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
  let cfg := hostConfigWithStatic (hostOf c e4 e6 st.groups4 st.groups6) none selected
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
      .routed (.send6 s'.host.now.val req [frame] .sent) st.q.aged none selected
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
      refine atSt.step_routed (by simp [Whole.Ev.Reconfig]) (fun _ h => by cases h)
        (fun gw hgw => ?_) hWholeStep
      rw [hgw] at hLongestAged
      exact ⟨addr6 (destination6 frame.bytes), by rw [← atSt.aged]; exact hLongestAged⟩
    exact ⟨selected, s', out', ev, hWrap, hwb.length_eq, hwb.drop_eq, hNow', hFresh', hRedir,
      hInvAfter, fun clean4 => clean4.of_same_redir_routes hRedir rfl, fun clean6 => clean6,
      hLongestAged, hDstBytes, hStep, Or.inr rfl, rfl, by rw [hLenVal]; rfl,
      rfl, rfl, rfl, Or.inl ⟨hDir, rfl⟩⟩
  · have hRemote : direct6 (hostOf c e4 e6 st.groups4 st.groups6) (wire da.val) = false := Bool.eq_false_iff.mpr hDir
    let ev : IpEvolvedEv :=
      .routedWrap6 (.send6 s'.host.now.val req [frame] .sent) st.q.aged selected
    have hFirstProv : FirstHop (st.q.cfg6 cfg)
        (staticRoutePathView st.q.paths (redirOf s.host) true) (Whole.key6 frame.bytes) frame.nextHop := by
      rw [hKeyEq, hFrameEq, Whole.firstHop_cfg6]
      exact ipv6_provisionalFirstHop_of_hop6Of atSt.inv.paths hHopEq.symm
    have hReplay := (staticRouteSendReplay_send6 (now := s'.host.now.val) atSt.inv.paths hFamily
      hSent6 hDf hNd hFirstProv (Or.inl (Nat.le_min.mp hWithin).2) (Nat.le_min.mp hWithin).1
      hTosFrame).1
    have hStep : IpNativeEvolvedStep c₀ st ev { st with q := after } := by
      apply ipNativeEvolvedStep_routedWrap6_of_replay (redir := redirOf s.host) hLongestReq
      simpa only [hHostCfg] using hReplay
    exact ⟨selected, s', out', ev, hWrap, hwb.length_eq, hwb.drop_eq, hNow', hFresh', hRedir,
      hInvAfter, fun clean4 => clean4.of_same_redir_routes hRedir rfl, fun clean6 => clean6,
      hLongestAged, hDstBytes, hStep, trivial, rfl, by rw [hLenVal]; rfl,
      rfl, rfl, rfl, Or.inr ⟨hRemote, rfl⟩⟩

/-! ### Off-link static IPv6 witness separating `.routedWrap6` from `.routed` -/

private theorem routed_send6_singleton_handsLink
    {c₀ : Config}
    {before after : IpEvolvedState} {now lookupNow : Nat}
    {request : Send} {frame : StackBoundary.Frame} {result : StackBoundary.SendResult}
    {sg4 : Option U32} {sg6 : Option U128}
    (hStep : IpNativeEvolvedStep c₀ before
      (.routed (.send6 now request [frame] result) lookupNow sg4 sg6) after) :
    HandsLink6 (before.q.cfg6 (hostConfigWithStatic (before.hostConfig c₀) sg4 sg6))
      before.q.paths now frame after.q.paths := by
  obtain ⟨_, _, _, _, afterState, step, rfl⟩ := hStep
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
3. unmodified `.routed (.send6 ...)` cannot preserve `ConfiguredPaths`,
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
          (.routed (.send6 s'.host.now.val req [frame] .sent) st.q.aged none selected)
          { st with q := q' } ∧
        ConfiguredPaths c (redirOf s'.host) q'.paths) ∧
      IpNativeEvolvedStep c₀ st
        (.routedWrap6 (.send6 s'.host.now.val req [frame] .sent) st.q.aged selected)
        { st with q := after } ∧
      after.paths.route (sendKey req) = none ∧
      (IpNativeStaticRoutes6Clean r6 st.q.paths → IpNativeStaticRoutes6Clean r6 after.paths) := by
  obtain ⟨selected, s', out', ev, hWrap, _, _, _, _, _, _, _, hClean6, _, hDstBytes, hStep, _,
      _, _, _, _, _, hBranch⟩ :=
    ipNativeEvolvedAt_wrap6_operative atSt hFresh destination header now hMono out outSize
  have hEvEq : ev = .routedWrap6 (.send6 s'.host.now.val (sendOf rq (wire (out.val.drop 40)))
      [⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩] .sent)
      st.q.aged selected := by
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
  have hRemCfg : direct (st.q.cfg6 (hostConfigWithStatic (st.hostConfig c₀) none selected))
      true (source6 (wire out'.val)) (destination6 (wire out'.val)) = false := by
    change direct6 (st.hostConfig c₀) (destination6 (wire out'.val)) = false
    rw [atSt.hostConfig_eq, hDstBytes]
    exact hRemote
  have hFound := hHand.2.1.2.2.2.2 hRemCfg
  have hDefEq := ((hPaths'.2.2.1 _ (List.mem_of_find?_eq_some hFound)).1 rfl).2
  exact hBytesDiff (hFrameHop.symm.trans hDefEq)

/-! ### Operative IPv6 `headerRefusal` under `IpNativeStaticRoutes6Clean` -/

/-- Lift a native IPv6 link refusal (`headerRefusal`) after `Host.header_for = ok (.Now hd)`
into `IpNativeEvolvedRel` across `68..65535` and arbitrary `r4`/`r6` under
`IpNativeStaticRoutes6Clean` and `Last6Fresh r6 s`, emitting existing
`.routed (.send6Unsent ...)` directly on unmodified `st.q.paths`. -/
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
  set dst := core.num.U128.from_be_bytes da
  obtain ⟨sa, nh, hSrcEq, hLenEq, hBytes40, hTos, hNextHop, hConf, _, hPay65,
      hp0, hp43, hp44, hp46, hp50, hp51, hp59, hp60, hd0, hd1, hdmc, hs1, hsmc, hs_ok⟩ :=
    ipNative_header6_now_arguments_of_fresh atSt.inv hFresh atSt.aged destination header
  obtain ⟨selected, hLongest, hHopEq⟩ := hConf
  obtain ⟨g, hRef, hSameReason⟩ := configured_headerRefusal_ok s hd.len f selectedLink
  refine ⟨g, hRef, hSameReason, fun now => ?_⟩
  let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
  let cfg := hostConfigWithStatic (hostOf c e4 e6 st.groups4 st.groups6) none selected
  let reqSpec := RfcFormIpReading.ipRequestOf rq
  let evWhole := Whole.Ev.send6Unsent (r.clock l now) reqSpec (sendRefusalOf f)
    (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val
  let ev : IpEvolvedEv := .routed evWhole st.q.aged none selected
  have hFirst : FirstHop cfg st.q.paths (sendKey (sendOf rq [])) (addrOf hd.requested.next_hop) := by
    have hProv := ipv6_provisionalFirstHop_of_hop6Of (e4 := e4) (g4 := st.groups4) (g6 := st.groups6)
      (src := wire sa.val) (tos := rq.tos.val) atSt.inv.paths hHopEq.symm
    rw [clean6.staticRoutePathView_eq (redirOf s.host) nonempty] at hProv
    rw [hNextHop, (addrOf_v6 nh).2]
    simpa only [cfg, sendKey, sendOf, RfcFormIpReading.ipSendOf, hSrcEq, destination,
      RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire, dst, u128_from_be_bytes_wire] using hProv
  have hPacket : ∀ pay : List UInt8, pay.length = rq.payload.val →
      ∃ fr, Ipv6Built cfg (sendOf rq pay) fr ∧
        hd.requested.bytes.val = fr.bytes.length ∧ hd.requested.tos.val = rq.tos.val := by
    intro pay hPayLen
    have hBound : 40 + pay.length ≤ Usize.max := by
      have h65u : (65575#usize : Usize).val ≤ Usize.max := by scalar_tac
      change 65575 ≤ Usize.max at h65u
      omega
    let buf := mkBuf 40 pay hBound
    obtain ⟨out', hwb⟩ := ipv6_built_of_write c e4 e6 st.groups4 st.groups6 rq sa da nh buf hSrcEq destination
      (by rw [mkBuf_length, hPayLen]; omega) (by rw [mkBuf_length, hPayLen]; omega)
      hp0 hp43 hp44 hp46 hp50 hp51 hp59 hp60 hd0 hd1 hdmc hs1 hsmc hs_ok
    have hBuilt := hwb.built
    rw [show wire (buf.val.drop 40) = pay by rw [wire_drop]; exact mkBuf_drop 40 pay hBound] at hBuilt
    refine ⟨⟨natBytes 16 nh.val, wire out'.val, rq.tos.val⟩, hBuilt, ?_, congrArg UScalar.val hTos⟩
    change hd.requested.bytes.val = (wire out'.val).length
    rw [wire_length, show out'.val.length = out'.length from rfl, hwb.length_eq,
      mkBuf_length, hPayLen, hBytes40]
  have hWholeStep : Whole.Step cfg ipChoices st.q evWhole st.q := by
    refine Whole.StepSend6UnsentFacts.step ⟨fun pay hPayLen => ?_, rfl⟩
    obtain ⟨fr, hBuilt, hSize, hTraffic⟩ := hPacket pay hPayLen
    have hSendEq : reqSpec.send pay = sendOf rq pay := RfcFormIpReading.ipRequestOf_send rq pay
    rw [hSendEq]
    have hKeyPay : sendKey (sendOf rq pay) = sendKey (sendOf rq []) := rfl
    exact ⟨hBuilt.1, Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩,
      (fun _ _ => Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))),
      by rw [hKeyPay]; exact hFirst, ⟨fr, hBuilt, hSize, hTraffic⟩⟩
  have hStep : IpNativeEvolvedStep c₀ st ev st := by
    refine atSt.step_routed (by simp [evWhole, Whole.Ev.Reconfig]) (fun _ h => by cases h)
      (fun gw hgw => ?_) hWholeStep
    rw [hgw] at hLongest
    exact ⟨dst.bv, hLongest⟩
  exact ⟨[ev], ipNativeEvolvedRel_headerRefusal_of_step atSt hSameReason hStep
    rfl rfl rfl rfl rfl now⟩

end NativeRoute6OperativeWrap

#print axioms ipNativeEvolvedStep_routedWrap6_of_replay
#print axioms ipNativeEvolvedStep_routedWrap6_preserves_routes
#print axioms ipNativeEvolvedStep_routedWrap6_preserves_route_lookup
#print axioms ipNativeEvolvedAt_wrap6_operative
#print axioms ipNativeEvolvedAt_wrap6_offlink_no_preexisting_entry
#print axioms ipNativeEvolvedAt_headerRefusal_v6

end StackGlue.Poll

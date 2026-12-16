import StackProofs.Top.Glue.PollNativeRoutedLiftWrap4
import StackProofs.Top.Glue.PollNativeRoute6OperativeWrap

/-! Lifted IPv6 `Ip.wrap`, static-route send replay, and IPv4/IPv6 operative
wrap replay helpers on `IpNativeRoutedInv`:
1. `ipNativeRoutedInv_wrap6_exact_with_redirect` & `ipNativeRoutedInv_wrap6_exact`:
   exact IPv6 `Ip.wrap` writebacks over `68..65535` and arbitrary `r4`/`r6`,
   preserving active IPv4 Redirect, `Last6Fresh r6`, `IpNativeRoutedInv`, and
   `IpNativeStaticRoutes6Clean`;
2. `staticRouteSendReplay_send6_routed`: IPv6 provisional static-route send
   replay on `RoutedPathsInv`;
3. `ipNativeRoutedInv_wrap4_static_replay_rebuild`: end-to-end IPv4 `wrap4`
   provisional static-route replay + `IpNativeRoutedInv` rebuild. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedLiftWrap6

variable {R MB : Usize}

/-- Exact native IPv6 `Ip.wrap` writeback on `IpNativeRoutedInv` across the
full `68..65535` link MTU range with arbitrary live static routes `r4`/`r6`,
under `r6 ≠ [] → s.host.now.val ≤ callTime now`. Preserves `IpNativeRoutedInv`,
active IPv4 Redirect, `q.paths` (`IpNativeStaticRoutes6Clean`), and `Last6Fresh r6`. -/
theorem ipNativeRoutedInv_wrap6_exact_with_redirect
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {rq : IpSend U32 Unit} {sa da : Array U8 16#usize} {now : U64} {out out' : Slice U8}
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (hMono6 : r6 ≠ [] → s.host.now.val ≤ Machines.callTime now)
    (hsrc_eq : rq.source = .V6 sa) (hdst_eq : rq.destination = .V6 da)
    (hw : fictionet_proto_ip.ipv6.write out
        { traffic_class := rq.tos, flow_label := 0#u32, next_header := rq.protocol,
          hop_limit := rq.hop_limit.getD c.hop_limit, source := core.num.U128.from_be_bytes sa,
          destination := core.num.U128.from_be_bytes da } = ok (true, out')) :
    ∃ host_new,
      (ipLayer R MB).wrap s now rq out = ok ({ s with host := host_new }, out') ∧
      host_new.now.val = max (Machines.callTime now) s.host.now.val ∧
      host_new.icmp = s.host.icmp ∧
      redirOf host_new = redirOf s.host ∧
      Last6Fresh r6 { s with host := host_new } ∧
      IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := host_new } q := by
  obtain ⟨s6, hs6, hs6le, hs6eq⟩ := hinv.addr6
  have hcfg := hinv.cfgEq
  set src128 := core.num.U128.from_be_bytes sa
  set dst128 := core.num.U128.from_be_bytes da
  let eff : U64 := if callNow now > s.host.now then callNow now else s.host.now
  have heff_ok : (if callNow now > s.host.now then ok (callNow now) else ok s.host.now) = ok eff := by
    dsimp only [eff]; split_ifs <;> rfl
  have heff_val : eff.val = max (Machines.callTime now) s.host.now.val := by
    simpa [eff, Machines.callTime] using ipEff_val now s.host.now
  have heff_ge : s.host.now.val ≤ eff.val := by omega
  have heff_lt : eff.val < U64.max := by
    have := hinv.nowBelowMax; rw [heff_val]; unfold Machines.callTime; omega
  let hBase := { s.host with config := s.host.config, now := eff }
  have hinvBase : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := hBase } q :=
    hinv.with_now heff_ge heff_lt
  have hwrap_step : (ipLayer R MB).wrap s now rq out = (do
      let host1 ← if (s.host.routes6_len != 0#usize) = true then
          Host.set_now (ipMem R MB) hBase (callNow now) else ok hBase
      let (host2, out1) ← wrap6 (ipMem R MB) host1 rq.tos rq.protocol (rq.hop_limit.getD c.hop_limit) sa da out
      ok ({ s with host := host2 }, out1)) := by
    change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
      (ipMem R MB) s now rq out = _
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
    rw [call_time_eq, bind_ok, heff_ok, bind_ok]
    cases hhl : rq.hop_limit with
    | none =>
      simp only [bind_ok, hsrc_eq, hdst_eq, Option.getD_none, hBase]
      rw [show s.host.config.hop_limit = c.hop_limit by rw [hcfg]]; rfl
    | some h =>
      simp only [bind_ok, hsrc_eq, hdst_eq, Option.getD_some, hBase]; rfl
  by_cases hr6 : r6 = []
  · subst hr6
    have hr6z : s.host.routes6_len = 0#usize := hinv.routes6_empty_iff.mpr rfl
    have hne6 : (s.host.routes6_len != 0#usize) = false := by rw [hr6z]; rfl
    have hr6_0 : ¬ (s.host.routes6_len > 0#usize) := by rw [hr6z]; scalar_tac
    obtain ⟨last6_new, hlast6_step, hlast6_inv⟩ :
        ∃ l6 : U128 × U128 × Option U128,
          (if ((hBase.last6.1 != src128) || (hBase.last6.2.1 != dst128)) = true then
            Host.next_hop6_v6 (ipMem R MB) hBase src128 dst128 >>= fun o2 => ok (src128, dst128, o2, hBase.last6_until)
           else ok (hBase.last6.1, hBase.last6.2.1, hBase.last6.2.2, hBase.last6_until)) =
            ok (l6.1, l6.2.1, l6.2.2, hBase.last6_until) ∧
          ∀ src' dst' nh', l6 = (src', dst', some nh') →
            e6.any (fun e => decide (e.address = src')) = true ∧ hop6Of c.gateway6 e6 dst' = some nh' := by
      by_cases hne_l : ((hBase.last6.1 != src128) || (hBase.last6.2.1 != dst128)) = true
      · obtain ⟨o1, ho1, ho1v⟩ :=
          ok_of_spec (next_hop6_v6_spec (ipMem R MB) hBase s6 hs6 hs6le hr6z src128 dst128)
        rw [show hBase.config = c from hcfg, show s6.val.take hBase.v6_len.val = e6 from hs6eq] at ho1v
        refine ⟨(src128, dst128, o1), by simp [hne_l, ho1], fun src' dst' nh' heq' => ?_⟩
        injection heq' with hs' hrest'; injection hrest' with hd' hnh'
        subst hs'; subst hd'; rw [ho1v] at hnh'
        by_cases hheld' : e6.any (fun e => decide (e.address = src128)) = true
        · rw [hheld'] at hnh'; exact ⟨hheld', by simpa using hnh'⟩
        · have hhf : e6.any (fun e => decide (e.address = src128)) = false := Bool.eq_false_iff.mpr hheld'
          rw [hhf] at hnh'; simp at hnh'
      · refine ⟨hBase.last6, by simp [hne_l], fun src' dst' nh' heq' => ?_⟩
        obtain ⟨hHeld, t₀, _, hhop, _⟩ := hinv.routeCache.last6_valid src' dst' nh' heq'
        rw [selectRoute6_nil] at hhop; exact ⟨hHeld, hhop⟩
    have hwrap6 : wrap6 (ipMem R MB) hBase rq.tos rq.protocol (rq.hop_limit.getD c.hop_limit) sa da out =
        ok ({ hBase with last6 := last6_new }, out') := by
      unfold wrap6
      have hr6_0' : ¬ (hBase.routes6_len > 0#usize) := hr6_0
      have hne6' : (hBase.routes6_len != 0#usize) = false := hne6
      simp only [lift, bind_ok, hr6_0', hne6', Bool.false_eq_true, ↓reduceIte]
      rcases hl6 : hBase.last6 with ⟨a, b, c0⟩
      rw [hl6] at hlast6_step
      dsimp only at hlast6_step ⊢
      have hstep_branch :
          (if (a != src128) = true then do
              let o2 ← Host.next_hop6_v6 (ipMem R MB) hBase src128 dst128
              ok (src128, dst128, o2, hBase.last6_until)
            else if (b != dst128) = true then do
              let o2 ← Host.next_hop6_v6 (ipMem R MB) hBase src128 dst128
              ok (src128, dst128, o2, hBase.last6_until)
            else ok (a, b, c0, hBase.last6_until)) =
          ok (last6_new.1, last6_new.2.1, last6_new.2.2, hBase.last6_until) := by
        by_cases h1 : (a != src128) = true
        · simp only [h1, Bool.true_or, ↓reduceIte] at hlast6_step ⊢; exact hlast6_step
        · have h1f : (a != src128) = false := Bool.eq_false_iff.mpr h1
          by_cases h2 : (b != dst128) = true
          · simp only [h1f, h2, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hlast6_step ⊢; exact hlast6_step
          · have h2f : (b != dst128) = false := Bool.eq_false_iff.mpr h2
            simp only [h1f, h2f, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hlast6_step ⊢; exact hlast6_step
      have hbind2 : ∀ {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β},
          x = ok a → f a = r → (do let y ← x; f y) = r := fun hx hf => by rw [hx, bind_ok, hf]
      exact hbind2 hstep_branch (hbind2 hw rfl)
    refine ⟨{ hBase with last6 := last6_new }, ?_, heff_val, rfl, rfl, fun hne => absurd rfl hne,
      { hinvBase with
        pmax := hinvBase.pmax.frame rfl rfl rfl
        routeCache := {
          last4_empty := hinvBase.routeCache.last4_empty
          last6_valid := fun src' dst' nh' heq' =>
            ⟨(hlast6_inv src' dst' nh' heq').1, eff, le_rfl,
             by simpa [selectRoute6_nil] using (hlast6_inv src' dst' nh' heq').2,
             fun hne => absurd rfl hne⟩ } }⟩
    rw [hwrap_step, hne6]; simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hwrap6]; rfl
  · have hmono := hMono6 hr6
    have hr6_ne : s.host.routes6_len ≠ 0#usize := fun hz => hr6 (hinv.routes6_empty_iff.mp hz)
    have hr6_gt : s.host.routes6_len > 0#usize := by
      have : s.host.routes6_len.val ≠ 0 := fun hz => hr6_ne (UScalar.eq_of_val_eq hz); scalar_tac
    have hne6 : (s.host.routes6_len != 0#usize) = true := by simp [hr6_ne]
    have heff_eq_call : eff = callNow now := by
      have hnow1_val : (callNow now).val = Machines.callTime now := callNow_val now
      exact UScalar.eq_of_val_eq (by rw [heff_val, hnow1_val]; exact Nat.max_eq_left hmono)
    have hbase_mono : hBase.now.val ≤ Machines.callTime now := by
      show eff.val ≤ Machines.callTime now; rw [heff_eq_call, callNow_val]; exact le_rfl
    obtain ⟨host1, hset1, _, hnow1_val, hfresh1, hinv1⟩ := hinvBase.set_now_monotone now hbase_mono
    have hroutes6_gt1 : host1.routes6_len > 0#usize := by
      rw [set_now_route_cache_eq] at hset1; cases Library.ok_inj hset1; exact hr6_gt
    have hs6_1 : (ipMem R MB).coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host1.v6 = ok s6 := by
      rw [set_now_route_cache_eq] at hset1; cases Library.ok_inj hset1; exact hs6
    have hs6le_1 : host1.v6_len.val ≤ s6.length := by
      rw [set_now_route_cache_eq] at hset1; cases Library.ok_inj hset1; exact hs6le
    have hs6eq_1 : s6.val.take host1.v6_len.val = e6 := by
      rw [set_now_route_cache_eq] at hset1; cases Library.ok_inj hset1; exact hs6eq
    have hr6take_1 : host1.routes6.to_slice.val.take host1.routes6_len.val = r6 := by
      rw [set_now_route_cache_eq] at hset1; cases Library.ok_inj hset1
      simpa only [Array.val_to_slice, liveRoutes6] using hinv.routes6Take
    have hcfg1 : host1.config = c := hinv1.cfgEq
    let hop : Option U128 :=
      if e6.any (fun e => decide (e.address = src128)) then
        hop6Of ((selectRoute6 r6 dst128 host1.now).getD c.gateway6) e6 dst128
      else none
    have hV6Det : Host.next_hop6_v6 (ipMem R MB) host1 src128 dst128 = ok hop := by
      unfold Host.next_hop6_v6 Host.next_hop6
      obtain ⟨held, hHeldRun, hHeldVal⟩ := ok_of_spec (holds6_spec (ipMem R MB) host1 s6 hs6_1 hs6le_1 src128)
      rw [hs6eq_1] at hHeldVal; rw [hHeldRun, bind_ok, hHeldVal]
      cases hEqHeld : e6.any (fun e => decide (e.address = src128)) with
      | false => simp only [hop, hEqHeld, Bool.false_eq_true, ↓reduceIte]
      | true =>
        simp only [hop, hEqHeld, ↓reduceIte]
        have hAtExact := next_hop6_at_static_exact (ipMem R MB) host1 s6 host1.routes6.to_slice
          hs6_1 hs6le_1 rfl dst128 host1.now
        rw [hr6take_1, hs6eq_1, hcfg1] at hAtExact; rw [hAtExact, bind_ok]
        cases hHop : hop6Of ((selectRoute6 r6 dst128 host1.now).getD c.gateway6) e6 dst128 with
        | none => simp only [Option.map_none]
        | some gw =>
          simp only [Option.map_some, lift, bind_ok, ok.injEq, Option.some.injEq]
          apply UScalar.eq_of_val_eq
          rw [u128_from_be_bytes_val, u128_to_be_bytes_wire, beNat_natBytes]
          have hlt : gw.val < 256 ^ 16 := by have := u128_lt gw; norm_num at *; omega
          exact Nat.mod_eq_of_lt hlt
    obtain ⟨deadline, hexp, hsafe, hwit⟩ := earliest_expiry6_readback host1.routes6.to_slice host1.routes6_len host1.now
    have hwrap6 : wrap6 (ipMem R MB) host1 rq.tos rq.protocol (rq.hop_limit.getD c.hop_limit) sa da out =
        ok ({ host1 with
              last6 := if refreshStaticRoute6 host1 src128 dst128 then (src128, dst128, hop) else host1.last6
              last6_until := if refreshStaticRoute6 host1 src128 dst128 then deadline else host1.last6_until }, out') := by
      have used : host1.routes6_len ≠ 0#usize := ne_of_gt hroutes6_gt1
      generalize hcache : host1.last6 = cached; rcases cached with ⟨cachedSrc, cachedDst, cachedHop⟩
      unfold wrap6 refreshStaticRoute6; simp only [lift, bind_ok, hcache, hroutes6_gt1, bne_iff_ne, ↓reduceIte]
      have compare (a b : U128) : a.val = b.val ↔ a = b := ⟨UScalar.eq_of_val_eq, congrArg UScalar.val⟩
      by_cases sameSrc : cachedSrc = src128 <;> by_cases sameDst : cachedDst = dst128 <;>
        by_cases due : host1.last6_until ≤ host1.now <;>
        simp [src128, dst128, sameSrc, sameDst, due, used, hV6Det, hexp, hw, compare]
    rw [hr6take_1] at hsafe hwit
    have hdead_gt : host1.now.val < deadline.val := by
      rcases hwit with rfl | ⟨_, _, hgt, rfl⟩
      · have hmax64 : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
        rw [hmax64]; exact hinv1.nowBelowMax
      · exact hgt
    let host_new := { host1 with
      last6 := if refreshStaticRoute6 host1 src128 dst128 then (src128, dst128, hop) else host1.last6
      last6_until := if refreshStaticRoute6 host1 src128 dst128 then deadline else host1.last6_until }
    have hnow_new : host_new.now.val = max (Machines.callTime now) s.host.now.val := by
      show host1.now.val = _; rw [hnow1_val]; exact (Nat.max_eq_left hmono).symm
    have hfresh_new : Last6Fresh r6 { s with host := host_new } := by
      intro _ hne
      by_cases href : refreshStaticRoute6 host1 src128 dst128
      · simpa [host_new, href] using hdead_gt
      · simp only [host_new, href, ↓reduceIte] at hne ⊢; exact hfresh1 hr6 hne
    have preserved : host_new.icmp = s.host.icmp ∧ redirOf host_new = redirOf s.host := by
      rw [set_now_route_cache_eq] at hset1; cases Library.ok_inj hset1; exact ⟨rfl, rfl⟩
    refine ⟨host_new, ?_, hnow_new, preserved.1, preserved.2, hfresh_new, {
      hinv1 with
      pmax := hinv1.pmax.frame rfl rfl rfl
      routeCache := {
        last4_empty := hinv1.routeCache.last4_empty
        last6_valid := fun src' dst' nh' heq' => by
          by_cases href : refreshStaticRoute6 host1 src128 dst128
          · simp only [host_new, href, ↓reduceIte] at heq' ⊢
            injection heq' with hs' hrest'; injection hrest' with hd' hnh'; subst hs'; subst hd'
            simp only [hop] at hnh'; split_ifs at hnh' with hheld'
            exact ⟨hheld', host1.now, le_rfl, hnh', fun _ => ⟨hdead_gt, hsafe⟩⟩
          · simp only [host_new, href, ↓reduceIte] at heq' ⊢; exact hinv1.routeCache.last6_valid src' dst' nh' heq' } }⟩
    · rw [hwrap_step, hne6]; simp only [↓reduceIte, hset1, bind_ok]
      change (wrap6 (ipMem R MB) host1 rq.tos rq.protocol (rq.hop_limit.getD c.hop_limit) sa da out >>=
        fun (host2, out1) => ok ({ s with host := host2 }, out1)) = _
      rw [hwrap6, bind_tc_ok]

/-- Exact native IPv6 `Ip.wrap` writeback on `IpNativeRoutedInv` (wrapper). -/
theorem ipNativeRoutedInv_wrap6_exact
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {rq : IpSend U32 Unit} {sa da : Array U8 16#usize} {now : U64} {out out' : Slice U8}
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (hMono6 : r6 ≠ [] → s.host.now.val ≤ Machines.callTime now)
    (hsrc_eq : rq.source = .V6 sa) (hdst_eq : rq.destination = .V6 da)
    (hw : fictionet_proto_ip.ipv6.write out
        { traffic_class := rq.tos, flow_label := 0#u32, next_header := rq.protocol,
          hop_limit := rq.hop_limit.getD c.hop_limit, source := core.num.U128.from_be_bytes sa,
          destination := core.num.U128.from_be_bytes da } = ok (true, out')) :
    ∃ host_new,
      (ipLayer R MB).wrap s now rq out = ok ({ s with host := host_new }, out') ∧
      host_new.now.val = max (Machines.callTime now) s.host.now.val ∧
      host_new.icmp = s.host.icmp ∧ Last6Fresh r6 { s with host := host_new } ∧
      IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := host_new } q := by
  obtain ⟨host_new, hwrap, hnow, hicmp, _, hfresh, hinv'⟩ :=
    ipNativeRoutedInv_wrap6_exact_with_redirect hinv hMono6 hsrc_eq hdst_eq hw
  exact ⟨host_new, hwrap, hnow, hicmp, hfresh, hinv'⟩

/-- Replay a single IPv6 frame using the provisional cache on `RoutedPathsInv`. -/
theorem staticRouteSendReplay_send6_routed {c : Config} {r4 : List routes.Route4}
    {cfg : HostConfig} {q : Whole.State}
    {redir : Option (U32 × U32 × U8 × U32)} {now : Nat} {req : Send} {frame : StackBoundary.Frame}
    (valid : RoutedPathsInv c r4 redir q.paths) (family : req.ipv6 = true)
    (sent : Whole.Sends6 cfg req frame)
    (df : Ipv6DontFragmentHonored req [frame] .sent)
    (nd : Ipv6NdNoFragment req [frame])
    (first : FirstHop (q.cfg6 cfg) (staticRoutePathView q.paths redir true)
      (Whole.key6 frame.bytes) frame.nextHop)
    (size : Ipv6PacketSizeAllowed (q.cfg6 cfg) q.paths now (Whole.key6 frame.bytes) frame.bytes.length)
    (linkSize : frame.bytes.length ≤ (q.cfg6 cfg).mtu6)
    (tos : frame.tos = trafficClass6 frame.bytes) :
    let after := { q with sent6 := q.sent6 ++ [(source6 frame.bytes, destination6 frame.bytes)] }
    StaticRouteSendReplay cfg q redir true (.send6 now req [frame] .sent) after ∧
      RoutedPathsInv c r4 redir after.paths := by
  let view := staticRoutePathView q.paths redir true
  let key := Whole.key6 frame.bytes
  let transientPaths : HostPaths := { view with routes := ⟨key, frame.nextHop⟩ :: view.routes }
  let transient : Whole.State := { q with paths := transientPaths, sent6 := q.sent6 ++ [(source6 frame.bytes, destination6 frame.bytes)] }
  have cache : CacheAfterSend (q.cfg6 cfg) view key frame.nextHop transientPaths :=
    ⟨rfl, rfl, rfl, fun _ m => (List.mem_cons.mp m).symm, fun _ => by simp [transientPaths, HostPaths.route]⟩
  have replay : Whole.Step cfg ipChoices { q with paths := view } (.send6 now req [frame] .sent) transient :=
    Whole.StepSend6Facts.step (paths := transientPaths) (sent6Frag' := q.sent6Frag)
      ⟨family, by decide, Or.inl ⟨by simp, rfl⟩, df, nd,
       Or.inr (Or.inl ⟨frame, rfl, sent, ⟨first, cache, size, linkSize, tos⟩, rfl⟩), rfl⟩
  exact ⟨⟨transient, replay, by simp [transient, transientPaths, view, staticRoutePathView]⟩, valid⟩

/-- End-to-end IPv4 `wrap4` provisional static-route replay and
`IpNativeRoutedInv` rebuild across both the unchanged-Redirect and
cleared-Redirect branches. -/
theorem ipNativeRoutedInv_wrap4_static_replay_rebuild
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {rq : IpSend U32 Unit} {sa da : Array U8 4#usize} {most4 : U32}
    {sg4 : Option U32} {hop : List UInt8}
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q) (aged : q.aged = s.host.now.val)
    (hsrc_eq : rq.source = .V4 sa) (hdst_eq : rq.destination = .V4 da)
    (httl_nz : (rq.hop_limit.getD c.hop_limit).val ≠ 0)
    (hsrc_ok : ((core.num.U32.from_be_bytes sa).val / 2 ^ 24 = 0 ∧ rq.initializing = true ∧
        rq.protocol.val = 17 ∧ (core.num.U32.from_be_bytes sa).val = 0 ∧
        (core.num.U32.from_be_bytes da).val = 4294967295) ∨
      ((core.num.U32.from_be_bytes sa).val / 2 ^ 24 ≠ 0 ∧
        e4.any (fun e => e.address == core.num.U32.from_be_bytes sa) = true))
    (hdst0 : (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 0)
    (hdst_nlb : (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 127)
    (hmost4_cap : Host.payload_max4 (ipMem R MB) s.host (core.num.U32.from_be_bytes da) = ok most4)
    (hle_pay : rq.payload.val ≤ most4.val)
    (ready : IpEffect.Ready4 (ipMem R MB) s.host rq
      (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da))
    (now : U64) (out : Slice U8) (hout_val : out.length = 20 + rq.payload.val)
    (hfirst : FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none)
      (staticRoutePathView q.paths (redirOf s.host) false)
      ⟨false, natBytes 4 (core.num.U32.from_be_bytes sa).val,
        natBytes 4 (core.num.U32.from_be_bytes da).val, rq.tos.val⟩ hop) :
    let src32 := core.num.U32.from_be_bytes sa
    let dst32 := core.num.U32.from_be_bytes da
    let cfg := hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none
    ∃ host_new out' dg q',
      let fr : StackBoundary.Frame := ⟨hop, wire out'.val, rq.tos.val⟩
      let ev : Whole.Ev := .send4 host_new.now.val 0
        (sendOf rq (wire (out.val.drop 20))) (.sent hop [dg]) [fr] .sent
      (ipLayer R MB).wrap s now rq out = ok ({ s with host := host_new }, out') ∧
      out'.length = out.length ∧ out'.val.drop 20 = out.val.drop 20 ∧
      host_new.now.val = max (Machines.callTime now) s.host.now.val ∧
      q' = { q with paths := persistentPathsAfterWrap4 q.paths (redirOf s.host) (redirOf host_new),
                    sent4 := q.sent4 ++ [(host_new.now.val, dg)] } ∧
      IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := host_new } q' ∧
      ((redirOf host_new = redirOf s.host ∧ q'.paths = q.paths ∧
          StaticRouteSendReplay cfg q (redirOf s.host) false ev q') ∨
        (∃ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) ∧
          redirOf host_new = none ∧ q.owed = [] ∧ ¬ (rs = src32 ∧ rd = dst32 ∧ rt = rq.tos) ∧
          q'.paths = redirectEvictedPaths q.paths rs rd rt ∧
          q'.paths.route (redirectPathKey rs rd rt) = none ∧
          q'.paths.route ⟨false, natBytes 4 src32.val, natBytes 4 dst32.val, rq.tos.val⟩ =
            q.paths.route ⟨false, natBytes 4 src32.val, natBytes 4 dst32.val, rq.tos.val⟩ ∧
          StaticRouteSendReplayEvict cfg q rs rd rt rg ev q')) := by
  dsimp only
  set src32 := core.num.U32.from_be_bytes sa
  set dst32 := core.num.U32.from_be_bytes da
  set cfg := hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none
  obtain ⟨entries, pmtuView, pmtuRead, pmtuFloor, pmtuTimes⟩ := hinv.pmtu4
  obtain ⟨most4', cap', most4Value⟩ := IpLayerPmtu.payload_max4_native (ipMem R MB) s.host entries pmtuView dst32
  have hmost4_eq : most4' = most4 := by simpa using cap'.symm.trans hmost4_cap
  subst hmost4_eq
  set e4slot := IpLayerPmtu.pathSlot4 entries s.host.path_mtu_entries.1.val dst32 with he4slot
  have hslotFloor : e4slot.mtu ≠ 0#u16 → 68 ≤ e4slot.mtu.val :=
    IpLayerPmtu.pathSlot4_floor entries _ dst32 (fun row hmem hne => (pmtuFloor row hmem hne).1)
  have h68m := (nativeConfigOk_mtu4_ge_68 hinv.cfgOk).1
  have hmost4_link : most4'.val ≤ c.mtu.val - 20 := by rw [most4Value, hinv.pmax.payload4]; split <;> omega
  have cacheLimit : q.pmtu4.limit c.mtu.val dst32.bv = most4'.val + 20 := by
    rw [← IpLayerPmtu.limit_estimates4, pmtuRead, aged, ← IpLayerPmtu.ipv4CacheAt_eq_N,
      IpLayerPmtu.ipv4CacheAt_limit, most4Value, hinv.pmax.payload4]
    by_cases holds : IpLayerPmtu.holds4 e4slot dst32 s.host.now s.host.config.path_mtu_expiry_ms.1
    · have h68 := hslotFloor holds.1; simp only [← he4slot, holds, ↓reduceIte]; omega
    · simp only [← he4slot, holds, ↓reduceIte]; omega
  obtain ⟨host_new, out', dg, hwrap, hlen, hdrop, hnow_new, hnow_eff, _, hbuilt,
      henc, htot, htos, huniq', hredir_n, hmkInv⟩ :=
    ipNativeRoutedInv_wrap4_core hinv pmtuView hsrc_eq hdst_eq httl_nz hsrc_ok hdst0 hdst_nlb
      (hle_pay.trans hmost4_link) ready now out hout_val
  let req := sendOf rq (wire (out.val.drop 20))
  let fr : StackBoundary.Frame := ⟨hop, wire out'.val, rq.tos.val⟩
  let keep4 := IpLayerPmtu.keep4At entries host_new.now.val s.host.config.path_mtu_expiry_ms.1
  let eff := if callNow now > s.host.now then callNow now else s.host.now
  have hlater : s.host.now.val ≤ host_new.now.val := by rw [hnow_new]; exact Nat.le_max_right _ _
  have hheld : (q.pmtu4.keep keep4).floorHeld (addr4 req.destination) =
      IpLayerPmtu.floorHeld4 entries s.host.path_mtu_entries.1.val dst32 eff s.host.config.path_mtu_expiry_ms.1 := by
    simp only [req, RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire]
    rw [← u32_from_be_bytes_wire da, addr4_natBytes]
    change (IpLayerPmtu.estimates4 (q.pmtu4.keep keep4)).floorHeld dst32.bv = _
    unfold keep4
    rw [IpLayerPmtu.estimates4_keep, pmtuRead, ← IpLayerPmtu.ipv4CacheAtN_age (aged.le.trans hlater),
      hnow_eff, ← IpLayerPmtu.ipv4CacheAt_eq_N, IpLayerPmtu.ipv4CacheAt_floorHeld]; rfl
  have hkey_eq : sendKey req = ⟨false, natBytes 4 src32.val, natBytes 4 dst32.val, rq.tos.val⟩ := by
    simp [req, sendKey, RfcFormIpReading.ipSendOf, hsrc_eq, hdst_eq,
      RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire, src32, dst32, ← u32_from_be_bytes_wire]
  have hlimit : Whole.sendLimit4 cfg q.paths q.pmtu4 req = most4'.val + 20 := by
    have hsend : q.paths.sendLimit (hostOf c e4 e6 g4 g6) (sendKey req) = c.mtu.val := by
      rw [sendLimit_hostOf]; simp [req, sendKey, RfcFormIpReading.ipSendOf, hdst_eq]
    have hdst : addr4 req.destination = dst32.bv := by
      simp only [req, RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire]
      rw [← u32_from_be_bytes_wire da, addr4_natBytes]
    change Whole.sendLimit4 (hostOf c e4 e6 g4 g6) q.paths q.pmtu4 req = _
    unfold Whole.sendLimit4; rw [show (hostOf c e4 e6 g4 g6).discover4 = false from rfl, ite_eq_right (by decide), hsend, hdst, cacheLimit]
  have hfit : dg.header.totalLength.toNat ≤ Whole.sendLimit4 cfg q.paths q.pmtu4 req := by rw [hlimit, htot, hlen, hout_val]; omega
  have hhands : HandsLink4 cfg (.sent hop [dg]) [fr] := by
    refine ⟨rfl, ?_⟩
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, forall_eq]
    exact ⟨rfl, henc, by change (wire out'.val).length ≤ c.mtu.val; rw [wire_length]; change out'.length ≤ c.mtu.val; rw [hlen, hout_val]; omega, htos.symm⟩
  have hbranch : redirOf host_new = redirOf s.host ∨
      ∃ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) ∧ redirOf host_new = none :=
    hredir_n.imp id (fun ⟨rs, rd, rt, rg, hwas, hnow, _, _⟩ => ⟨rs, rd, rt, rg, hwas, hnow⟩)
  obtain ⟨_, hrep_branch⟩ :=
    staticRouteSendReplay_send4_of_redirect_branch_routed (cfg := cfg) (wire := [dg]) hinv.paths hbranch
      (fun i drop occupied => IpLayerPmtu.keep4At_dropped pmtuRead pmtuTimes i drop occupied)
      (by rw [hheld]; exact hbuilt)
      (fun h => by simp [cfg, hostConfigWithStatic, hostOf, RfcFormIpReading.ipHostOf] at h)
      (Or.inl ⟨hfit, rfl⟩) (hkey_eq.symm ▸ hfirst) hhands huniq'
  obtain ⟨_, hInv', hreb_branch⟩ := ipNativeRoutedInv_wrap4_rebuild_of_redirect_branch hinv.paths hredir_n hmkInv
  let q' : Whole.State := { q with
    paths := persistentPathsAfterWrap4 q.paths (redirOf s.host) (redirOf host_new)
    sent4 := q.sent4 ++ [(host_new.now.val, dg)] }
  refine ⟨host_new, out', dg, q', hwrap, hlen, hdrop, hnow_new, rfl, hInv', ?_⟩
  rcases hreb_branch with ⟨hsame, hpf⟩ | ⟨rs, rd, rt, rg, hwas, hnow, howed, hne, hpf, hl_evict, hl_send⟩
  · rcases hrep_branch with ⟨_, _, hrep⟩ | ⟨_, _, _, _, hwas', hnow', _, _⟩
    · exact Or.inl ⟨hsame, hpf, hrep⟩
    · rw [hsame, hwas'] at hnow'; cases hnow'
  · rcases hrep_branch with ⟨hsame, _, _⟩ | ⟨rs', rd', rt', rg', hwas', _, _, hrep⟩
    · rw [hsame, hwas] at hnow; cases hnow
    · have hEq := Option.some.inj (hwas.symm.trans hwas'); simp only [Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hEq
      exact Or.inr ⟨rs, rd, rt, rg, hwas, hnow, howed, hne, hpf, hl_evict, hl_send, hrep⟩

end RoutedLiftWrap6

#print axioms ipNativeRoutedInv_wrap6_exact_with_redirect
#print axioms ipNativeRoutedInv_wrap6_exact
#print axioms staticRouteSendReplay_send6_routed
#print axioms ipNativeRoutedInv_wrap4_static_replay_rebuild

end StackGlue.Poll

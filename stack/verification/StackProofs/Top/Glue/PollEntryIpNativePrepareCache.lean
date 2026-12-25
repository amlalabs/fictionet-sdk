import StackProofs.Top.Glue.PollEntryIpNativeCacheClock
import StackProofs.Top.Glue.PollIpPrepareIdlePost

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open Machines
open StackDriven.Prepare (ipLayer)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Native IP preparation preserves the IPv6 route count. With a static route
installed it brings IP to the poll clock, and with an IPv6 one it leaves a future
cache deadline, for either an offered frame or a quiet result. -/
theorem ipNative_prepare_last6Fresh
    {s next : StackDriven.IpState R MB} {tick : U64}
    {header : Option (layer.Header (fictionet_interface_packets.Frame U32))}
    (hClock : s.host.now.val ≤ callTime tick)
    (hPrepare : (ipLayer R MB).prepare s tick = ok (header, next)) :
    next.host.routes6_len = s.host.routes6_len ∧
      (HasRoutes next → next.host.now.val = callTime tick) ∧
      IpSendLast6Fresh (liveRoutes6 next) next := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
    (ipMem R MB) s tick = _ at hPrepare
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare at hPrepare
  rw [call_time_eq, bind_ok] at hPrepare
  obtain ⟨_, _, hPrepare⟩ := Library.bind_ok_inv hPrepare
  obtain ⟨_, hMask, hPrepare⟩ := Library.bind_ok_inv hPrepare
  cases Library.ok_inj hMask
  obtain ⟨hRoute, hSet, hPrepare⟩ := Library.bind_ok_inv hPrepare
  have hClockVal : s.host.now.val ≤ (callNow tick).val := by
    rw [callNow_val]
    exact hClock
  have hRoutePost : (hRoute.routes4_len = s.host.routes4_len ∧ hRoute.routes6_len = s.host.routes6_len) ∧
      hRoute.now.val ≤ (callNow tick).val ∧
      (HasRoutes s → hRoute.now = callNow tick ∧ callNow tick < hRoute.last6_until) := by
    split at hSet
    · obtain ⟨hLater, _, hDeadline, _, _, hCount4, hCount, _⟩ := host_set_now_fixed hSet
      have hCallVal := callNow_val tick
      dsimp only at hLater
      have hNow : hRoute.now = callNow tick := UScalar.eq_of_val_eq (by omega)
      exact ⟨⟨hCount4, hCount⟩, hNow.le, fun _ => ⟨hNow, hDeadline⟩⟩
    · rename_i noRoute
      cases Library.ok_inj hSet
      refine ⟨⟨rfl, rfl⟩, hClockVal, fun hSome => ?_⟩
      have hZero : s.host.routes4_len.val = 0 ∧ s.host.routes6_len.val = 0 := by
        simpa using noRoute
      exact (hSome.elim (· (UScalar.eq_of_val_eq hZero.1)) (· (UScalar.eq_of_val_eq hZero.2))).elim
  obtain ⟨fields, hIdent, hPrepare⟩ := Library.bind_ok_inv hPrepare
  rcases fields with ⟨cfg, v4, v4Len, v6, v6Len, last4, last6, lim, lim4, ic, payload,
    routes4Len, routes6Len, now, until4, until6, routes4, routes6, wantWake, redirectSrc,
    redirectDst, redirectTos, redirectSet, redirectGw, groups4Len, groups6Len, groups4, groups6,
    pmtu6, pathEntries, hasPmtu4, hasPmtu6, ident4, identWake, linkMtu6, six, acquiring, pmtu4,
    addressLimits, routeLimits⟩
  obtain ⟨hId, hIdDef⟩ : ∃ host : StackIpHost R MB, host =
      { config := cfg, v4 := v4, v4_len := v4Len, v6 := v6, v6_len := v6Len, last4 := last4,
        last6 := last6, limit := lim, limit4 := lim4, icmp := ic, payload_max := payload,
        routes4_len := routes4Len, routes6_len := routes6Len, now := now, last4_until := until4,
        last6_until := until6, routes4 := routes4, routes6 := routes6, want_wake := wantWake,
        redirect4_src := redirectSrc, redirect4_dst := redirectDst, redirect4_tos := redirectTos,
        redirect4_set := redirectSet, redirect4_gw := redirectGw, groups4_len := groups4Len,
        groups6_len := groups6Len, groups4 := groups4, groups6 := groups6, pmtu6 := pmtu6,
        path_mtu_entries := pathEntries, has_pmtu4 := hasPmtu4, has_pmtu6 := hasPmtu6,
        ident4 := ident4, ident4_wake := identWake, link_mtu6 := linkMtu6, six := six,
        acquiring4 := acquiring, pmtu4 := pmtu4, address_limits := addressLimits,
        route_limits := routeLimits } := ⟨_, rfl⟩
  simp only [uncurry_apply_pair] at hPrepare
  rw [← hIdDef] at hPrepare
  obtain ⟨hIdEq, hIdGe, hIdMax, _⟩ :=
    prepare_ident4_fields (hId := hId) (by rw [hIdDef]; exact hIdent)
  obtain ⟨hPmtu, hPmtuCall, hPrepare⟩ := Library.bind_ok_inv hPrepare
  obtain ⟨hPmtuEq, hPmtuGe, hPmtuMax, _⟩ := path_mtu_clock_fixed hPmtuCall
  have hPmtuLe : hPmtu.now.val ≤ (callNow tick).val := by
    have hMax := hPmtuMax.trans hIdMax
    rw [Nat.max_eq_left hRoutePost.2.1] at hMax
    exact (Nat.le_max_right _ _).trans_eq hMax
  have hCallLt : (callNow tick).val < U64.max := by
    rw [callNow_val, U64.max_eq]
    omega
  obtain ⟨hOwed, hSettle, hPrepare⟩ := Library.bind_ok_inv hPrepare
  have hOwedPost : (hOwed.routes4_len = hPmtu.routes4_len ∧ hOwed.routes6_len = hPmtu.routes6_len) ∧
      hOwed.last6_until = hPmtu.last6_until ∧
      hPmtu.now.val ≤ hOwed.now.val ∧ hOwed.now.val ≤ (callNow tick).val := by
    split at hSettle
    · obtain ⟨heq, hGe, hMax, _⟩ := host_settle_owed_post (hPmtuLe.trans_lt hCallLt) hSettle
      rw [Nat.max_eq_left hPmtuLe] at hMax
      exact ⟨by rw [heq]; exact ⟨rfl, rfl⟩, by rw [heq], hGe, (Nat.le_max_right _ _).trans_eq hMax⟩
    · cases Library.ok_inj hSettle
      exact ⟨⟨rfl, rfl⟩, rfl, le_rfl, hPmtuLe⟩
  obtain ⟨ready, hExpire, hPrepare⟩ := Library.bind_ok_inv hPrepare
  have hExpirePost : (ready.host.routes4_len = hOwed.routes4_len ∧ ready.host.routes6_len = hOwed.routes6_len) ∧
      ready.host.last6_until = hOwed.last6_until ∧ hOwed.now.val ≤ ready.host.now.val ∧
      ready.host.now.val ≤ (callNow tick).val := by
    split at hExpire
    · obtain ⟨eff, hEff, hExpire⟩ := Library.bind_ok_inv hExpire
      have hEffEq : eff = callNow tick := by
        split at hEff
        · exact (Library.ok_inj hEff).symm
        · rename_i hNotLater
          obtain rfl := (Library.ok_inj hEff).symm
          apply UScalar.eq_of_val_eq
          exact Nat.le_antisymm hOwedPost.2.2.2 (Nat.le_of_not_gt hNotLater)
      subst eff
      obtain ⟨_, _, hExpire⟩ := Library.bind_ok_inv hExpire
      split at hExpire
      · obtain ⟨frame, hNow, _⟩ := ip_expire_post (entries := hOwed.pmtu6.to_slice) hCallLt hExpire
        rcases hNow with hNow | hNow
        · exact ⟨⟨frame.routes4_len, frame.routes6_len⟩, frame.last6_until, by rw [hNow], by rw [hNow]; exact hOwedPost.2.2.2⟩
        · exact ⟨⟨frame.routes4_len, frame.routes6_len⟩, frame.last6_until, by rw [hNow]; exact hOwedPost.2.2.2, by rw [hNow]⟩
      · cases Library.ok_inj hExpire
        exact ⟨⟨rfl, rfl⟩, rfl, le_rfl, hOwedPost.2.2.2⟩
    · cases Library.ok_inj hExpire
      exact ⟨⟨rfl, rfl⟩, rfl, le_rfl, hOwedPost.2.2.2⟩
  obtain ⟨front, _, hReturn⟩ := Library.bind_ok_inv hPrepare
  have hHost : next.host = ready.host := by
    cases front with
    | none => exact congrArg Ip.host (Library.ok_pair_inj hReturn).2.symm
    | some _ =>
      obtain ⟨_, _, hReturn⟩ := Library.bind_ok_inv hReturn
      cases hRetry : ready.retry with
      | none =>
        rw [hRetry] at hReturn
        dsimp only at hReturn
        split at hReturn <;> exact congrArg Ip.host (Library.ok_pair_inj hReturn).2.symm
      | some pair =>
        rw [hRetry] at hReturn
        obtain ⟨_, retry⟩ := pair
        dsimp only at hReturn
        obtain ⟨_, _, hReturn⟩ := Library.bind_ok_inv hReturn
        have hUnblocked {after : StackDriven.IpState R MB}
            (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked
              (ipMem R MB) ready = ok after) : after.host = ready.host := by
          unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked at run
          cases Library.ok_inj run
          rfl
        split at hReturn
        · cases retry with
          | OnLowerProgress => exact congrArg Ip.host (Library.ok_pair_inj hReturn).2.symm
          | At _ =>
            dsimp only at hReturn
            split at hReturn
            · obtain ⟨_, hClear, hReturn⟩ := Library.bind_ok_inv hReturn
              exact (congrArg Ip.host (Library.ok_pair_inj hReturn).2.symm).trans (hUnblocked hClear)
            · exact congrArg Ip.host (Library.ok_pair_inj hReturn).2.symm
        · obtain ⟨_, hClear, hReturn⟩ := Library.bind_ok_inv hReturn
          exact (congrArg Ip.host (Library.ok_pair_inj hReturn).2.symm).trans (hUnblocked hClear)
  have hCount : next.host.routes6_len = s.host.routes6_len := by
    rw [hHost, hExpirePost.1.2, hOwedPost.1.2, hPmtuEq, hIdEq]
    exact hRoutePost.1.2
  have hCount4 : next.host.routes4_len = s.host.routes4_len := by
    rw [hHost, hExpirePost.1.1, hOwedPost.1.1, hPmtuEq, hIdEq]
    exact hRoutePost.1.1
  have hFreshClock (hRoutes : HasRoutes next) :
      next.host.now.val = callTime tick ∧ next.host.now.val < next.host.last6_until.val := by
    obtain ⟨hStart, hDeadline⟩ := hRoutePost.2.2 (.of_lens hCount4 hCount hRoutes)
    have hGe : hRoute.now.val ≤ ready.host.now.val :=
      hIdGe.trans (hPmtuGe.trans (hOwedPost.2.2.1.trans hExpirePost.2.2.1))
    have hClockEq : ready.host.now.val = (callNow tick).val :=
      Nat.le_antisymm hExpirePost.2.2.2 (by rwa [hStart] at hGe)
    refine ⟨by rw [hHost, hClockEq]; exact callNow_val tick, ?_⟩
    rw [hHost, hClockEq, hExpirePost.2.1, hOwedPost.2.1, hPmtuEq, hIdEq]
    exact hDeadline
  exact ⟨hCount, fun hRoutes => (hFreshClock hRoutes).1,
    fun hRoutes => Or.inr (hFreshClock (.of_routes6 hRoutes)).2⟩

#print axioms ipNative_prepare_last6Fresh

end StackGlue.Poll

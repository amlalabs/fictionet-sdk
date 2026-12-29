import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollEntryIpConfiguredSendInv
import StackProofs.Top.Glue.PollEntryIpConfigClockLeaves
import StackProofs.Top.Glue.PollLowerPrepare
import StackProofs.Top.Glue.PollTcpSentIpWrapFields
import IpLayer.Effect.PathMtuClock
import IpLayer.Top.SetNow

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams IpLayerHost
open Machines
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize}

/-- A native route-cache clock update at a time not before the host's clock establishes IPv6
cache freshness directly from its returned host, independently of the IP model state. -/
theorem ipNative_last6Fresh_of_set_now {s : StackDriven.IpState R MB}
    {host' : StackIpHost R MB} {now : U64}
    (hClock : s.host.now.val ≤ callTime now)
    (hSet : Host.set_now (ipMem R MB) s.host now = ok host') :
    host'.now.val = callTime now ∧
      IpSendLast6Fresh (triedRoutes6 { s with host := host' }) { s with host := host' } := by
  rw [IpLayerHost.set_now_route_cache_eq_of_le _ _ _ (by rw [callNow_val]; exact hClock)] at hSet
  obtain rfl := (Library.ok_inj hSet).symm
  refine ⟨callNow_val now, ?_⟩
  intro _
  by_cases due : s.host.last6_until ≤ now
  · left
    simp [due]
  · right
    have hBefore : now.val < s.host.last6_until.val := by scalar_tac
    have hCall : (callNow now).val ≤ now.val := by
      rw [callNow_val]
      exact Nat.min_le_left _ _
    simpa only [due, ite_false] using hCall.trans_lt hBefore

/-- Ticking at an already reached poll clock preserves the complete host,
including the route cache and its deadline. -/
theorem ipNative_host_tick_at_settled_clock (host : StackIpHost R MB) (now : U64)
    (hClock : callTime now ≤ host.now.val) :
    Host.tick (ipMem R MB) host now = ok (host.now, host) := by
  have hNotLater : ¬ host.now < callNow now := by
    intro hLater
    have hLt : host.now.val < (callNow now).val := by scalar_tac
    rw [callNow_val] at hLt
    exact (Nat.not_lt_of_ge hClock) hLt
  simpa only [hNotLater, ite_false] using IpLayerHost.host_tick_spec (ipMem R MB) host now

/-- PMTU clock handling also preserves the complete host at the settled
poll clock, whether or not a path MTU has been learned. -/
theorem ipNative_path_mtu_clock_at_settled_clock (host : StackIpHost R MB) (now : U64)
    (hClock : callTime now ≤ host.now.val) :
    Host.path_mtu_clock (ipMem R MB) host now = ok host := by
  rw [IpLayerPmtu.path_mtu_clock_eq]
  split
  · rw [ipNative_host_tick_at_settled_clock host now hClock, Std.bind_ok, Std.uncurry_apply_pair]
  · rfl

/-- A static route is installed; IP then reads the clock whenever it is asked for a frame. -/
def HasRoutes (s : StackDriven.IpState R MB) : Prop :=
  s.host.routes4_len ≠ 0#usize ∨ s.host.routes6_len ≠ 0#usize

theorem HasRoutes.of_lens {s next : StackDriven.IpState R MB}
    (len4 : next.host.routes4_len = s.host.routes4_len) (len6 : next.host.routes6_len = s.host.routes6_len)
    (live : HasRoutes next) : HasRoutes s := by
  rwa [HasRoutes, len4, len6] at live

theorem HasRoutes.of_routes4 {s : StackDriven.IpState R MB} (live : triedRoutes4 s ≠ []) : HasRoutes s :=
  .inl (mt triedRoutes4_empty.mp live)

theorem HasRoutes.of_routes6 {s : StackDriven.IpState R MB} (live : triedRoutes6 s ≠ []) : HasRoutes s :=
  .inr (mt triedRoutes6_empty.mp live)

/-- The native lower fast path can skip IP preparation only when there are
no live IPv6 routes. Its route-cache freshness condition is then vacuous. -/
theorem no_routes_of_skip_prepare (s : stackOn! lm R MB)
    (hSkip : tx.Stack.needs_ip_drain lm.mem s = ok false) : ¬ HasRoutes s.ip := by
  rw [StackEffect.Tx.needs_ip_drain_eq] at hSkip
  obtain ⟨_, _, hSkip⟩ := Library.bind_ok_inv hSkip
  simp only [Result.ok.injEq, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hSkip
  have hOr := congrArg UScalar.val hSkip.1.1
  simp only [UScalar.val_or] at hOr
  obtain ⟨others, none6⟩ := Nat.or_eq_zero_iff.mp hOr
  exact not_or.mpr ⟨not_not.mpr (UScalar.eq_of_val_eq (Nat.or_eq_zero_iff.mp others).2),
    not_not.mpr (UScalar.eq_of_val_eq none6)⟩

/-- The full IP prepare represented by the lower fast path offers no
frame and returns a state with no static route. This covers the PMTU
clock update even if it advances an unsettled host clock. -/
theorem ipNative_prepare_skip_last6Fresh {s : stackOn! lm R MB}
    {next : StackDriven.IpState R MB}
    {header : Option (layer.Header (fictionet_interface_packets.Frame U32))}
    (hSkip : tx.Stack.needs_ip_drain lm.mem s = ok false)
    (hClock : s.ip.host.now.val ≤ s.last_now.val)
    (hPrepare : (ipLayer R MB).prepare s.ip s.last_now = ok (header, next)) :
    header = none ∧ ¬ HasRoutes next ∧ IpSendLast6Fresh (triedRoutes6 next) next := by
  rw [ip_prepare_when_stack_skips s hSkip hClock] at hPrepare
  obtain ⟨host', hPath, hReturn⟩ := Library.bind_ok_inv hPrepare
  obtain ⟨rfl, rfl⟩ := (Prod.mk.inj (Library.ok_inj hReturn))
  have hRoutes : host'.routes4_len = s.ip.host.routes4_len ∧ host'.routes6_len = s.ip.host.routes6_len := by
    rw [IpLayerPmtu.path_mtu_clock_eq] at hPath
    split at hPath
    · obtain ⟨eff, hostTick, hTick⟩ := IpLayerHost.host_tick_val (ipMem R MB) s.ip.host s.last_now
      rw [hTick.run, Std.bind_ok, Std.uncurry_apply_pair] at hPath
      rw [← Library.ok_inj hPath, hTick.host_eq]
      exact ⟨rfl, rfl⟩
    · rw [← Library.ok_inj hPath]
      exact ⟨rfl, rfl⟩
  have none : ¬ HasRoutes { s.ip with host := host' } := fun live =>
    no_routes_of_skip_prepare s hSkip (.of_lens hRoutes.1 hRoutes.2 live)
  exact ⟨rfl, none, fun live => (none (.of_routes6 live)).elim⟩

/-- Wrapping IPv6 with installed static routes refreshes the native cache at
the effective poll clock and preserves the live route table. The header write
and the native address-array bound suffice for this result. -/
theorem ipNative_wrap6_static_last6Fresh
    {s : StackDriven.IpState R MB} {rq : IpSend U32 Unit}
    {sa da : Array U8 16#usize} {now : U64} {out out' : Slice U8} {written : Bool}
    (hClock : s.host.now.val ≤ callTime now)
    (hAddr : s.host.v6_len.val ≤ 4)
    (hRoutes : s.host.routes6_len > 0#usize)
    (hSource : rq.source = .V6 sa) (hDest : rq.destination = .V6 da)
    (hWrite : fictionet_proto_ip.ipv6.write out
      { traffic_class := rq.tos, flow_label := 0#u32, next_header := rq.protocol,
        hop_limit := rq.hop_limit.getD s.host.config.hop_limit, source := core.num.U128.from_be_bytes sa,
        destination := core.num.U128.from_be_bytes da } = ok (written, out')) :
    ∃ next, (ipLayer R MB).wrap s now rq out = ok (next, out') ∧
      next.host.now.val = callTime now ∧ s.host.now.val ≤ next.host.now.val ∧
      triedRoutes6 next = triedRoutes6 s ∧
      IpSendLast6Fresh (triedRoutes6 next) next := by
  let eff := if callNow now > s.host.now then callNow now else s.host.now
  let base := { s.host with now := eff }
  have hEff : (if callNow now > s.host.now then ok (callNow now) else ok s.host.now) =
      ok eff := by
    dsimp only [eff]
    split <;> rfl
  have hEnabled : (s.host.routes6_len != 0#usize) = true := by
    simp [ne_of_gt hRoutes]
  have hWrap : (ipLayer R MB).wrap s now rq out = (do
      let host1 ← Host.set_now (ipMem R MB) base (callNow now)
      let (host2, bytes) ← wrap6 (ipMem R MB) host1 rq.tos rq.protocol
        (rq.hop_limit.getD s.host.config.hop_limit) sa da out
      ok ({ s with host := host2 }, bytes)) := by
    change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
      (ipMem R MB) s now rq out = _
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
    rw [call_time_eq, bind_ok, hEff, bind_ok]
    cases rq.hop_limit <;> simp only [hSource, hDest, Option.getD_none, Option.getD_some,
      base, hEnabled, ↓reduceIte, bind_ok] <;> rfl
  obtain ⟨host1, hSet⟩ : ∃ host1, Host.set_now (ipMem R MB) base (callNow now) = ok host1 :=
    ⟨_, set_now_route_cache_eq (ipMem R MB) base (callNow now)⟩
  have hFrames : host1.v6_len = s.host.v6_len ∧
      host1.routes6 = s.host.routes6 ∧ host1.routes6_len = s.host.routes6_len ∧ host1.default6 = s.host.default6 ∧
      host1.config = s.host.config := by
    rw [set_now_route_cache_eq] at hSet
    cases Library.ok_inj hSet
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hV6Len, hTable, hLen, hFirst, hCfg⟩ := hFrames
  have hAddr1 : host1.v6_len.val ≤ host1.v6.to_slice.length := by
    rw [hV6Len]
    simpa [Array.to_slice, Slice.length] using hAddr
  have hEnabled1 : host1.routes6_len > 0#usize := by rw [hLen]; exact hRoutes
  have hCallLt : (callNow now).val < U64.max := by
    rw [callNow_val]
    have hMax : 0 < U64.max := by simp [U64.max, U64.numBits]
    omega
  have hIdem : callNow (callNow now) = callNow now := callNow_of_lt hCallLt
  have hEffEq : eff = callNow now := by
    dsimp only [eff]
    split_ifs with later
    · rfl
    · have : ¬ s.host.now.val < (callNow now).val := later
      have call : (callNow now).val = callTime now := callNow_val now
      exact UScalar.eq_of_val_eq (by omega)
  have hfresh1 := ipNative_last6Fresh_of_set_now (s := { s with host := base })
    (by
      have e := congrArg UScalar.val hEffEq
      have twice := callNow_val (callNow now)
      rw [hIdem] at twice
      exact le_of_eq (e.trans twice)) hSet
  have hNow1 : host1.now.val = callTime now := calc
    _ = callTime (callNow now) := hfresh1.1
    _ = (callNow (callNow now)).val := (callNow_val _).symm
    _ = (callNow now).val := congrArg UScalar.val hIdem
    _ = callTime now := callNow_val now
  have hWrite1 : fictionet_proto_ip.ipv6.write out
      { traffic_class := rq.tos, flow_label := 0#u32, next_header := rq.protocol,
        hop_limit := rq.hop_limit.getD host1.config.hop_limit, source := core.num.U128.from_be_bytes sa,
        destination := core.num.U128.from_be_bytes da } = ok (written, out') := by
    rw [hCfg]
    exact hWrite
  obtain ⟨_, hop, deadline, _, _, _, hDeadline, hRawWrap⟩ :=
    wrap6_static_route_cache_eq (ipMem R MB) host1 host1.v6.to_slice host1.routes6.to_slice
      rfl hAddr1 rfl hEnabled1 rq.tos rq.protocol (rq.hop_limit.getD host1.config.hop_limit)
      sa da out out' written hWrite1
  let src := core.num.U128.from_be_bytes sa
  let dst := core.num.U128.from_be_bytes da
  let host2 := { host1 with
    last6 := if refreshStaticRoute6 host1 src dst then (src, dst, hop) else host1.last6
    last6_until := if refreshStaticRoute6 host1 src dst then deadline else host1.last6_until }
  refine ⟨{ s with host := host2 }, ?_, hNow1, hClock.trans_eq hNow1.symm, ?_, ?_⟩
  · rw [hWrap, hSet, bind_ok, ← hCfg, hRawWrap, bind_ok, Std.uncurry_apply_pair]
  · simp only [triedRoutes6, liveRoutes6, host2, hTable, hLen, hFirst]
  · intro hNonempty
    by_cases hRefresh : refreshStaticRoute6 host1 src dst
    · right
      have hFuture : host1.now.val < deadline.val := by
        rcases hDeadline with rfl | ⟨_, _, hFuture, rfl⟩
        · have hMaxVal : core.num.U64.MAX.val = U64.max := by
            simp [core.num.U64.MAX, U64.max, U64.numBits]
            rfl
          rw [hMaxVal, hNow1]
          change min now.val (U64.max - 1) < U64.max
          simpa only [callNow_val] using hCallLt
        · exact hFuture
      simpa only [host2, hRefresh, ↓reduceIte] using hFuture
    · have hKeep := hfresh1.2 hNonempty
      simpa only [host2, hRefresh, ↓reduceIte] using hKeep

/-- IP tries the same IPv6 routes in the same order after a send. -/
theorem IpWrapFieldsPreserved.triedRoutes6_eq {s next : StackDriven.IpState R MB} {tick : U64}
    (fields : IpWrapFieldsPreserved s next tick) : triedRoutes6 next = triedRoutes6 s := by
  rw [triedRoutes6, triedRoutes6, liveRoutes6, liveRoutes6, fields.routes6, fields.routes6_len, fields.default6]

/-- Every successful native wrap at the settled poll clock preserves the
IPv6 cache freshness needed by the next header, on either address family. -/
theorem ipNative_wrap_preserves_last6Fresh_at_poll_clock
    {s next : StackDriven.IpState R MB} {rq : IpSend U32 Unit}
    {now : U64} {out out' : Slice U8}
    (hClock : callTime now = s.host.now.val)
    (hFresh : IpSendLast6Fresh (triedRoutes6 s) s)
    (hWrap : (ipLayer R MB).wrap s now rq out = ok (next, out')) :
    next.host.now.val = callTime now ∧ triedRoutes6 next = triedRoutes6 s ∧
      IpSendLast6Fresh (triedRoutes6 next) next := by
  have fields := ip_wrap_fields_preserved hWrap
  have hCall : (callNow now).val = s.host.now.val := (callNow_val now).trans hClock
  have hNextClock : next.host.now.val = (callNow now).val := by
    rw [fields.now_eq, core.cmp.impls.OrdU64.max_val, hCall, Nat.max_self]
  have hRoutes := fields.triedRoutes6_eq
  refine ⟨hNextClock.trans (callNow_val now), hRoutes, fun hNonempty => ?_⟩
  have hOldRoutes : triedRoutes6 s ≠ [] := hRoutes ▸ hNonempty
  have hCount : s.host.routes6_len ≠ 0#usize := mt triedRoutes6_empty.mp hOldRoutes
  have hOldFresh : s.host.last6.2.2 = none ∨ callNow now < s.host.last6_until := by
    rcases hFresh hOldRoutes with hEmpty | hDeadline
    · exact Or.inl hEmpty
    · right
      show (callNow now).val < s.host.last6_until.val
      rwa [hCall]
  rcases fields.last6_fresh_at_tick hCount hOldFresh with hEmpty | hDeadline
  · exact Or.inl hEmpty
  · exact Or.inr (by rw [hNextClock]; exact hDeadline)

#print axioms ipNative_last6Fresh_of_set_now
#print axioms ipNative_host_tick_at_settled_clock
#print axioms ipNative_path_mtu_clock_at_settled_clock
#print axioms no_routes_of_skip_prepare
#print axioms ipNative_prepare_skip_last6Fresh
#print axioms ipNative_wrap6_static_last6Fresh
#print axioms ipNative_wrap_preserves_last6Fresh_at_poll_clock

end StackGlue.Poll

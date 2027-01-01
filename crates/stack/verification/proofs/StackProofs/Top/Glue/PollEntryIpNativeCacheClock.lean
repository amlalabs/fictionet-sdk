import StackProofs.Top.Glue.PollEntryIpConfiguredSendInv
import StackProofs.Top.Glue.PollEntryIpConfigClockLeaves
import StackProofs.Top.Glue.PollLowerPrepare
import StackProofs.Top.Glue.PollTcpSentIpWrapFields
import IpLayer.Effect.PathMtuClock
import IpLayer.Top.SetNow

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams IpLayerHost
open Machines
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- A native route-cache clock update at a time not before the host's clock establishes IPv6
cache freshness directly from its returned host, independently of the IP model state. -/
theorem ipNative_last6Fresh_of_set_now {s : StackDriven.IpState im}
    {host' : StackIpHost im} {now : U64}
    (hClock : s.host.now.val ≤ callTime now)
    (hSet : Host.set_now (ipMem im) s.host now = ok host') :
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
theorem ipNative_host_tick_at_settled_clock (host : StackIpHost im) (now : U64)
    (hClock : callTime now ≤ host.now.val) :
    Host.tick (ipMem im) host now = ok (host.now, host) := by
  have hNotLater : ¬ host.now < callNow now := by
    intro hLater
    have hLt : host.now.val < (callNow now).val := by scalar_tac
    rw [callNow_val] at hLt
    exact (Nat.not_lt_of_ge hClock) hLt
  simpa only [hNotLater, ite_false] using IpLayerHost.host_tick_spec (ipMem im) host now

/-- PMTU clock handling also preserves the complete host at the settled
poll clock, whether or not a path MTU has been learned. -/
theorem ipNative_path_mtu_clock_at_settled_clock (host : StackIpHost im) (now : U64)
    (hClock : callTime now ≤ host.now.val) :
    Host.path_mtu_clock (ipMem im) host now = ok host := by
  rw [IpLayerPmtu.path_mtu_clock_eq]
  split
  · rw [ipNative_host_tick_at_settled_clock host now hClock, Std.bind_ok, Std.uncurry_apply_pair]
  · rfl

/-- A static route is installed; IP then reads the clock whenever it is asked for a frame. -/
def HasRoutes (s : StackDriven.IpState im) : Prop :=
  s.host.routes4_len ≠ 0#usize ∨ s.host.routes6_len ≠ 0#usize

theorem HasRoutes.of_lens {s next : StackDriven.IpState im}
    (len4 : next.host.routes4_len = s.host.routes4_len) (len6 : next.host.routes6_len = s.host.routes6_len)
    (live : HasRoutes next) : HasRoutes s := by
  rwa [HasRoutes, len4, len6] at live

theorem HasRoutes.of_routes4 {s : StackDriven.IpState im} (live : triedRoutes4 s ≠ []) : HasRoutes s :=
  .inl (mt triedRoutes4_empty.mp live)

theorem HasRoutes.of_routes6 {s : StackDriven.IpState im} (live : triedRoutes6 s ≠ []) : HasRoutes s :=
  .inr (mt triedRoutes6_empty.mp live)

/-- The native lower fast path can skip IP preparation only when there are
no live IPv6 routes. Its route-cache freshness condition is then vacuous. -/
theorem no_routes_of_skip_prepare (s : stackOn! lm im)
    (hSkip : tx.Stack.needs_ip_drain lm.mem im.mem s = ok false) : ¬ HasRoutes s.ip := by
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
theorem ipNative_prepare_skip_last6Fresh {s : stackOn! lm im}
    {next : StackDriven.IpState im}
    {header : Option (layer.Header (fictionet_interface_packets.Frame U32))}
    (hSkip : tx.Stack.needs_ip_drain lm.mem im.mem s = ok false)
    (hClock : s.ip.host.now.val ≤ s.last_now.val)
    (hPrepare : (ipLayer im).prepare s.ip s.last_now = ok (header, next)) :
    header = none ∧ ¬ HasRoutes next ∧ IpSendLast6Fresh (triedRoutes6 next) next := by
  rw [ip_prepare_when_stack_skips s hSkip hClock] at hPrepare
  obtain ⟨host', hPath, hReturn⟩ := Library.bind_ok_inv hPrepare
  obtain ⟨rfl, rfl⟩ := (Prod.mk.inj (Library.ok_inj hReturn))
  have hRoutes : host'.routes4_len = s.ip.host.routes4_len ∧ host'.routes6_len = s.ip.host.routes6_len := by
    rw [IpLayerPmtu.path_mtu_clock_eq] at hPath
    split at hPath
    · obtain ⟨eff, hostTick, hTick⟩ := IpLayerHost.host_tick_val (ipMem im) s.ip.host s.last_now
      rw [hTick.run, Std.bind_ok, Std.uncurry_apply_pair] at hPath
      rw [← Library.ok_inj hPath, hTick.host_eq]
      exact ⟨rfl, rfl⟩
    · rw [← Library.ok_inj hPath]
      exact ⟨rfl, rfl⟩
  have none : ¬ HasRoutes { s.ip with host := host' } := fun live =>
    no_routes_of_skip_prepare s hSkip (.of_lens hRoutes.1 hRoutes.2 live)
  exact ⟨rfl, none, fun live => (none (.of_routes6 live)).elim⟩

/-- IP tries the same IPv6 routes in the same order after a send. -/
theorem IpWrapFieldsPreserved.triedRoutes6_eq {s next : StackDriven.IpState im} {tick : U64}
    (fields : IpWrapFieldsPreserved s next tick) : triedRoutes6 next = triedRoutes6 s := by
  rw [triedRoutes6, triedRoutes6, liveRoutes6, liveRoutes6, fields.routes6, fields.routes6_len, fields.default6]

/-- Every successful native wrap at the settled poll clock preserves the
IPv6 cache freshness needed by the next header, on either address family. -/
theorem ipNative_wrap_preserves_last6Fresh_at_poll_clock
    {s next : StackDriven.IpState im} {rq : IpSend U32 fictionet_interface_datagrams.Leading}
    {now : U64} {out out' : Slice U8}
    (hClock : callTime now = s.host.now.val)
    (hFresh : IpSendLast6Fresh (triedRoutes6 s) s)
    (hWrap : (ipLayer im).wrap s now rq out = ok (next, out')) :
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
#print axioms ipNative_wrap_preserves_last6Fresh_at_poll_clock

end StackGlue.Poll

import StackProofs.Top.Glue.PollEntryIpConfiguredSendInv
import StackProofs.Top.Glue.PollEntryIpConfigClockLeaves
import StackProofs.Top.Glue.PollLowerPrepare
import IpLayer.Effect.PathMtuClock

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open Machines
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- A native route-cache clock update establishes IPv6 cache freshness
directly from its returned host, independently of the IP model state. -/
theorem ipNative_last6Fresh_of_set_now {s : StackDriven.IpState R MB}
    {host' : StackIpHost R MB} {now : U64}
    (hSet : Host.set_now (ipMem R MB) s.host now = ok host') :
    host'.now.val = callTime now ∧
      IpSendLast6Fresh (liveRoutes6 { s with host := host' }) { s with host := host' } := by
  rw [IpLayerHost.set_now_route_cache_eq] at hSet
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

/-- The native lower fast path can skip IP preparation only when there are
no live IPv6 routes. Its route-cache freshness condition is then vacuous. -/
theorem ipNative_liveRoutes6_nil_of_skip_prepare (s : Stack R MB)
    (hSkip : tx.Stack.needs_ip_drain s = ok false) :
    liveRoutes6 s.ip = [] := by
  rw [StackEffect.Tx.needs_ip_drain_eq] at hSkip
  obtain ⟨_, _, hSkip⟩ := Library.bind_ok_inv hSkip
  obtain ⟨_, _, hSkip⟩ := Library.bind_ok_inv hSkip
  simp only [Result.ok.injEq, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hSkip
  have hOr := congrArg UScalar.val hSkip.1.1.1
  simp only [UScalar.val_or] at hOr
  have hRoute6 : s.ip.host.routes6_len = 0#usize :=
    UScalar.eq_of_val_eq (Nat.or_eq_zero_iff.mp hOr).2
  rw [liveRoutes6, hRoute6]
  rfl

/-- The full IP prepare represented by the lower fast path offers no
frame and returns a state with no live IPv6 routes. This covers the PMTU
clock update even if it advances an unsettled host clock. -/
theorem ipNative_prepare_skip_last6Fresh {s : Stack R MB}
    {next : StackDriven.IpState R MB}
    {header : Option (layer.Header (fictionet_interface_packets.Frame U32))}
    (hSkip : tx.Stack.needs_ip_drain s = ok false)
    (hClock : s.ip.host.now.val ≤ s.last_now.val)
    (hPrepare : (ipLayer R MB).prepare s.ip s.last_now = ok (header, next)) :
    header = none ∧ liveRoutes6 next = [] ∧ IpSendLast6Fresh (liveRoutes6 next) next := by
  rw [ip_prepare_when_stack_skips s hSkip hClock] at hPrepare
  obtain ⟨host', hPath, hReturn⟩ := Library.bind_ok_inv hPrepare
  obtain ⟨rfl, rfl⟩ := (Prod.mk.inj (Library.ok_inj hReturn))
  have hRoutes : liveRoutes6 { s.ip with host := host' } = liveRoutes6 s.ip := by
    rw [IpLayerPmtu.path_mtu_clock_eq] at hPath
    split at hPath
    · obtain ⟨eff, hostTick, hTick⟩ := IpLayerHost.host_tick_val (ipMem R MB) s.ip.host s.last_now
      rw [hTick.run, Std.bind_ok, Std.uncurry_apply_pair] at hPath
      rw [← Library.ok_inj hPath, hTick.host_eq]
      rfl
    · rw [← Library.ok_inj hPath]
  rw [hRoutes, ipNative_liveRoutes6_nil_of_skip_prepare s hSkip]
  exact ⟨rfl, rfl, fun h => (h rfl).elim⟩

#print axioms ipNative_last6Fresh_of_set_now
#print axioms ipNative_host_tick_at_settled_clock
#print axioms ipNative_path_mtu_clock_at_settled_clock
#print axioms ipNative_liveRoutes6_nil_of_skip_prepare
#print axioms ipNative_prepare_skip_last6Fresh

end StackGlue.Poll

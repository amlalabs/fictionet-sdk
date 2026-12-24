import StackProofs.Top.Glue.PollEntryNativeConfigureStages
import StackProofs.Top.Glue.PollEntryRoutesFactor
import StackProofs.Top.Glue.PollUdpColdWildcardPublicPrefixSources
import StackProofs.Top.Glue.PollNativeMixedPollClockFresh

/-! # The last IPv6 route IP used, at the poll clock

Host IP keeps the last IPv6 source, destination and next hop it routed, and
the time the entry ends. This file says exactly when that entry is fresh at
the poll clock, and what the clock and a new configuration do to it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open Machines

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The last IPv6 route used, and the time it ends. -/
def lastRoute6 (ip : StackDriven.IpState R MB) : (U128 × U128 × Option U128) × U64 :=
  (ip.host.last6, ip.host.last6_until)

/-- No IPv6 route kept. -/
def noLastRoute6 : (U128 × U128 × Option U128) × U64 :=
  ((0#u128, 0#u128, none), core.num.U64.MAX)

/-- What native `set_now` leaves at `tick`: an entry that has ended is gone,
any other is the same. -/
def lastRoute6At (tick : U64) (kept : (U128 × U128 × Option U128) × U64) :
    (U128 × U128 × Option U128) × U64 :=
  if kept.2 ≤ callNow tick then noLastRoute6 else kept

/-- The entry is empty, or ends after the call time of `tick`. -/
def LastRoute6Lasts (tick : U64) (kept : (U128 × U128 × Option U128) × U64) : Prop :=
  kept.1.2.2 = none ∨ callTime tick < kept.2.val

/-- Freshness at the poll clock is two facts: with a static route installed IP's
clock is the poll clock, and with an IPv6 one the entry lasts. -/
theorem ipLast6FreshAtPollClock_iff (s : Stack R MB) :
    IpLast6FreshAtPollClock s ↔
      (HasRoutes s.ip → s.ip.host.now.val = callTime s.last_now) ∧
        (liveRoutes6 s.ip ≠ [] → LastRoute6Lasts s.last_now (lastRoute6 s.ip)) := by
  refine and_congr_right fun clock => forall_congr' fun installed => ?_
  rw [clock (.of_routes6 installed)]
  rfl

/-- Native `advance_time` does not touch IP. From a fresh entry, the advanced
stack is fresh exactly when no static route is installed or the call time did not
move. -/
theorem advance_time_last6Fresh_iff {s s' : iface.InterfaceOf R MB} {timestamp eff : time.Instant}
    (run : iface.InterfaceOf.advance_time s timestamp = ok (eff, s'))
    (fresh : IpLast6FreshAtPollClock s.stack) :
    s'.stack.ip = s.stack.ip ∧
      (IpLast6FreshAtPollClock s'.stack ↔
        ¬ HasRoutes s.stack.ip ∨ callTime s'.stack.last_now = callTime s.stack.last_now) := by
  have ip : s'.stack.ip = s.stack.ip := by rw [iface_advance_time_stack run]
  refine ⟨ip, ?_⟩
  rw [ipLast6FreshAtPollClock_iff] at fresh ⊢
  rw [ip]
  constructor
  · intro next
    by_cases installed : HasRoutes s.stack.ip
    · exact .inr ((next.1 installed).symm.trans (fresh.1 installed))
    · exact .inl installed
  · rintro (none | same)
    · exact ⟨fun installed => (none installed).elim, fun installed => (none (.of_routes6 installed)).elim⟩
    · simpa only [LastRoute6Lasts, same] using fresh

private theorem stack_configure_true_entry_and_clocks {st st' : Stack R MB}
    {addrs4 : Std.Array Cidr4 8#usize} {n4 : Usize}
    {addrs6 : Std.Array Cidr6 8#usize} {n6 : Usize} {routing : fictionet_layer_ip.given.Routing}
    (run : Stack.configure st addrs4 n4 addrs6 n6 routing = ok (true, st')) :
    lastRoute6 st'.ip = noLastRoute6 ∧ st'.last_now = st.last_now ∧
      st'.ip.host.now = st.ip.host.now := by
  obtain ⟨_, _, ipStable, _, clock⟩ := stack_configure_factor run
  obtain ⟨stages⟩ := Stack_configure_native_stages run
  obtain ⟨entry, ends⟩ := ip_configure6_clears_last6 stages.configure6
  refine ⟨?_, clock, ipStable.2.2.2.2.1⟩
  rw [stages.returned_layers.2.1]
  exact Prod.ext entry ends

/-- An applied native `configure` empties the entry and moves no clock. The
new stack is fresh exactly when it has no static route or IP's clock was
already the poll clock. -/
theorem stack_configure_last6Fresh_iff {st st' : Stack R MB}
    {addrs4 : Std.Array Cidr4 8#usize} {n4 : Usize}
    {addrs6 : Std.Array Cidr6 8#usize} {n6 : Usize} {routing : fictionet_layer_ip.given.Routing}
    (run : Stack.configure st addrs4 n4 addrs6 n6 routing = ok (true, st')) :
    lastRoute6 st'.ip = noLastRoute6 ∧ st'.last_now = st.last_now ∧
      st'.ip.host.now = st.ip.host.now ∧
      (IpLast6FreshAtPollClock st' ↔
        (HasRoutes st'.ip → st.ip.host.now.val = callTime st.last_now)) := by
  obtain ⟨entry, clock, now⟩ := stack_configure_true_entry_and_clocks run
  refine ⟨entry, clock, now, ?_⟩
  rw [ipLast6FreshAtPollClock_iff, entry, clock, now]
  exact ⟨fun fresh => fresh.1, fun same => ⟨same, fun _ => .inl rfl⟩⟩

#print axioms ipLast6FreshAtPollClock_iff
#print axioms advance_time_last6Fresh_iff
#print axioms stack_configure_last6Fresh_iff

end StackGlue.Poll

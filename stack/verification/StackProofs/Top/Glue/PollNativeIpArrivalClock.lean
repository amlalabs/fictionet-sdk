import StackProofs.Top.Glue.PollNativeIpEgressFixedClock
import StackProofs.Top.Glue.PollNativeOwedExpireSlots
import StackProofs.Top.Glue.PollPublicRouteLifecycleIpArrive
import IpLayer.Top.Arrive.LastRoute6

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_packets
open Machines
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- At the reached poll tick, native IP arrivals preserve the clock ceiling
and keep the IPv6 cache ready whenever live IPv6 routes remain installed. -/
theorem IpEgressClockReadyAt.of_arrive {tick : U64} {s next : StackDriven.IpState R MB}
    {below : ToIp (Slice U8)} {answer}
    (ready : IpEgressClockReadyAt tick s) (bounded : tick.val < U64.max)
    (ran : (ipTakes R MB).arrive s tick below = ok (answer, next)) :
    IpEgressClockReadyAt tick next := by
  have timeEq := callTime_eq_val_of_lt_max bounded
  have sameRoutes := (ip_arrive_keeps_installed_routes ran).liveRoutes6_eq
  have clock := IpLayerTop.arrive_clock StackDriven.ipMem_laws ran
  have atTick (nonempty : liveRoutes6 next ≠ []) :
      next.host.now = tick ∧ (next.host.last6.2.2 = none ∨ next.host.now.val < next.host.last6_until.val) := by
    have priorNonempty : liveRoutes6 s ≠ [] := sameRoutes ▸ nonempty
    have was : s.host.now.val = tick.val := (ready.settled priorNonempty).trans timeEq
    have same : next.host.now.val = tick.val := by omega
    refine ⟨UScalar.eq_of_val_eq same, ?_⟩
    rcases IpLayerTop.arrive_last_route6 StackDriven.ipMem_laws ran with ⟨route, end_⟩ | ⟨route, -⟩
    · rw [route, end_, same, ← was]; exact ready.fresh priorNonempty
    · rw [route]; exact .inl rfl
  refine ⟨timeEq.symm ▸ ip_arrive_clock_le ran (timeEq ▸ ready.ceiling) le_rfl, ?_, ?_⟩
  · intro nonempty
    rw [(atTick nonempty).1, timeEq]
  · intro nonempty
    exact (atTick nonempty).2

#print axioms IpEgressClockReadyAt.of_arrive

end StackGlue.Poll

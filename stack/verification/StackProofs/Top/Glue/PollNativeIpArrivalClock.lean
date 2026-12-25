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
and keep the clock and the IPv6 cache ready while static routes are installed. -/
theorem IpEgressClockReadyAt.of_arrive {tick : U64} {s next : StackDriven.IpState R MB}
    {below : ToIp (Slice U8)} {answer}
    (ready : IpEgressClockReadyAt tick s) (bounded : tick.val < U64.max)
    (ran : (ipTakes R MB).arrive s tick below = ok (answer, next)) :
    IpEgressClockReadyAt tick next := by
  have timeEq := callTime_eq_val_of_lt_max bounded
  have routes := ip_arrive_keeps_installed_routes ran
  have clock := IpLayerTop.arrive_clock StackDriven.ipMem_laws ran
  have atTick (live : HasRoutes next) : s.host.now.val = tick.val ∧ next.host.now.val = tick.val := by
    have was := (ready.settled (.of_lens routes.2.1 routes.2.2.2.1 live)).trans timeEq
    exact ⟨was, by omega⟩
  refine ⟨timeEq.symm ▸ ip_arrive_clock_le ran (timeEq ▸ ready.ceiling) le_rfl,
    fun live => (atTick live).2.trans timeEq.symm, fun nonempty => ?_⟩
  obtain ⟨was, same⟩ := atTick (.of_routes6 nonempty)
  rcases IpLayerTop.arrive_last_route6 StackDriven.ipMem_laws ran with ⟨route, end_⟩ | ⟨route, -⟩
  · rw [route, end_, same, ← was]; exact ready.fresh (routes.liveRoutes6_eq ▸ nonempty)
  · rw [route]; exact .inl rfl

#print axioms IpEgressClockReadyAt.of_arrive

end StackGlue.Poll

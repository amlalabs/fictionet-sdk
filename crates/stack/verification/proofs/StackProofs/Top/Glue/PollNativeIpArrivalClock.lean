import StackProofs.Top.Glue.PollNativeIpEgressFixedClock
import StackProofs.Top.Glue.PollNativeOwedExpireSlots
import StackProofs.Top.Glue.IpSameReading
import StackProofs.Top.Glue.PollEntryIpArriveClockLeaves
import StackProofs.Top.Glue.PollEntryIpConfigClockLeaves
import StackProofs.Top.Glue.PollNativeRetainedConfigureReadback
import StackProofs.Top.Glue.PollNativeEmptyRoutesInductiveOps
import IpLayer.Top.Arrive.LastRoute6

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_packets
open Machines
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

/-- At the reached poll tick, native IP arrivals preserve the clock ceiling
and keep the clock and the IPv6 cache ready while static routes are installed. -/
theorem IpEgressClockReadyAt.of_arrive {tick : U64} {s next : StackDriven.IpState im}
    {below : ToIp (Slice U8)} {answer}
    (ready : IpEgressClockReadyAt tick s) (bounded : tick.val < U64.max)
    (ran : (ipTakes im).arrive s tick below = ok (answer, next)) :
    IpEgressClockReadyAt tick next := by
  have timeEq := callTime_eq_val_of_lt_max bounded
  have routes := (SameFitted.of (IpLayerTop.arrive_reads StackDriven.ipMem_laws ran)).settled
  have clock := IpLayerTop.arrive_clock StackDriven.ipMem_laws ran
  have atTick (live : HasRoutes next) : s.host.now.val = tick.val ∧ next.host.now.val = tick.val := by
    have was := (ready.settled (.of_lens routes.routeLens.1 routes.routeLens.2 live)).trans timeEq
    exact ⟨was, by omega⟩
  refine ⟨timeEq.symm ▸ ip_arrive_clock_le ran (timeEq ▸ ready.ceiling) le_rfl,
    fun live => (atTick live).2.trans timeEq.symm, fun nonempty => ?_⟩
  obtain ⟨was, same⟩ := atTick (.of_routes6 nonempty)
  rcases IpLayerTop.arrive_last_route6 StackDriven.ipMem_laws ran with ⟨route, end_⟩ | ⟨route, -⟩
  · rw [route, end_, same, ← was]; exact ready.fresh (routes.has_routes6 nonempty)
  · rw [route]; exact .inl rfl

#print axioms IpEgressClockReadyAt.of_arrive

end StackGlue.Poll

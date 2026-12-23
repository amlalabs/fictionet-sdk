import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressIpClockKept
import StackProofs.Lemmas.Driven.IpMemory
import IpLayer.Top.Arrive.Settings
import IpLayer.Top.Arrive.LastRoute6

/-! # The last IPv6 route through one native IP arrival

Any packet or link notice keeps the static IPv6 routes, and keeps the last route used or
empties it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {kept : StackIpHost R MB}

theorem ip_arrive_route6Kept
    {ip ip' : StackEffect.StackIp R MB} {now : U64}
    {below : fictionet_interface_packets.ToIp (Slice U8)} {a}
    (ha : (StackDriven.Prepare.ipTakes R MB).arrive ip now below = ok (a, ip'))
    (hcur : Route6Kept kept ip.host) :
    Route6Kept kept ip'.host := by
  obtain ⟨-, -, -, -, -, table, count, -⟩ := IpLayerTop.arrive_settings StackDriven.ipMem_laws ha
  refine ⟨table.trans hcur.1, count.trans hcur.2.1, ?_⟩
  rcases IpLayerTop.arrive_last_route6 StackDriven.ipMem_laws ha with ⟨route, end_⟩ | ⟨route, end_⟩
  · rw [route, end_]; exact hcur.2.2
  · rw [route, end_]; exact .inr rfl

end StackGlue.Poll

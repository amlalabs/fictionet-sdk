import StackProofs.Top.Glue.PollEntryIpConfigClockLeaves
import StackProofs.Lemmas.Driven.IpMemory
import IpLayer.Lemmas.V6.Base.ForUs6Loop
import IpLayer.Top.Arrive.Clock
import FictionetLayerIp.Groups.v6_arrive

/-! IP's clock over an arrival, against a bound. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

namespace StackGlue.Poll

theorem ip_arrive_clock_le {im : IpMemory}
    {ip ip' : StackEffect.StackIp im} {now bound : U64}
    {below : fictionet_interface_packets.ToIp (Slice U8)} {a}
    (ha : (StackDriven.Prepare.ipTakes im).arrive ip now below = ok (a, ip'))
    (hcur : ip.host.now.val ≤ bound.val) (hnow : now.val ≤ bound.val) :
    ip'.host.now.val ≤ bound.val := by
  have := (IpLayerTop.arrive_clock StackDriven.ipMem_laws ha).2
  omega

end StackGlue.Poll

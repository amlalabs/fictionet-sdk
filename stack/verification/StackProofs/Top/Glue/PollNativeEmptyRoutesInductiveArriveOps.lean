import StackProofs.Top.Glue.PollNativeEmptyRoutesInductiveLayerOps
import StackProofs.Top.Glue.PollEntryIpArriveClockLeaves
import IpLayer.Top.Arrive.Settings

/-! # Native route-count preservation for `Ip.Takes.arrive`

Every successful native `(ipTakes R MB).arrive` call leaves `routes4_len` and `routes6_len`
unchanged (`SameRouteLens`), and hence preserves `IpNativeEmptyRoutes`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

/-- Every successful native `Ip.Takes.arrive` return leaves `routes4_len` and
`routes6_len` unchanged. -/
theorem ip_arrive_keeps_route_lens {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now : U64}
    {below : fictionet_interface_packets.ToIp (Slice U8)} {a}
    (ha : (ipTakes R MB).arrive ip now below = ok (a, ip')) :
    SameRouteLens ip.host ip'.host := by
  obtain ⟨-, -, -, -, count4, -, count6, -⟩ := IpLayerTop.arrive_settings StackDriven.ipMem_laws ha
  exact ⟨count4, count6⟩

/-- Every successful native `Ip.Takes.arrive` return preserves `IpNativeEmptyRoutes`. -/
theorem ip_arrive_keeps_empty_routes {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now : U64}
    {below : fictionet_interface_packets.ToIp (Slice U8)} {a}
    (ha : (ipTakes R MB).arrive ip now below = ok (a, ip'))
    (hEmpty : IpNativeEmptyRoutes ip) :
    IpNativeEmptyRoutes ip' :=
  hEmpty.of_sameRouteLens (ip_arrive_keeps_route_lens ha)

#print axioms ip_arrive_keeps_route_lens
#print axioms ip_arrive_keeps_empty_routes

end StackGlue.Poll

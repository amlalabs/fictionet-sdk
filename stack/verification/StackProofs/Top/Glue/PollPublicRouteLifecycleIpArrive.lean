import StackProofs.Top.Glue.PollPublicRouteLifecycleIpOps
import StackProofs.Top.Glue.PollEntryIpArriveClockLeaves
import IpLayer.Top.Arrive.Settings

/-! # Installed static-route preservation for `Ip.Takes.arrive`

Every successful native `(ipTakes R MB).arrive` call leaves `routes4`, `routes4_len`, `routes6`,
`routes6_len`, and `route_limits` unchanged (`SameInstalledRoutes`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

/-- Every successful native `Ip.Takes.arrive` return leaves `routes4`,
`routes4_len`, `routes6`, `routes6_len`, and `route_limits` unchanged. -/
theorem ip_arrive_keeps_installed_routes {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now : U64}
    {below : fictionet_interface_packets.ToIp (Slice U8)} {a}
    (ha : (ipTakes R MB).arrive ip now below = ok (a, ip')) :
    SameInstalledRoutes ip.host ip'.host := by
  obtain ⟨config, -, -, table4, count4, table6, count6, limits, -⟩ :=
    IpLayerTop.arrive_settings StackDriven.ipMem_laws ha
  exact ⟨table4, count4, table6, count6, limits, congrArg (·.any_ip) config⟩

#print axioms ip_arrive_keeps_installed_routes

end StackGlue.Poll

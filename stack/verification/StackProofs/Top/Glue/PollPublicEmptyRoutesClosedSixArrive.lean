import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedSixEmit
import StackProofs.Lemmas.Driven.IpMemory
import IpLayer.Top.Arrive.Settings
import IpLayer.Top.Arrive.Limit4

/-! # Native IPv6 table fit preservation for `Ip.Takes.arrive` -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

/-- Every successful native `Ip.Takes.arrive` return leaves `six.len`,
`tableLimits`, `config.mtu`, `programSet` and `limit4` unchanged. -/
theorem ip_arrive_keeps_six_fit {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now : U64}
    {below : fictionet_interface_packets.ToIp (Slice U8)} {a}
    (ha : (ipTakes R MB).arrive ip now below = ok (a, ip')) :
    SameSixFit ip.host ip'.host := by
  obtain ⟨config, -, -, -, -, -, -, routes, addresses, groups4, count4, groups6, count6, -, count, -⟩ :=
    IpLayerTop.arrive_settings StackDriven.ipMem_laws ha
  refine ⟨count, congrArg₂ Prod.mk addresses routes, congrArg (·.mtu) config, ?_, IpLayerTop.arrive_limit4 StackDriven.ipMem_laws ha⟩
  unfold programSet
  rw [groups4, count4, groups6, count6, show ip'.host.config.any_ip = ip.host.config.any_ip from congrArg (·.any_ip) config]

#print axioms ip_arrive_keeps_six_fit

end StackGlue.Poll

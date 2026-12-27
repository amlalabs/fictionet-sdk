import IpLayer.Top.Rfc.IpRelCore
import FictionetLayerIp.Groups.Ip_gateway4
import FictionetLayerIp.Groups.Ip_gateway6
import FictionetLayerIp.Groups.Ip_mtu

/-! # What IP's configuration readers answer

On every state related to `rfc/ip`'s host, `Ip::gateway4` answers the IPv4 default gateway the
host's state names, `Ip::gateway6` the IPv6 default router it names, and `Ip::mtu` the link MTU
IP was built with. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerSend
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- `Ip::gateway4` answers the IPv4 default gateway of the state the log runs to. -/
theorem ipRel_gateway4
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {hosts : Whole.Hosts}
    {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {log : List Whole.Ev} {calls : List IpEv}
    (live : IpRelHosts mem hosts c₀ e4 g4 g6 ct ip log calls) :
    ∃ g q, Ip.gateway4 mem ip = ok g ∧
      Machines.Rfc.Runs (fun q₀ => IpLayerRuns.Start hosts q₀ ∧ ct q₀)
        (Whole.HostStepAnyIds4 hosts ipChoices) log q ∧
      q.gateway4 = RfcFormIpReading.ipGateway4 g := by
  obtain ⟨c, e6, _, q, rel⟩ := live
  refine ⟨ip.host.config.gateway4, q, rfl, rel.runs.any, ?_⟩
  rw [rel.inv.cfgEq]
  exact rel.inv.gateway4

/-- `Ip::gateway6` answers the IPv6 default router of the state the log runs to: the one
configured, else the one the link named. -/
theorem ipRel_gateway6
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {hosts : Whole.Hosts}
    {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {log : List Whole.Ev} {calls : List IpEv}
    (live : IpRelHosts mem hosts c₀ e4 g4 g6 ct ip log calls) :
    ∃ g q, Ip.gateway6 mem ip = ok g ∧
      Machines.Rfc.Runs (fun q₀ => IpLayerRuns.Start hosts q₀ ∧ ct q₀)
        (Whole.HostStepAnyIds4 hosts ipChoices) log q ∧
      routerOf g = q.six.defaultRouter := by
  obtain ⟨c, e6, _, q, rel⟩ := live
  refine ⟨ip.host.config.gateway6, q, rfl, rel.runs.any, ?_⟩
  have six := rel.inv.six
  rw [rel.inv.cfgEq, six.default]
  unfold Whole.Six.defaultRouter
  rw [six.gateway, six.router]
  by_cases zero : ip.host.six.gateway = 0#u128
  · simp [zero, routerOf]
  · simp [zero, routerOf]

/-- `Ip::mtu` answers the link MTU IP was configured with. -/
theorem ipRel_mtu
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {hosts : Whole.Hosts}
    {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {log : List Whole.Ev} {calls : List IpEv}
    (live : IpRelHosts mem hosts c₀ e4 g4 g6 ct ip log calls) :
    Ip.mtu mem ip = ok c₀.mtu := by
  obtain ⟨c, e6, gateway, q, rel⟩ := live
  have same : c.mtu = c₀.mtu := by rw [gateway]
  show ok ip.host.config.mtu = ok c₀.mtu
  rw [rel.inv.cfgEq, same]

end IpLayerTop

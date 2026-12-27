import IpLayer.Top.Rfc.NoticeAddress

/-! # An arrival changes no setting of IP -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- What the program set or configured is as it was: the configuration but for its IPv6 gateway, which
a Router Advertisement can change, the IPv4 and IPv6 addresses, the static routes, the limits, the
groups, and the counters of the IPv4 Identification. -/
theorem arrive_settings {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (laws : MemLaws mem)
    {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {below : fictionet_interface_packets.ToIp (Slice U8)} {a}
    (run : (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
      mem).arrive ip now below = ok (a, ip')) :
    ip'.host.config = { ip.host.config with gateway6 := ip'.host.config.gateway6 } ∧
      ip'.host.v4 = ip.host.v4 ∧ ip'.host.v4_len = ip.host.v4_len ∧
      ip'.host.routes4 = ip.host.routes4 ∧ ip'.host.routes4_len = ip.host.routes4_len ∧
      ip'.host.routes6 = ip.host.routes6 ∧ ip'.host.routes6_len = ip.host.routes6_len ∧
      ip'.host.route_limits = ip.host.route_limits ∧
      ip'.host.address_limits = ip.host.address_limits ∧
      ip'.host.groups4 = ip.host.groups4 ∧ ip'.host.groups4_len = ip.host.groups4_len ∧
      ip'.host.groups6 = ip.host.groups6 ∧ ip'.host.groups6_len = ip.host.groups6_len ∧
      ip'.host.six.addresses = ip.host.six.addresses ∧ ip'.host.six.len = ip.host.six.len ∧
      ip'.host.ident4 = ip.host.ident4 := by
  have link := (IpLayerMoves.ip_arrive_moves laws run).1
  have same := link.moves.host.settings
  simp only [IpLayerMoves.hostSettings, Prod.mk.injEq] at same
  obtain ⟨config, ⟨v4, v4_len⟩, ⟨r4, r4_len, -⟩, ⟨r6, r6_len, -⟩, ⟨routes, addresses⟩, ⟨g4, g4_len⟩,
    ⟨g6, g6_len⟩, -, ident, -⟩ := same
  exact ⟨config, v4, v4_len, r4, r4_len, r6, r6_len, routes, addresses, g4, g4_len, g6, g6_len,
    link.places.1, link.places.2, ident⟩

end IpLayerTop

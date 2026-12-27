import StackProofs.Top.Glue.PollConfiguredNativeHooks
import StackProofs.Top.Glue.PollEntryIpConfiguredMtu
import LinkLayer.Top.Form.BareIp.Rel

/-! Scheduled transport hooks for bare IP at the configured device MTU. -/

open Aeneas Aeneas.Std Result fictionet_stack
open Machines Machines.Calls Machines.Storage
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {B₁ U₁ W₁ D₁ B₂ U₂ W₂ D₂ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ Q₄ A₄ : Type}
variable {deviceMtu : U32}
variable {rd₁ : PollLinkReading B₁ U₁ W₁ D₁}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
variable {rd₂ : PollIpReading B₂ U₂ W₂ D₂}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {a₃ : Api (fictionet_layer_tcp.Tcp TM B G C O) TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer}
variable {r₃ : Rfc TcpLayerTopJoin.TcpSettleEv B₃ U₃ W₃ D₃}
variable {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer}
variable {tcpLaws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst}
variable {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
variable {cookieKey : Option TcpCookieKey}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {a₄ : Api (fictionet_layer_udp.Udp UM U P Rows Addr) Q₄ A₄}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄} {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ Q₄ A₄}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List (PollUdpEv Q₄ A₄) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
variable {initial : Joined R MB TM UM B G C O U P Rows Addr}

/-- The evolving bare-IP Link configuration supplies the two concrete MTUs
used by the local transport hooks at the constructor's device MTU. -/
theorem _root_.LinkLayerForm.BareIpConfigRel.configured_link_mtus {linkCfg : _root_.Link.Calls.Config}
    {link : StackDriven.LinkState} {log : List LinkConfigEv} {history : List PollLinkEv}
    (mtu : linkCfg.deviceMtu = deviceMtu.val)
    {ahead : Prop} (rel : BareIpLogRel ahead linkCfg link log history) :
    link.medium = .Ip ∧ link.device_mtu = deviceMtu ∧ link.nd.link_mtu = deviceMtu := by
  obtain ⟨medium, device, _, v6, _⟩ := rel.outgoing_mtus
  have nativeMtu : link.device_mtu = deviceMtu := UScalar.eq_of_val_eq (device.trans mtu)
  exact ⟨medium, nativeMtu, v6.trans nativeMtu⟩

#print axioms BareIpConfigRel.configured_link_mtus

end StackGlue.Poll

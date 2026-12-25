import StackProofs.Top.Glue.PollUdpRetainedBundleSequenceReplay
import StackProofs.Top.Glue.PollUdpRetainedBundlePack

/-! Native UDP constructor adaptation for recorded routed applications. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip fictionet_layer_udp
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim UdpLayerRfc
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedUdpBundleSequence

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ : Type}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
variable {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
variable {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
variable {sz₂ : fictionet_interface_datagrams.IpSend U32 Unit → Nat → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
variable {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpSettleCall TcpSettleAnswer} {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
  List (PollTcpEv TcpSettleCall TcpSettleAnswer) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {B₄ U₄ W₄ D₄ : Type}
variable {r₄ : Rfc RetainedUdpEvent B₄ U₄ W₄ D₄}
variable {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer}
variable {b₄ : Nat}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "UdpMem" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- Constructor-level retained UDP pack witness produced directly from `Udp.new`,
matching `retainedUdpBundleRel_of_new` so `retainedUdpBundlePack_of_new` snaps
directly into cold and warm routed application theorems. -/
def RetainedUdpPackFromNew
    (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    (udpCfg : fictionet_layer_udp.memory.Config)
    (udpHost : fictionet_layer_udp.memory.HostConfig)
    (udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr)
    (udpState : fictionet_layer_udp.Udp UM U P Rows Addr) : Prop :=
  fictionet_layer_udp.Udp.new mem udpCfg udpHost udpArenas = ok (some udpState) →
  ∃ (c₀ : Cfg) (n : Usize) (facts₀ : Udp.Host.Facts)
    (udpPack : UdpBundlePack mem udpState RetainedUdpEvent),
    facts₀.sendFacts = sendFactsOf c₀ ∧
    udpPack.r₄ = retainedUdpForm facts₀ c₀ ∧
    udpPack.Rel₄ = RetainedUdpBundleRel mem c₀ facts₀ n

/-- The actual UDP constructor provides the retained layer for recorded calls. -/
theorem retainedUdpPackFromNew_of_storage
    (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    (storage : UdpStorageLaws mem)
    (config : fictionet_layer_udp.memory.Config)
    (host : fictionet_layer_udp.memory.HostConfig)
    (arenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr)
    (state : fictionet_layer_udp.Udp UM U P Rows Addr) :
    RetainedUdpPackFromNew mem config host arenas state := by
  intro native
  obtain ⟨c, count, facts, pack, _, layerFacts, _, _, form, relation⟩ :=
    retainedUdpBundlePack_of_new mem storage config host arenas state native
  exact ⟨c, count, facts, pack, layerFacts.send_facts, form, relation⟩

end RetainedUdpBundleSequence

#print axioms retainedUdpPackFromNew_of_storage
end StackGlue.Poll

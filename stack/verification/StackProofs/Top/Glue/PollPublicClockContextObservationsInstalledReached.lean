import StackProofs.Top.Glue.PollPublicClockContextObservationsInstalled
import StackProofs.Top.Glue.PollPublicRoutedMixedRecorded

/-! # An accepted configure at a reached state -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip fictionet_layer_udp
open Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "UdpMem" => udp.fictionet_layer_udpmemoryMemoryInst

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
variable {E₄ B₄ U₄ W₄ D₄ : Type}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
variable {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer}
variable {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List UdpPullHistoryItem → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}

local notation "RoutedLive" bundle:max linkLaws:max deviceMtu:max =>
  PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
    (AdmittedRouteLifecycleStagedLive bundle linkLaws (fun sk : Socks => UdpSocketTableInv udp (sockets.SocketSet.udp sk)))

/-- At a live state an accepted `configure` makes the reads answer the new list and
gives IP every requested IPv6 address and the IPv4 addresses it has room for. -/
theorem public_configure_accepted_of_live
    {bundleInitial initial : Layers} {deviceMtu : U32}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem deviceMtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial
      (some (fun s => Last6Fresh (liveRoutes6 s) s))}
    (laws : RouteLifecycleBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂ Rel₃ Rel₄
      (fun sk => UdpSocketTableInv udp sk.udp))
    {before after : iface.InterfaceOf R MB} {ss : Socks} {control : Control} {joined : Layers} {a : iface.Addressing}
    (live : (RoutedLive bundle laws.linkLaws deviceMtu) initial before ss control joined)
    (ran : iface.InterfaceOf.configure before a = ok (true, after)) : PublicAddressingInstalled before after a := by
  have ipEq : joined.lower.upper = before.stack.ip := by rw [live.related.2]; rfl
  obtain ⟨_, _, ipLive⟩ := emptyRoutes_staged_outer_ip_live live.startLive.2.2.2 ipEq
  obtain ⟨bounds, _, owed⟩ := laws.ipCommitReadback ipLive
  exact public_configure_accepted bounds owed ran

#print axioms public_configure_accepted_of_live

end StackGlue.Poll

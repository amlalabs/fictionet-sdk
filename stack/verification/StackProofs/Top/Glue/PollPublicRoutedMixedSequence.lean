import StackProofs.Top.Glue.PollPublicRoutedMixedSequenceCore

/-! Deferred addressing and final-poll preservation for routed mixed traces. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip fictionet_layer_udp
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedMixedSequenceInduction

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
variable {E₄ B₄ U₄ W₄ D₄ : Type}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
variable {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer}
variable {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List UdpPullHistoryItem → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "UdpMem" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "UdpRows" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst

/-- A native mixed history with addressing updates that are staged for a later
poll. Socket operations and further requests may occur before that poll. -/
inductive PublicMixedDeferredSequence
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (deviceMtu : U32) : State → State → Prop where
  | nil (s : State) : PublicMixedDeferredSequence driver tcp udp deviceMtu s s
  | mixed {before middle after : State}
      (call : PublicRoutedMixedStep driver tcp udp deviceMtu before middle)
      (rest : PublicMixedDeferredSequence driver tcp udp deviceMtu middle after) :
      PublicMixedDeferredSequence driver tcp udp deviceMtu before after
  | setAddressing {before middle after : State} (addressing : iface.Addressing)
      (ran : iface.InterfaceOf.set_addressing before.ifaceState addressing = ok middle.ifaceState)
      (devEq : middle.dev = before.dev) (sockEq : middle.sockets = before.sockets)
      (rest : PublicMixedDeferredSequence driver tcp udp deviceMtu middle after) :
      PublicMixedDeferredSequence driver tcp udp deviceMtu before after

inductive PublicMixedDeferredObservations
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    State → State → Prop where
  | nil (s : State) : PublicMixedDeferredObservations driver tcp udp s s
  | cons {before middle after : State}
      (obs : PublicMixedDeferredObservation driver tcp udp before middle)
      (rest : PublicMixedDeferredObservations driver tcp udp middle after) :
      PublicMixedDeferredObservations driver tcp udp before after

theorem PublicMixedDeferredObservations.appliedRoutesHistory
    {before after : State}
    (obs : PublicMixedDeferredObservations driver tcp udp before after)
    (applied : iface.Addressing) :
    ∃ appliedAfter, AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp)
      before applied after appliedAfter := by
  induction obs generalizing applied with
  | nil s => exact ⟨applied, .nil s applied⟩
  | cons head _ ih =>
    obtain ⟨appliedMid, step⟩ := head.appliedRoutesStep (applied := applied)
    obtain ⟨appliedAfter, tail⟩ := ih appliedMid
    exact ⟨appliedAfter, .cons step tail⟩

end RoutedMixedSequenceInduction

end StackGlue.Poll

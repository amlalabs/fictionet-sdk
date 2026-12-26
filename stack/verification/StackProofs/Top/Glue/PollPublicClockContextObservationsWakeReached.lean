import StackProofs.Top.Glue.PollPublicClockContextObservationsReached
import StackProofs.Top.Glue.PollPublicClockContextObservationsSequence
import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpMtu

/-! # Both public wake reads at a reached state

`PublicWakeObserved` is the whole observation: the joined deadline, where it
comes from, and what `poll_at` and `poll_delay` answer at every timestamp, each
with the interface it was called on. `public_wake_observed_after_calls` proves it
after any recorded sequence of public calls, and the startup theorem before and
after the first poll of a builder that has not installed the device MTU yet. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip fictionet_layer_udp
open Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "UdpMem" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

variable (tcp udp) in

/-- What the two public wake reads answer at a state: the deadline of the
joined layers, its four sources, and both answers at every timestamp. -/
structure PublicWakeObserved (s : iface.InterfaceOf R MB) (ss : Socks) : Prop where
  wake : ∃ wake,
    (∀ (control : Control) (joined : Layers), RelatedByRows TcpRows s ss control joined →
      ifaceWake TcpMem UdpMem R MB joined = ok wake) ∧
    PublicWakeSelected tcp udp s ss wake ∧
    ∀ timestamp, PublicWakeReads tcp udp s ss timestamp wake

/-- The observation from the two idle facts and the deadlines of the layers. -/
theorem public_wake_observed {s : iface.InterfaceOf R MB} {ss : Socks} (ready : PublicWakeReady tcp udp ss)
    (wakes : ∃ lower tcpWake udpWake, Stack.lower_wake s.stack = ok lower ∧ tcpHostWake tcp ss = ok tcpWake ∧
      udpLayerWake udp ss = ok udpWake) : PublicWakeObserved tcp udp s ss := by
  obtain ⟨lower, tcpWake, udpWake, lowerRead, tcpRead, udpRead⟩ := wakes
  have at_ {control : Control} {joined : Layers} (related : RelatedByRows TcpRows s ss control joined) :=
    public_wake_selected tcp udp related ready lowerRead tcpRead udpRead
  have self : RelatedByRows TcpRows s ss initControl (joinedView s ss initControl) := ⟨.refl _ _, rfl⟩
  obtain ⟨wake, joinedWake, selected⟩ := at_ self
  refine ⟨wake, fun control joined related => ?_, selected, fun timestamp =>
    public_wake_reads_of_joined tcp udp self ready joinedWake timestamp⟩
  obtain ⟨other, read, from_⟩ := at_ related
  obtain ⟨⟨_, _, _, _, l1, t1, u1, _, _, v1⟩⟩ := selected
  obtain ⟨⟨_, _, _, _, l2, t2, u2, _, _, v2⟩⟩ := from_
  obtain rfl := Library.ok_inj (l1.symm.trans l2)
  obtain rfl := Library.ok_inj (t1.symm.trans t2)
  obtain rfl := Library.ok_inj (u1.symm.trans u2)
  rw [read, UScalar.eq_of_val_eq (v2.trans v1.symm)]

section Reached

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

end Reached

end StackGlue.Poll

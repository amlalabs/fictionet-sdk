import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollPublicClockContextObservationsReached
import StackProofs.Top.Glue.PollPublicClockContextObservationsSequence
import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpMtu

/-! # Both public wake reads at a reached state

`PublicWakeObserved` is the whole observation: the joined deadline, where it
comes from, and what `poll_at` and `poll_delay` answer at every timestamp, each
with the interface it was called on. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip fictionet_layer_udp
open Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState lm R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined lm R MB TM UM B G C O U P Rows Addr
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "UdpMem" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

variable (tcp udp) in

/-- What the two public wake reads answer at a state: the deadline of the
joined layers, its four sources, and both answers at every timestamp. -/
structure PublicWakeObserved (s : ifaceOn! lm R MB) (ss : Socks) : Prop where
  wake : ∃ wake,
    (∀ (control : Control) (joined : Layers), RelatedByRows TcpRows s ss control joined →
      ifaceWake TcpMem UdpMem lm R MB joined = ok wake) ∧
    PublicWakeSelected tcp udp s ss wake ∧
    ∀ timestamp, PublicWakeReads tcp udp s ss timestamp wake

/-- The observation from the two idle facts and the deadlines of the layers. -/
theorem public_wake_observed {s : ifaceOn! lm R MB} {ss : Socks} (ready : PublicWakeReady tcp udp ss)
    (wakes : ∃ lower tcpWake udpWake, Stack.lower_wake lm.mem s.stack = ok lower ∧ tcpHostWake tcp ss = ok tcpWake ∧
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

end StackGlue.Poll

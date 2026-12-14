import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Reads.KeptTo

/-! # Entries that leave the protocol log keep its observers (`TcpLayerTopFrameProto`)

A step that appends entries with no protocol event (`proj (entries sfx) = []`) keeps every group
of log observers that reads only the record's Agreed and protocol log (`protoKept`,
`protoKept_kept`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopFrame

/-- The groups of log observers that read only the Agreed and the protocol log. -/
def protoKept : List Obs :=
  [.owed, .bytesSent, .phase, .syns, .stateFlags, .snd, .rcv, .sentAcks, .ts, .rxProc, .alive,
   .ackAllowance, .probeLatch, .newest, .pathRoom, .invalidAckAt]

/-- Entries with no protocol event keep every group of `protoKept`. -/
theorem protoKept_kept {nm : Nat} {l l' : List (CallsEv Msg)} {inc : Inc Msg}
    {sfx : List (Ev Msg)} (h : proj (entries sfx) = []) :
    ∀ o ∈ protoKept, o.Kept deviceMtu nm l inc l' sfx := by
  have hp : (Inc.appendOwn inc sfx).proto = inc.proto := by
    rw [appendOwn_proto, h, List.append_nil]
  intro o ho
  cases o
  all_goals first
    | exact False.elim ((by decide : _ ∉ protoKept) ho)
    | simp only [Obs.Kept, keptOf, hp]
  case probeLatch => exact id
  case newest => exact fun _ h => h
  case bytesSent => exact fun _ => trivial
  case syns => simp
  case stateFlags => simp
  case snd => simp
  case rcv => simp
  case sentAcks => exact ⟨trivial, fun _ _ _ h => h⟩
  case ts => exact ⟨id, fun state hstate => ⟨state, hstate, rfl, rfl, rfl, rfl⟩⟩
  case rxProc => simp
  case alive => simp
  case pathRoom => exact id
  case invalidAckAt => exact fun _ _ => trivial

end TcpLayerTopFrame

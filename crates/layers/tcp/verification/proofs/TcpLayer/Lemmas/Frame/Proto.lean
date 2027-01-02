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
import TcpLayer.Lemmas.Log.KeepAliveNoSegment

/-! # Entries that leave the protocol log keep its observers (`TcpLayerTopFrameProto`)

A step that appends entries with no protocol event (`proj (entries sfx) = []`) keeps every group
of log observers that reads only the record's Agreed, its protocol log and the segments of its
entry log (`protoKept`, `protoKept_kept`). The closed window's probes also read the expiries of
their timer, which are no protocol event, and are not in the list. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopFrame

/-- The groups of log observers that read only the Agreed, the protocol log and the segments
of the entry log. -/
def protoKept : List Obs :=
  [.owed, .bytesSent, .phase, .syns, .stateFlags, .snd, .rcv, .sentAcks, .ts, .rxProc, .alive,
   .ackAllowance, .newest, .pathRoom, .invalidAckAt]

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
  case newest => exact fun _ h => h
  case bytesSent => exact fun _ => trivial
  case syns => simp
  case stateFlags => simp
  case snd => simp
  case rcv => simp
  case sentAcks => exact ⟨trivial, fun _ _ _ h => h, fun _ h => h⟩
  case ts => exact ⟨id, fun state hstate => ⟨state, hstate, rfl, rfl, rfl, rfl⟩⟩
  case rxProc => simp
  case alive =>
    have none := TcpLayerTopLogKeepAlive.noSegment_of_proj_nil h
    rw [appendOwn_entries]
    exact ⟨TcpLayerTopLogKeepAlive.of_noSegment _
        (TcpLayerTopLogKeepAlive.keepAlivesUnanswered_snoc_noSegment _) _ _ none,
      TcpLayerTopLogKeepAlive.of_noSegment _
        (TcpLayerTopLogKeepAlive.lastKeepAliveTime_snoc_noSegment _) _ _ none, trivial⟩
  case pathRoom => exact id
  case invalidAckAt => exact fun _ _ => trivial

end TcpLayerTopFrame

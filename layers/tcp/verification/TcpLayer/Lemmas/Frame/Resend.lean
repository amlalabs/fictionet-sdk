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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

/-! # The frame for a row that keeps or clears its owed resend (`TcpLayerTopFrameResend`)

A step that writes only `incarnation.resend`, keeping it or setting it to `Resend::No` (the
planner writeback, a denied offer), keeps `RowMatchesInc`: the only field that reads the resend
is `owed_sync`, whose owed `.ackData` arm needs no resend owed, which a cleared or kept resend
still gives. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopFrame

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- A row whose owed resend is kept or cleared to `Resend::No` keeps its match. -/
theorem rowMatchesInc_resend {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (resend : conn.Resend)
    (cleared : resend = row.incarnation.resend ∨ resend = .No) :
    RowMatchesInc deviceMtu lwB lwE l nm { row with incarnation.resend := resend } inc := by
  refine rowMatchesInc_row_step hm [.resend] (fun p away => ?_) ?_
  · cases p <;> first
      | exact absurd (by decide) away
      | simp [Part.Same, TcpLayerUser.connSynTimestampOffer]
  · frame_rest
    case owed_sync =>
      intro four r member
      rcases hm.owed_sync four r member with ack | ⟨rfl, owed, next, una, old, iss⟩ | syn
      · exact Or.inl ack
      · refine Or.inr (Or.inl ⟨rfl, owed, next, una, ?_, iss⟩)
        show resend = .No
        rcases cleared with same | none
        · rw [same]; exact old
        · exact none
      · exact Or.inr (Or.inr syn)

end TcpLayerTopFrame

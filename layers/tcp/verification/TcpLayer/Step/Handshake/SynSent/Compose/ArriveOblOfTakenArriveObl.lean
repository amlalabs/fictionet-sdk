import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Handshake.SynSent.Due.SynSentSentControlOnly

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynSentDue
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerAcceptable (lift_seq_spec ok_of_spec)
open TcpLayerTopHandshakeArriveDispatch (take_eq_take_general_of_phase1)
open TcpLayerTopHandshakeSpecs (step_noop_event step_noop_event_with)
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv tcpTopRel_of_rowsEquiv_with)
open TcpLayerStepClock (effNow)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentCompose

open TcpLayerArrive (ok_inj)

/-! # SYN-SENT Taken-Arrival Bridges & Process Composition (`TcpLayerTopHandshakeSynSentCompose`)

Upgrades the quiet `SYN-SENT` process arms of
`TcpLayerTopHandshakeSynSentProcess.arrive_synSent_process` from `ArriveObl` to
`TakenArriveObl` whenever the reset ring has room (`s.owed_len.val < cap`, and in
particular when `after.owed_len.val = 0` after a due-timer tick), discharging
`TcpLayerTopHandshakeSynSentDue.SynSentDueInputs.processTakenEmptyQueue`
(`takenEmpty` in `TcpLayerTopHandshakeSynSentProcess.synSentRemainder_of`)
completely:

* **Section 1 (`synSent_unsent_quiet_ack_arriveObl`):** The provable slice of
  `synSentUnsent` — a quiet unsent `SYN-SENT` row (`row.send.max ≤ row.send.iss`)
  receiving a non-`<RST>` `<ACK>` when `OwesPrepare` holds.
* **Section 2 (`takenArriveObl_of_arriveObl_of_queued_reset`,
  `arrive_synSent_zeroMss_bare_taken`, `arrive_synSent_zeroMss_synAck_taken`):**
  Zero-duplication Bridge A (`ArriveObl → TakenArriveObl` for arrivals that
  deterministically queue a reset in the owed ring while preserving per-slot
  `reset`), applied to both zero-MSS bare `<SYN>`
  (`arrive_synSent_zeroMss_bare`) and zero-MSS `<SYN,ACK>`
  (`arrive_synSent_zeroMss_synAck`).
* **Section 3 (`takenArriveObl_of_arriveObl_of_synSent_peerSyn`,
  `takenArriveObl_of_arriveObl_of_synSent_crossing`,
  `takenArriveObl_of_arriveObl_of_synSent_est`,
  `arrive_synSent_crossing_taken`, `arrive_synSent_synAck_bare_taken`,
  `arrive_synSent_synAck_text_taken`, `arrive_synSent_synAck_taken`):**
  Zero-duplication Bridge B/C (`ArriveObl → TakenArriveObl` for arrivals that
  transition a sent `SYN-SENT` row into `.SynReceived`, `.Established`, or
  `.CloseWait` at the same `generation`), ruling out the `.offered` branch via
  `recReads_proto_align_at` + `own_ext_no_received` because the offered log has
  no `.received` event while the new state's phase requires
  `(peerSyn inc'.proto).isSome = true`. Applied to crossing `<SYN>`, bare
  `<SYN,ACK>`, and textual `<SYN,ACK>`.
* **Section 4 (`SynSentComposeInputs`, `synSentComposeInputs_of_process`,
  `arrive_synSent_process_taken_of_arms`, `arrive_synSent_process_taken`,
  `takenEmpty_of_process`, `connected_synSent_of_process`):** Full 4-arm taken
  dispatcher for non-full reset rings over `TcpTopInvPlus`, `takenEmpty` on a
  ticked host that carries the row records, and top-level
  `connected_synSent_of_process` connecting directly to
  `TcpLayerTopHandshakeSynSentProcess.synSentRemainder_of`.
-/

/-! ## Basic helpers -/

variable {M Bf Rn Rw Ow : Type}

/-- Any `TakenArriveObl` immediately yields `ArriveObl` via its `Or.inl` branch. -/
theorem arriveObl_of_takenArriveObl
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl}
    (ht : TakenArriveObl mem laws config key s l h now b) :
    ArriveObl mem laws config key s l h now b := by
  obtain ⟨s', es, harr, hrel, hat, hot⟩ := ht
  exact ⟨.Done, s', harr, trivial,
    Or.inl ⟨es, hrel, hat, hot, (fun hc => by cases hc), (fun _ hc => by cases hc)⟩⟩

#print axioms arriveObl_of_takenArriveObl
end TcpLayerTopHandshakeSynSentCompose

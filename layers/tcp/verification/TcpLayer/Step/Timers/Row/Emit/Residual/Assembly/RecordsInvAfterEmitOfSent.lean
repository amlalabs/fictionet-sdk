import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.EmitObsKeptBase
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.RtoFields
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentPostSpec

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Part Fld Obs RowAgree Inc.appendOwn appendOwn_log appendOwn_entries
  appendOwn_proto NonOpenOf hostQuiet_kept)
open TcpLayerTopFrameHost (SlotStep slot_after slot_before
  active_before active_after recordId_eq)
open TcpLayerTopFrameHostRows (ChangedRows nextStart_ne_listen)
open TcpLayerTopRowsInvPlus (RecordsInv RowRecords RowsInvPlus TcpTopInvPlus
  recordsInv_after)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len)
open TcpLayerTopTimersBurstSent (PlanFacts SentCursor sent_cursor sent_retransmit_timer
  sent_retransmit_armed sent_retransmit_armed_of_finite_hold sent_established_fin_frame)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved emitChangedParts rowSendMore emitCallsEvs
  AuxTraceChainOk prepare_row_origin_spec emit_row_exec_spec emit_row_wire_spec)
open TcpLayerTopTimersRowEmitInputs (emit_open_local_addr emit_open_source_sel_of_no_wildcard
  emit_locAddr_of_consistent emit_finAfter_obl emit_isn_non_first_syn emit_isn_seated_at_clock
  reopenOkUntimed_snoc_sent_opened emitAuxNil emitBaseKeptObs emit_obs_kept_base
  sentCore_four_not_tw rowPathCong_after_emit rowSackCong_after_emit
  recordsInv_after_emit)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

section ValidSentAndMinimalResidual

variable {M Bf Rn Rw Ow : Type}

/-- **`RecordsInv` (`RowsInvPlus`) preservation across `Layer.emit`**, automatically discharging
`path_mss_eq`, `congestion.mss` preservation (`SentPost`), `RowPathCong`, `RowSackCong`. -/
theorem recordsInv_after_emit_of_sent
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s' s'' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l evs : List (CallsEv Msg)} {tq : Nat} {at_ : Usize}
    {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {b : output.Built} {now end1 : U64} {tx : Tx} {more : SendMore}
    (H : SlotStep mem laws s' s'' cs cs' l evs tq at_ row row' init inc
      (Inc.appendOwn inc [.entry (.sent tx more)]))
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ evs) (slotRecordId at_ row) row'
      (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hold : RecordsInv laws s' cs)
    (hcore : SentCorePreserved row row')
    (hpost : SentPost (bufLaw laws) row row' b now end1)
    (hmax : row.send.max.val ≤ row'.send.max.val)
    (hrec_new : RowRecovery row inc →
      RowRecovery row' (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hrd_new : RowReads row inc →
      RowReads row' (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hfirst : row'.resend = .First →
      row.resend = .First ∧ row'.send_cold.rxt = row.send_cold.rxt ∧
      row'.congestion.recovery = row.congestion.recovery ∧
      row'.congestion.mss = row.congestion.mss ∧
      row'.send.next = row.send.next ∧ row'.send.max = row.send.max ∧
      tx.seg.isSyn = false ∧ ∀ y, retransmits inc.agreed (proj (entries inc.log)) tx.seg y = false)
    (hretry : TcpLayerPathRetry.RowRetry (runsLaw laws) row (init ++ [inc]) →
      TcpLayerPathRetry.RowRetry (runsLaw laws) row' (init ++ [Inc.appendOwn inc [.entry (.sent tx more)]])) :
    RecordsInv laws s'' cs' :=
  recordsInv_after_emit H matched hold hcore hmax hpost.path_mss_eq
    (by
      change row'.incarnation.congestion.mss = row.incarnation.congestion.mss
      rw [hpost.congestion_eq])
    hrec_new hrd_new
    hfirst hretry

end ValidSentAndMinimalResidual

#print axioms recordsInv_after_emit_of_sent

end TcpLayerTopTimersRowEmitResidual

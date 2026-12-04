import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Data.Arrive.Prep.TcpTopRelClockStepCore
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.SynRecv.Close.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.Close.Rows
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Rows
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Rel.Out

/-! # `RowsInvPlus` over the steps with an explicit record witness

The carried forms of the theorems that keep `RowsInv` under a record witness
the caller can name:

* `close_rowsInvPlus`, `endNext_rowsInvPlus`: the passive SYN-RECEIVED row at
  a `toListen` arrival (`TcpLayerTopHandshakeSynRecvCloseRows.close_rowsInv`,
  `TcpLayerTopHandshakeSynRecvEndNextRows.endNext_rowsInv`).
* `lift_update_same`: one slot rewritten under the same logs
  (`TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records`,
  `rel_of_slot_update_observed_with_records`).
* `lift_update_records`: one slot rewritten, its record's logs grown, the
  other records kept, with the witness named
  (`TcpLayerTopTimersTickFrameRe.rel_of_slot_reincarnate_with_records`,
  `rel_of_slot_reincarnate_with_input_records`).
* `rel_of_slot_update_log_plus`: Frame B
  (`TcpLayerTopTimersTickFrameLog.rel_of_slot_update_log`), with the new row's
  records carried in its `recordsFit`.
* `tick_row_out_calm_with_records_plus`
  (`TcpLayerTopTimersTickRelCalm.tick_row_out_calm_with_records`).
* `tcpTopRel_of_obsEq_with_records_plus`
  (`TcpLayerTopDataGeneralDefs.tcpTopRel_of_obsEq_with_records`).

Each takes the plain theorem's conclusion, the old records (`RecordsInv`) and
the frame facts the plain theorem already takes; a row that keeps a
four-tuple takes its new records from its old ones as one hypothesis
(`hnew`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusSteps

section
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## Frames -/

/-- `recordsInv_step` over a `SlotUpdate`. -/
theorem recordsInv_of_slotUpdate {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    (hold : RecordsInv laws s cs) (hup : TcpLayerTopTimersTickFrame.SlotUpdate mem s s' at_ row')
    (hslot : SlotSome mem s at_ row)
    (cs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (hnew : LastRecords (runsLaw laws) row (cs (slotRecordId at_ row)) →
      LastRecords (runsLaw laws) row' (cs' (slotRecordId at_ row'))) :
    RecordsInv laws s' cs' :=
  recordsInv_step hold hup.count hup.other cs'_other hslot hup.at_row hnew

/-- `recordsInv_step` over a `TickFrame` and the slot's row after it. -/
theorem recordsInv_of_tickFrame {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    (hold : RecordsInv laws s cs) (frame : TcpLayerTopTimersTickRelOut.TickFrame mem s s' at_)
    (hslot : SlotSome mem s at_ row) (slot' : SlotSome mem s' at_ row')
    (cs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (hnew : LastRecords (runsLaw laws) row (cs (slotRecordId at_ row)) →
      LastRecords (runsLaw laws) row' (cs' (slotRecordId at_ row'))) :
    RecordsInv laws s' cs' := by
  obtain ⟨_, _, _, at_row⟩ := slot'
  exact recordsInv_step hold frame.count frame.other cs'_other hslot at_row hnew

/-- The same generation names the same record. -/
theorem recordId_of_generation {at_ : Usize} {row row' : conn.Conn Bf Rn}
    (hgen : row'.generation = row.generation) : slotRecordId at_ row' = slotRecordId at_ row := by
  unfold slotRecordId; rw [hgen]

/-! ## One slot rewritten under the same logs -/

/-- **Carried** `rel_of_slot_update_with_records` and
`rel_of_slot_update_observed_with_records`: the rewritten row keeps its
records against the same logs (`hnew`, the record twin of their `hrmi`). -/
theorem lift_update_same_last {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    (H : TcpTopRel mem laws config key s' l h ∧ RowsInv mem laws config key s' cs l ∧
      NotBeforeInv mem laws s' cs l ∧ DueInv mem laws s' cs l)
    (hrec : RecordsInv laws s cs)
    (hslot : SlotSome mem s at_ row)
    (hup : TcpLayerTopTimersTickFrame.SlotUpdate mem s s' at_ row')
    (hgen : row'.generation = row.generation)
    (hnew : ∀ inc, (cs (slotRecordId at_ row)).getLast? = some inc →
      RowRecords (runsLaw laws) row inc → RowRecords (runsLaw laws) row' inc)
    (kept : ReopenKept row row') :
    TcpTopRel mem laws config key s' l h ∧ RowsInvPlus mem laws config key s' cs l ∧
      NotBeforeInv mem laws s' cs l ∧ DueInv mem laws s' cs l := by
  obtain ⟨rel, rows, notBefore, due⟩ := H
  refine ⟨rel, ⟨rows, recordsInv_of_slotUpdate hrec hup hslot (fun _ _ => rfl) ?_⟩, notBefore, due⟩
  intro old
  rw [recordId_of_generation hgen]
  exact old.of_kept kept hnew

theorem lift_update_same {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    (H : TcpTopRel mem laws config key s' l h ∧ RowsInv mem laws config key s' cs l ∧
      NotBeforeInv mem laws s' cs l ∧ DueInv mem laws s' cs l)
    (hrec : RecordsInv laws s cs)
    (hslot : SlotSome mem s at_ row)
    (hup : TcpLayerTopTimersTickFrame.SlotUpdate mem s s' at_ row')
    (hgen : row'.generation = row.generation)
    (hnew : ∀ inc, RowRecords (runsLaw laws) row inc → RowRecords (runsLaw laws) row' inc)
    (kept : ReopenKept row row') :
    TcpTopRel mem laws config key s' l h ∧ RowsInvPlus mem laws config key s' cs l ∧
      NotBeforeInv mem laws s' cs l ∧ DueInv mem laws s' cs l :=
  lift_update_same_last H hrec hslot hup hgen (fun inc _ => hnew inc) kept

/-! ## One slot rewritten, its record's logs grown -/

/-- **Carried** `rel_of_slot_reincarnate_with_records` and
`rel_of_slot_reincarnate_with_input_records`: the witness `cs'` is named, so
the new row's records against it come from the old ones (`hnew`). -/
theorem lift_update_records {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l' : List (CallsEv Msg)} {h : List LayerEv} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    (H : TcpTopRel mem laws config key s' l' h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l') cs' ∧
      RowsInv mem laws config key s' cs' l' ∧ NotBeforeInv mem laws s' cs' l' ∧
      DueInv mem laws s' cs' l' ∧ ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (hrec : RecordsInv laws s cs)
    (hslot : SlotSome mem s at_ row)
    (hup : TcpLayerTopTimersTickFrame.SlotUpdate mem s s' at_ row')
    (hnew : LastRecords (runsLaw laws) row (cs (slotRecordId at_ row)) →
      LastRecords (runsLaw laws) row' (cs' (slotRecordId at_ row'))) :
    TcpTopRel mem laws config key s' l' h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l') cs' ∧
      RowsInvPlus mem laws config key s' cs' l' ∧ NotBeforeInv mem laws s' cs' l' ∧
      DueInv mem laws s' cs' l' ∧ ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := by
  obtain ⟨rel, reads, rows, notBefore, due, off⟩ := H
  exact ⟨rel, reads, ⟨rows, recordsInv_of_slotUpdate hrec hup hslot off hnew⟩, notBefore, due, off⟩

/-- **Carried Frame B** (`rel_of_slot_update_log`). Call the plain theorem with
`recordsFit := fun cs' => fit cs' ∧ LastRecords (runsLaw laws) row' (cs' (slotRecordId at_ row'))`:
the new row's records against the witness it builds are then part of its
`hnew`. -/
theorem rel_of_slot_update_log_plus {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {es : List (CallsEv Msg)} {at_ : Usize}
    {row row' : conn.Conn Bf Rn} {fit : (Nat → List (Inc Msg)) → Prop}
    (H : TcpTopRel mem laws config key s' (l ++ es) h ∧
      ∃ cs',
        HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
          (toHostLog (l ++ es)) cs' ∧
        RowsInv mem laws config key s' cs' (l ++ es) ∧
        NotBeforeInv mem laws s' cs' (l ++ es) ∧
        DueInv mem laws s' cs' (l ++ es) ∧
        (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
        (fit cs' ∧ LastRecords (runsLaw laws) row' (cs' (slotRecordId at_ row'))))
    (hrec : RecordsInv laws s cs)
    (hslot : SlotSome mem s at_ row)
    (hup : TcpLayerTopTimersTickFrame.SlotUpdate mem s s' at_ row') :
    TcpTopRel mem laws config key s' (l ++ es) h ∧
      ∃ cs',
        HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
          (toHostLog (l ++ es)) cs' ∧
        RowsInvPlus mem laws config key s' cs' (l ++ es) ∧
        NotBeforeInv mem laws s' cs' (l ++ es) ∧
        DueInv mem laws s' cs' (l ++ es) ∧
        (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧ fit cs' := by
  obtain ⟨rel, cs', reads, rows, notBefore, due, off, fitted, last⟩ := H
  exact ⟨rel, cs', reads,
    ⟨rows, recordsInv_of_slotUpdate hrec hup hslot off (fun _ => last)⟩, notBefore, due, off,
    fitted⟩

/-! ## The calm tick -/

/-- **Carried** `tick_row_out_calm_with_records`: the due tick with no host
events keeps the logs; the ticked row keeps its records against them
(`hnew`, for the row the tick leaves in the slot). -/
theorem tick_row_out_calm_with_records_plus {s s' : Tcp M Bf Rn Rw Ow}
    {l : List (CallsEv Msg)} {h : List LayerEv} {at_ : Usize} {row : conn.Conn Bf Rn}
    {now : U64} {closed : Bool} {cs : Nat → List (Inc Msg)}
    (H : TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h at_ row now closed s' ∧
      TcpTopRel mem laws config key s' l h ∧ RowsInv mem laws config key s' cs l ∧
      NotBeforeInv mem laws s' cs l ∧ DueInv mem laws s' cs l)
    (hrec : RecordsInv laws s cs)
    (hslot : SlotSome mem s at_ row)
    (hnew : ∀ row', SlotSome mem s' at_ row' → LastRecords (runsLaw laws) row (cs (slotRecordId at_ row)) →
      LastRecords (runsLaw laws) row' (cs (slotRecordId at_ row'))) :
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h at_ row now closed s' ∧
      TcpTopRel mem laws config key s' l h ∧ RowsInvPlus mem laws config key s' cs l ∧
      NotBeforeInv mem laws s' cs l ∧ DueInv mem laws s' cs l := by
  obtain ⟨out, rel, rows, notBefore, due⟩ := H
  obtain ⟨_, _, _, _, frame, _, row', slot', _⟩ := id out
  exact ⟨out, rel,
    ⟨rows, recordsInv_of_tickFrame hrec frame hslot slot' (fun _ _ => rfl) (hnew row' slot')⟩,
    notBefore, due⟩

/-! ## Row observation -/

/-- **Carried** `tcpTopRel_of_obsEq_with_records`: the observed host has the
same rows. -/
theorem tcpTopRel_of_obsEq_with_records_plus {a b : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {cs : Nat → List (Inc Msg)}
    (hobs : TcpLayerTopDataGeneralDefs.TcpObsEq mem a b) (hrel : TcpTopRel mem laws config key b l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInvPlus mem laws config key b cs l)
    (hNB : NotBeforeInv mem laws b cs l) (hDue : DueInv mem laws b cs l) :
    TcpTopRel mem laws config key a l h ∧ RowsInvPlus mem laws config key a cs l ∧
      NotBeforeInv mem laws a cs l ∧ DueInv mem laws a cs l := by
  obtain ⟨rel, rows, notBefore, due⟩ :=
    TcpLayerTopDataGeneralDefs.tcpTopRel_of_obsEq_with_records hobs hrel hR hRows.1 hNB hDue
  exact ⟨rel, ⟨rows, recordsInv_of_rows hRows.2 hobs.2.1 hobs.2.2⟩, notBefore, due⟩

/-! ## The passive SYN-RECEIVED row at a `toListen` arrival -/

open TcpLayerTopHandshakeSynRecvEndNextDefs TcpLayerTopHandshakeSynRecvCloseDefs in
/-- **Carried** `close_rowsInv`: the slot is CLOSED after the step. -/
theorem close_rowsInvPlus {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {now : U64} {at_ : Usize} {row row2 : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (H : CloseStep mem laws config key s s' cs l now at_ row row2 init inc x m)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInvPlus mem laws config key s cs l)
    (hclk' : ClockInv mem laws config.receive_bytes key s'
      (l ++ [endEv (slotRecordId at_ row) inc.pair x m]))
    (hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [endEv (slotRecordId at_ row) inc.pair x m]))
      (closeCs cs (slotRecordId at_ row) init inc x m)) :
    RowsInvPlus mem laws config key s' (closeCs cs (slotRecordId at_ row) init inc x m)
      (l ++ [endEv (slotRecordId at_ row) inc.pair x m]) :=
  ⟨TcpLayerTopHandshakeSynRecvCloseRows.close_rowsInv H hR hRows.1 hclk' hR',
    recordsInv_gone hRows.2 H.count H.other H.slot H.at_row (by rw [H.closed]; exact id)
      (fun n hn => by unfold closeCs; simp [hn])⟩

open TcpLayerTopHandshakeSynRecvEndNextDefs in
/-- **Carried** `endNext_rowsInv`: the record's next log `d` is the slot's
row's; its records come from the SYN-RECEIVED row's against its last log
(`hnew`). -/
theorem endNext_rowsInvPlus {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {now : U64} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore} {d : Inc Msg}
    (H : EndNextStep mem laws config key s s' cs l now at_ row row' init inc x m d)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInvPlus mem laws config key s cs l)
    (htimed : ∀ nm0 ∈ names (toHostLog (l ++ [endEv (slotRecordId at_ row) inc.pair x m])),
      ∀ inc0 ∈ endCs cs (slotRecordId at_ row) init inc x m d nm0, ended inc0.proto = true →
      ((tcpHostForm config.receive_bytes key).Recoverable
          (l ++ [endEv (slotRecordId at_ row) inc.pair x m])
          ((tcpHostForm config.receive_bytes key).latest
            (l ++ [endEv (slotRecordId at_ row) inc.pair x m])) →
        AckDeadlinesOkCalls (l ++ [endEv (slotRecordId at_ row) inc.pair x m]) nm0
          inc0.agreed inc0.proto ∧
        FinishedAckOkCalls (l ++ [endEv (slotRecordId at_ row) inc.pair x m]) nm0
          inc0.agreed inc0.proto))
    (hnew : LastRecords (runsLaw laws) row (init ++ [inc]) → RowRecords (runsLaw laws) row' d)
    (saved : SavedEst row' (init ++ [endInc inc x m, d])) :
    RowsInvPlus mem laws config key s' (endCs cs (slotRecordId at_ row) init inc x m d)
      (l ++ [endEv (slotRecordId at_ row) inc.pair x m]) := by
  refine ⟨TcpLayerTopHandshakeSynRecvEndNextRows.endNext_rowsInv H hR hRows.1 htimed,
    recordsInv_step hRows.2 H.count H.other (fun n hn => by unfold endCs; simp [hn])
      H.slot H.at_row ?_⟩
  intro old
  rw [H.cs_nm] at old
  rw [recordId_of_generation H.generation]
  have hcs : endCs cs (slotRecordId at_ row) init inc x m d (slotRecordId at_ row) =
      (init ++ [endInc inc x m]) ++ [d] := by
    unfold endCs; simp
  rw [hcs]
  exact LastRecords.snoc (hnew old) (by
    have e : (init ++ [endInc inc x m]) ++ [d] = init ++ [endInc inc x m, d] := by simp
    rw [e]; exact saved)


end

variable {M Bf Rn Rw Ow : Type}

/-- The arrival clock advances without changing any row or the selected
incarnation, under the same witness `cs`. The path record is read from that
witness, as the row match is. -/
theorem clock_step_selected_path
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row : conn.Conn Bf Rn} {position : U64}
    (now : U64) (rel : TcpTopRel mem laws config key s l h) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (oldRows : RowsInvPlus mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (due : DueInv mem laws s cs l)
    (selected : SlotSome mem s at_ row) (tuple : HasFourTuple row.state)
    (inFlight : row.send.una ≤ position ∧ position < row.send.max) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let lClk := l ++ [CallsEv.clockTick t]
    let sClk := TcpLayerStepClock.stepped s now
    ∃ inc,
      TcpTopRel mem laws config key sClk lClk h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog lClk) cs ∧
      RowsInvPlus mem laws config key sClk cs lClk ∧
      NotBeforeInv mem laws sClk cs lClk ∧ DueInv mem laws sClk cs lClk ∧
      ActiveRowInc mem laws sClk cs lClk at_ row inc ∧ TcpLayerTopRowPath.RowPathCong row inc ∧
      row.state ≠ .TimeWait ∧ r.At t [.clockTick t] ∧ OnTime r l [.clockTick t] t t := by
  intro r t lClk sClk
  obtain ⟨clockRel, atTime, onTime, newReads, rows, newNotBefore, newDue⟩ :=
    TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core_with now []
      (by simp [tookBelow]) (by simp [tookAbove]) rfl rfl
      rel reads oldRows.1 notBefore due
  have sameRows : sClk.rows = s.rows := by
    simp only [sClk, TcpLayerStepClock.stepped_eq]
  have selectedClocked : SlotSome mem sClk at_ row := by
    unfold SlotSome
    rw [sameRows]
    exact selected
  obtain ⟨inc, last, rowMatch, _⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows selectedClocked tuple
  have records : RecordsInv laws sClk cs := recordsInv_of_rows_eq oldRows.2 sameRows
  have plus : RowsInvPlus mem laws config key sClk cs lClk := ⟨rows, records⟩
  have active : ActiveRowInc mem laws sClk cs lClk at_ row inc :=
    ⟨selectedClocked, fun closed => by rw [closed] at tuple; exact tuple, last, rowMatch⟩
  have live : row.state ≠ .TimeWait := by
    intro waited
    have lower := inFlight.1
    rw [rowMatch.tw_una_max waited] at lower
    exact (Nat.not_lt_of_ge lower) inFlight.2
  exact ⟨inc, by simpa only [List.append_nil] using clockRel, newReads, plus, newNotBefore,
    newDue, active, plus.path selectedClocked last, live, atTime, onTime⟩

#print axioms recordsInv_of_slotUpdate
#print axioms recordsInv_of_tickFrame
#print axioms lift_update_same
#print axioms lift_update_records
#print axioms rel_of_slot_update_log_plus
#print axioms tick_row_out_calm_with_records_plus
#print axioms tcpTopRel_of_obsEq_with_records_plus
#print axioms close_rowsInvPlus
#print axioms endNext_rowsInvPlus
#print axioms clock_step_selected_path

end TcpLayerTopRowsInvPlusSteps

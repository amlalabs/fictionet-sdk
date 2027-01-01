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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowSackCongAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Changed.Due
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Changed.NotBefore
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Changed.Rows
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Changed.WindowWaits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentPostSpec
import TcpLayer.Lemmas.Timers.Tick.Reads
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopTimersRowEmitResidual: the unconditional post_slot discharge -/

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
open TcpLayerTopFrameHostDue (ChangedNotBefore ChangedDue NoNewAck)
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
  emit_locAddr_of_consistent emit_isn_non_first_syn emit_isn_seated_at_clock
  reopenOkUntimed_snoc_sent_opened emitAuxNil emitBaseKeptObs sentCore_four_not_tw
  rowPathCong_after_emit rowSackCong_after_emit)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section PostSlot

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- Combined `post_slot` discharge (`ChangedRows ∧ ChangedNotBefore ∧ ChangedDue`) across `Layer.emit`. -/
theorem post_slot_after_emit
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize}
    {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    {tx : Tx} {more : SendMore} {end1 : U64}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s' cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s' cs l)
    (hDue : DueInv deviceMtu mem laws s' cs l)
    (hslot : SlotSome mem s' at_ row)
    (hslot'' : SlotSome mem s'' at_ row')
    (hclk : s''.clock = s'.clock)
    (holdClock : EcnHoldClock row s'.clock)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len)
    (hfinOk : TcpLayerSegmentFin.FinOk row s'.built.plan)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row s'.built.plan)
    (hnow : row.now = s'.clock)
    (hsent : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok row')
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row s'.built.plan row' end1)
    (hpost : SentPost (bufLaw laws) row row' s'.built s'.clock end1)
    (hff : PlanFlagFacts row s'.built.plan)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hrm0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hrm' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
      (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hno_rst : tx.seg.header.flags.rst = false)
    (hack_bit : (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8 → tx.seg.header.flags.ack = true)
    (hack_val : tx.seg.header.flags.ack = true → tx.seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val)
    (hmax_bound : row.send.max.val < end1.val →
      end1.val < seq.LIMIT.val ∧ end1.val - row.send.una.val + finRoom row'.send.fin ≤ 1073741826)
    (h_closing_no_queued : row.state = .Closing → row.send.una = row.send.iss →
      row.send.fin ≠ conn.Fin.Queued)
    (htext_acked : 0 < s'.built.plan.text.val →
      row.incarnation.send.iss.val < row.incarnation.send.una.val)
    (h_unacked_rx_le :
      (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8 →
      ∀ idx rx q, idx < inc.proto.length →
        inc.proto[idx]? = some (.received rx) →
        TcpProtoSpec.needsAck inc.agreed (inc.proto.take idx) rx = true →
        TcpProtoSpec.receiveArrival inc.agreed (inc.proto.take idx)
          (TcpProtoSpec.receiveState inc.agreed (inc.proto.take idx)) rx = some q →
        (∀ k t, idx < k → k < inc.proto.length → inc.proto[k]? = some (.sent t) →
          TcpProtoSpec.acksRx inc.agreed (inc.proto.take idx) rx t = false) →
        le32 q.next (UInt32.ofNat row.incarnation.recv.next.val) = true)
    (gate : TcpLayerTopStreamResendGate.ResendGate row s'.clock s'.built.plan) (owes : row.owes = true)
    (answered : RetransmittedOnExpiry (Inc.appendOwn inc [.entry (.sent tx more)]).agreed
      (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) ∨ Rewound row')
    (stamps : StampsBehind row')
    (time : tx.t = s'.clock.val)
    (starts : 0 < s'.built.plan.text.val ∨ (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 →
      row.send.una.val ≤ s'.built.plan.seq.val)
    (past : ∀ e ∈ entries inc.log, e.time ≤ s'.clock.val)
    (went : ∀ at_ : U64, row.send.fin = .Sent at_ → at_.val < row.send.max.val)
    (probe : isWindowProbe inc.agreed (entries inc.log) tx.seg = true ↔
      (s'.built.plan.seq.val < row.send.una.val ∧ s'.built.plan.text = 0#u64 ∧
        (s'.built.plan.flags &&& arrive.FIN) = 0#u8) ∧ TcpEffect.probing row = true) :
    let nm := slotRecordId at_ row
    let evs := emitCallsEvs nm inc.pair s'.clock.val tx more emitAuxNil
    let sfx : List (Ev Msg) := [.entry (.sent tx more)]
    let inc2 := Inc.appendOwn inc sfx
    let cs' := TcpLayerTopTimersTickReads.csAppend cs nm init inc sfx
    ChangedRows mem laws config key cookieKey deviceMtu s'' cs' (l ++ evs) at_ row' inc2 ∧
    ChangedNotBefore deviceMtu mem laws s'' cs' (l ++ evs) at_ row' inc2 ∧
    ChangedDue deviceMtu mem laws s'' cs' (l ++ evs) at_ row' inc2 :=
  have four := hcore.hasFourTuple_iff.mpr ready.live
  have wf := (hRows.slot_wf at_ row hslot).connected ready.live
  have active : ActiveRowInc deviceMtu mem laws s' cs l at_ row inc :=
    ⟨hslot, fun closed => by
      have live : HasFourTuple row.state := ready.live
      rwa [closed] at live, by rw [hcs_nm]; simp, hrm0⟩
  have rows := changedRows_after_emit hRows hslot hslot'' ready hfinOk hspan hnow hsent hcore hcur hpost hff
    hcs_nm hrm0 hrm' hmax_bound h_closing_no_queued htext_acked starts
  ⟨rows,
   changedNotBefore_after_emit hRows hNB hslot hclk ready hnow hsent hcore hcur hpost hcs_nm hrm0 hrm' starts,
   changedDue_after_emit hRows hNB hDue hslot hclk holdClock starts ready hsent hcore hcur hpost hcs_nm hrm0 hrm'
      hno_rst hack_bit hack_val h_unacked_rx_le gate owes answered stamps
      (rows.send_max_le_buf four)
      (windowWaits_after_emit (hDue.window_waits at_ row inc active) hrm0 hrm' wf four (rows.slot_wf.connected four) ready
        hsent hcore hcur hpost hnow time past owes starts went
        (congrArg (·.maximum) (hNB.rtt_min_floor at_ row hslot).2)
        (fun text flags below => (ready.plan_facts.asks (below.trans_le wf.una_le_next) below text
          (and_fin_of_no_syn_fin flags)).1)
        (fun text flags => probe.trans (and_congr_left' ⟨(·.1), fun below => ⟨below, text, and_fin_of_no_syn_fin flags⟩⟩))
        (syn_outstanding ready wf hcore hcur fun syn => (hRows.syn_una_iss_sync at_ row hslot ready.live).1 (.inl syn)))⟩

end PostSlot

#print axioms post_slot_after_emit

end TcpLayerTopTimersRowEmitResidual

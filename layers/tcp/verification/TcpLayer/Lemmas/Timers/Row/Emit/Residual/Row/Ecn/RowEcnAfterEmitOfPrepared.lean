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
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout
import TcpLayer.Lemmas.Timers.Row.Emit.Active.EcnSyncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Active.OurSynsWsAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Active.RetransSyncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Row.Ecn.EcnHoldClockAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentPostSpec
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Tos
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Part Fld Obs RowAgree rowBounds_of_rowsInv rowMatchesInc_frame
  Inc.appendOwn appendOwn_log appendOwn_entries appendOwn_proto NonOpenOf hostQuiet_kept)
open TcpLayerTopFrameHost (SlotStep deviceMtu slot_after slot_before
  active_before active_after recordId_eq)
open TcpLayerTopFrameHostRows (ChangedRows nextStart_ne_listen)
open TcpLayerTopRowsInvPlus (RecordsInv deviceMtu RowRecords deviceMtu RowsInvPlus TcpTopInvPlus
  recordsInv_after)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len)
open TcpLayerTopTimersBurstSent (PlanFacts SentCursor sent_cursor sent_retransmit_timer
  sent_retransmit_armed sent_retransmit_armed_of_finite_hold sent_established_fin_frame)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry)
open TcpLayerTopTimersSendEndpoint (SentEndpointObl)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved emitChangedParts rowSendMore emitCallsEvs
  AuxTraceChainOk prepare_row_origin_spec emit_row_exec_spec emit_row_wire_spec)
open TcpLayerTopTimersRowEmitInputs (emitSendLocal emitSendLocal_held_ok
  emitSendLocal_receiveState_snoc emitSendLocal_window_syn emitSendLocal_window_nonSyn
  write_ports_rst_and_data emit_ports_from_pair emit_open_local_addr emit_ipFields_of_routeFree
  emit_ipFields_of_kept emit_open_source_sel_of_no_wildcard emit_locAddr_of_consistent
  emit_finAfter_obl emit_isn_non_first_syn emit_isn_seated_at_clock emit_sendUrg_of_inactive
  emit_sentObl_nonStream reopenOkUntimed_snoc_sent_opened emitAuxNil emitBaseKeptObs
  emit_obs_kept_base sentCore_four_not_tw rowPathCong_after_emit
  rowSackCong_after_emit recordsInv_after_emit)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section TouchedFields

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

theorem row_ecn_after_emit_of_prepared
   {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {out out' : Slice U8} {tx : Tx} {more : SendMore} {end1 now : U64}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s' cs l) (slot : SlotSome mem s' at_ row)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len)
    (span : TcpLayerSegmentFin.PlanTextSpan row s'.built.plan)
    (finOk : TcpLayerSegmentFin.FinOk row s'.built.plan)
    (flags : PlanFlagFacts row s'.built.plan)
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (write : output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built out = ok (true, out'))
    (sent : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok row')
    (core : SentCorePreserved row row')
    (cursor : SentCursor row s'.built.plan row' end1)
    (post : SentPost (bufLaw laws) row row' s'.built s'.clock end1)
    (encoded : Encodes (rowNet row.ends.network) tx.seg (tcpOcts out'.val))
    (seqEq : tx.seg.header.seq = UInt32.ofNat s'.built.plan.seq.val)
    (textEq : tx.seg.data.length = s'.built.plan.text.val)
    (synBit : tx.seg.header.flags.syn = s'.built.plan.flags.val.testBit 1)
    (finBit : tx.seg.header.flags.fin = s'.built.plan.flags.val.testBit 0)
    (reads : TcpLayerTopRowReads.RowReads deviceMtu row inc)
    (noRst : tx.seg.header.flags.rst = false)
    (wireEct : tx.ect = ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1)))
    {staleOffer : Nat → List (Option Bool)} {handedOff : Bool}
    (trace : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key
      (rowNet row.ends.network) 0 tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened
      staleOffer handedOff (cookie := inc.own.any Ev.isRebuilt))
    (sendOk : SendOk (rowNet row.ends.network) (tcpLocalConfigOf config.receive_bytes deviceMtu key)
      inc.agreed inc.proto tx)
    (extent : end1.val - row.incarnation.send.una.val ≤ 1073741826)
    (bufBound : ∀ at' : U64, row.send.fin = conn.Fin.Sent at' → row.send.una.val ≤ at'.val →
      row.send_buffer.len.val < 2147483648)
    (closing : row.state = .Closing → row.send.una = row.send.iss → row.send.fin ≠ .Queued)
    (finCursor : tx.seg.header.flags.fin = true →
      row.incarnation.send.iss.val < row.incarnation.send.una.val ∨
      (s'.built.plan.text.val = 0 ∧ row.send_buffer.len.val = 0 ∧
        textStart row ≤ row.incarnation.send.max.val))
    (finResent : ∀ at0, row.incarnation.send.fin = conn.Fin.Sent at0 →
      s'.built.plan.flags.val.testBit 0 = true →
      s'.built.plan.seq.val + s'.built.plan.text.val = at0.val) :
    Fld.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ row) row'
      (Inc.appendOwn inc [.entry (.sent tx more)]) .ecn_sync := by
  have four : HasFourTuple row.state := ready.live
  obtain ⟨_, _, _, ackBit⟩ := emit_ports_from_pair mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len out out' tx.seg
    (endsToPair row.ends) ready span ⟨_, (bufLaw laws).as_ref row.send_buffer.storage⟩ rfl
    write encoded
  have flight := ((rows.slot_wf at_ row slot).connected four).send_room
  have finPosition := ((rows.slot_wf at_ row slot).connected four).fin_sent
  have events := trace.events_ok
  have maxFar : row.send.max.val < seq.FAR.val :=
    Nat.lt_trans ready.max_lt (by rewrite [seq.LIMIT_eq, seq.FAR_eq]; decide)
  have newCount : newOctets inc.agreed inc.proto tx.seg =
      s'.built.plan.seq.val + s'.built.plan.text.val - max row.send.max.val s'.built.plan.seq.val := by
    apply TcpLayerTopTimersRowEmitActive.newOctets_of_sentBefore four matched noRst seqEq textEq
    · intro syn
      exact (flags.syn_at_iss (synBit.symm.trans syn)).2.1
    · exact prepared_text_starts_in_stream ready matched trace.1 events span sendOk seqEq textEq synBit noRst (span_of_room flight)
    · intro _
      exact ready.plan_facts.seq_le_max
    · intro positive
      have enough := (span positive).2.1
      have before : row.incarnation.send.una.val ≤ textStart row := by
        unfold textStart conn.Conn.send
        omega
      omega
    · intro _
      have ends := cursor.end_val
      change s'.built.plan.seq.val + s'.built.plan.text.val ≤ row.incarnation.send.una.val + 2147483648
      omega
    · omega
  have beforeFin (at' : U64) (fin : row.send.fin = .Sent at')
      (positive : 0 < s'.built.plan.text.val) :
      s'.built.plan.seq.val + s'.built.plan.text.val < row.send.max.val :=
    prepared_text_before_sent_fin ready matched events span (finPosition at' fin) bufBound fin positive
  have probeZero (positive : 0 < s'.built.plan.text.val)
      (extendsStream : row.send.max.val < s'.built.plan.seq.val + s'.built.plan.text.val) :
      (isProbe inc.agreed inc.proto tx.seg = true ↔ row.send.window.val = 0) := by
    have nonempty : tx.seg.data ≠ [] := by
      intro empty
      rw [empty, List.length_nil] at textEq
      omega
    exact TcpLayerTopTimersRowEmitActive.isProbe_iff_zero_window_of_synAcked four matched
      (prepared_text_has_iss ready positive)
      (prepared_new_text_has_syn_ack rows slot ready matched flags span events finPosition bufBound
        closing positive extendsStream)
      (ready.occupied_not_time_wait (Or.inl positive)) tx.seg nonempty
  have acknowledged (_ : row.send.una.val < row.ecn.reduced_until.val)
      (newText : 0 < newOctets inc.agreed inc.proto tx.seg) :
      ackedStreamOffset inc.agreed inc.proto + (row.ecn.reduced_until.val - row.send.una.val) ≤
        sentNew inc.agreed (entries inc.log) := by
    rw [newCount] at newText
    have positive : 0 < s'.built.plan.text.val := by omega
    have extendsStream : row.send.max.val < s'.built.plan.seq.val + s'.built.plan.text.val := by omega
    have noFin : row.send.fin = .None ∨ row.send.fin = .Queued := by
      cases fin : row.send.fin with
      | None => exact Or.inl rfl
      | Queued => exact Or.inr rfl
      | Sent at' => exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt extendsStream) (beforeFin at' fin positive))
    have synAcked := prepared_new_text_has_syn_ack rows slot ready matched flags span events finPosition bufBound
      closing positive extendsStream
    have allText := ackedPlusFlight_eq_sentNew_of_noFin four matched trace.1 events synAcked
      ready.una_max (by omega) noFin
    obtain ⟨_, _, _, _, _, _, _, _, _, marker, _⟩ := matched.ecn_sync four
    rw [TcpLayerTier1.ecnReductionCeiling_eq_max (synAcked.trans_le ready.una_max)] at marker
    omega
  have newTextSynSent (newText : 0 < newOctets inc.agreed inc.proto tx.seg) :
      row.send.iss.val < row.send.max.val := by
    rw [newCount] at newText
    exact (prepared_new_text_has_syn_ack rows slot ready matched flags span events finPosition bufBound
      closing (by omega) (by omega)).trans_le ready.una_max
  have covered : newOctets inc.agreed inc.proto tx.seg = 0 ∨
      s'.built.plan.seq.val + s'.built.plan.text.val ≤ (TcpLayerTier1.eceDataEnd row'.send).val := by
    rcases Nat.eq_zero_or_pos (newOctets inc.agreed inc.proto tx.seg) with noText | newText
    · exact Or.inl noText
    · rw [newCount] at newText
      exact Or.inr (dataEnd_covers_text_after_emit cursor post (fun at' fin => beforeFin at' fin (by omega)))
  have monotone := eceDataEnd_mono_after_emit cursor post flags finOk ready.iss_next
    (rows.send_max_le_buf at_ row slot four) (fun bit => finCursor (finBit.trans bit))
  obtain ⟨tos, tosRun, tosEq⟩ := prepare_row_tx_tos now hd at_ row rows prep selected slot
  have actualEct : tx.ect = ((tos.val % 4 == 2) || (tos.val % 4 == 1)) := by
    rw [wireEct, tosEq]
  -- once our FIN is sent a segment ends at or before SND.MAX, or is the SYN
  have afterFin : ∀ at0, row.send.fin = conn.Fin.Sent at0 →
      end1.val ≤ max row.send.max.val (row.send.iss.val + 1) := by
    intro at0 fin
    have endVal := cursor.end_val
    by_cases finB : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
    · -- the FIN again, at its own position (`fin_resent_at`), past SND.UNA and below SND.MAX
      have bit0 := planFin_bit0 finB
      obtain ⟨_, bit1, unaSeq, _, _⟩ := finOk bit0
      have atEq := finResent at0 fin bit0
      have noSyn : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false := by
        cases h : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8)
        · rfl
        · rw [planSyn_bit1 h] at bit1; cases bit1
      have unaAt : row.send.una.val ≤ at0.val := by
        change row.incarnation.send.una.val ≤ at0.val; omega
      have issMax : row.send.iss.val < row.send.max.val := by
        rcases finCursor (finBit.trans bit0) with h | ⟨_, _, h⟩
        · have := ready.una_max
          change row.incarnation.send.iss.val < row.incarnation.send.una.val at h
          change row.incarnation.send.una.val ≤ row.incarnation.send.max.val at this
          change row.incarnation.send.iss.val < row.incarnation.send.max.val
          omega
        · unfold textStart at h
          change max row.incarnation.send.una.val (row.incarnation.send.iss.val + 1) ≤
            row.incarnation.send.max.val at h
          change row.incarnation.send.iss.val < row.incarnation.send.max.val
          omega
      have atMax := TcpLayerTopTimersRowEmitResidual.finSent_lt_max matched events four issMax
        ready.una_max fin ((finPosition at0 fin).1 unaAt) (bufBound at0 fin unaAt)
      rw [endVal, noSyn, ite_eq_left finB]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · rw [endVal, ite_eq_right finB]
      by_cases synB : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true
      · obtain ⟨e1, e2, -⟩ := flags.syn_at_iss (planSyn_bit1 synB)
        have v1 := congrArg UScalar.val e1
        have v2 : s'.built.plan.text.val = 0 := by rw [e2]; rfl
        rw [ite_eq_left synB]
        change s'.built.plan.seq.val + s'.built.plan.text.val + 1 + 0 ≤
          max row.incarnation.send.max.val (row.incarnation.send.iss.val + 1)
        omega
      · rw [ite_eq_right synB]
        have seqLe := ready.plan_facts.seq_le_max
        rcases Nat.eq_zero_or_pos s'.built.plan.text.val with noText | positive
        · change s'.built.plan.seq.val + s'.built.plan.text.val + 0 + 0 ≤
            max row.incarnation.send.max.val (row.incarnation.send.iss.val + 1)
          omega
        · have hb := beforeFin at0 fin positive
          change s'.built.plan.seq.val + s'.built.plan.text.val < row.incarnation.send.max.val at hb
          change s'.built.plan.seq.val + s'.built.plan.text.val + 0 + 0 ≤
            max row.incarnation.send.max.val (row.incarnation.send.iss.val + 1)
          omega
  have dataEndLe := eceDataEnd_after_emit_le core cursor post ready.plan_facts.seq_le_max
    flags.syn_at_iss afterFin newCount
  obtain ⟨_, _, _, _, timer, _⟩ := sent_retransmit_timer _ _ _ _ s'.clock row row' s'.built ready.rto_ge sent
  exact TcpLayerTopTimersRowEmitActive.ecn_sync_after_emit four matched core cursor
    (fun ect => prepare_row_tx_ect now hd at_ row rows prep selected slot (wireEct ▸ ect))
    (TcpLayerTopTimersRowEmitActive.ect_clears_cwr _ _ _ _ tosRun actualEct synBit newCount probeZero)
    acknowledged (ecn_setup_agreed_after_write matched ready span flags synBit write encoded)
    (sent_cwr_matches_update post synBit newCount probeZero maxFar)
    post.ecn_ece_eq post.ecn_hold_kept
    (TcpLayerTopTimersRowEmitActive.ecn_boundary_after_send rows slot four flags matched reads.first_syn_ack reads.fin_past_iss
      core cursor synBit ackBit events sendOk.2.1 newCount monotone post.ecn_reduced_eq)
    (fun _ => timer)
    newCount newTextSynSent monotone covered dataEndLe

end TouchedFields
end TcpLayerTopTimersRowEmitResidual

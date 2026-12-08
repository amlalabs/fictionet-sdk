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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs.End
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Burst.Host.PrepareRowPayloadBound
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowSackCongAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentAckStep
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentPostSpec
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Lemmas.Timers.Tick.Reads
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Inv.TopInv.RowClauses.Frame

/-! # TcpLayerTopTimersRowEmitResidual: ChangedRows after the emit -/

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
open TcpLayerTopRowsInvPlus (ReopenKept RecordsInv RowRecords RowsInvPlus TcpTopInvPlus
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
  reopenKept_of_emit rowPathCong_after_emit rowSackCong_after_emit)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

/-! ## Section 3: Unconditional `post_slot` Discharge (`ChangedRows`, `ChangedNotBefore`, `ChangedDue`) -/

section PostSlot

variable {M Bf Rn Rw Ow : Type}

/-- **100% unconditional `ChangedRows` discharge** across `Layer.emit`. -/
theorem changedRows_after_emit
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize}
    {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {tx : Tx} {more : SendMore} {end1 : U64}
    (hRows : RowsInv mem laws config key s' cs l)
    (hslot : SlotSome mem s' at_ row)
    (hslot'' : SlotSome mem s'' at_ row')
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
    (hrm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hrm' : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
      (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hmax_bound : row.send.max.val < end1.val →
      end1.val < seq.LIMIT.val ∧ end1.val - row.send.una.val + finRoom row'.send.fin ≤ 1073741826)
    (h_closing_no_queued : row.state = .Closing → row.send.una = row.send.iss →
      row.send.fin ≠ conn.Fin.Queued) :
    let nm := slotRecordId at_ row
    let evs := emitCallsEvs nm inc.pair s'.clock.val tx more emitAuxNil
    let sfx : List (Ev Msg) := [.entry (.sent tx more)]
    let inc2 := Inc.appendOwn inc sfx
    let cs' := TcpLayerTopTimersTickReads.csAppend cs nm init inc sfx
    ChangedRows mem laws config key s'' cs' (l ++ evs) at_ row' inc2 := by
  intro nm evs sfx inc2 cs'
  have hft : HasFourTuple row.state := ready.live
  have hft' : HasFourTuple row'.state := hcore.hasFourTuple_iff.mpr hft
  have ⟨hnc', hnl'⟩ := hcore.ne_closed_listen hft
  have hnc : row.state ≠ .Closed := fun hc => by rw [hc] at hft; exact hft
  have hwf0 := hRows.slot_wf at_ row hslot
  have w_rb := hwf0.recv_ring
  have w_sb := hwf0.send_ring
  have w_rc := hwf0.recv_storage
  have w_sc := hwf0.send_storage
  have w_er := hwf0.early_rows
  have w_sr := hwf0.sacked_rows
  have w_sack := hwf0.sack_board
  have w_early := hwf0.early_runs
  have w_ackd := hwf0.ack_delay_le
  have w_chal := hwf0.challenge_le
  have w_ka := hwf0.keep_alive_ms_ok
  have w_ut := hwf0.user_timeout_ms_ok
  have w_idl := hwf0.idle_off_iff
  have w_ft0 := hwf0.connected
  obtain ⟨f_iss_cy, f_iss_una, f_una_nxt, f_nxt_max, f_max_lim, f_max_span,
    f_wnd, f_mwnd, f_ssh, f_rsh, f_irs_cy, f_irs_nxt, f_nxt_ed, f_ed_1g, f_ed_sh, f_ed_lim,
    f_rtt_cfg, f_rtt_b, f_rto_lo, f_rto_hi, f_kaf, f_us, f_os, f_lh, f_tx, f_cong,
    f_fin_slot, f_ed_rm, f_ps, inc0, hlast0, _, f_gen⟩ := w_ft0 hft
  have hid : slotRecordId at_ row' = nm := by
    unfold slotRecordId; rw [hcore.generation_eq]; rfl
  have hlast_nm : (cs' (slotRecordId at_ row')).getLast? = some inc2 := by
    rw [hid]
    simp [cs', TcpLayerTopTimersTickReads.csAppend, TcpLayerTopTimersTickReads.extendMany,
      Inc.appendOwn, inc2, List.getLast?_concat]
  have hproto' : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
  have hbit0_of_fin : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
      s'.built.plan.flags.val.testBit 0 = true := by
    intro hfin_b
    have hne0 : (s'.built.plan.flags &&& arrive.FIN) ≠ 0#u8 := by
      intro h0; exact (bne_iff_ne.mp hfin_b) ((syn_fin_fin_eq _).mpr h0)
    have hv : (s'.built.plan.flags &&& arrive.FIN).val ≠ 0 := fun h0 => hne0 (UScalar.eq_of_val_eq h0)
    rw [UScalar.val_and] at hv
    have hf1 : arrive.FIN.val = 2 ^ 0 := arrive.FIN_val
    rw [hf1, Nat.and_two_pow] at hv
    cases hb : s'.built.plan.flags.val.testBit 0 <;> simp [hb] at hv; rfl
  have hbit1_of_syn : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true →
      s'.built.plan.flags.val.testBit 1 = true := by
    intro hsyn_b
    have hne1 : (s'.built.plan.flags &&& arrive.SYN) ≠ 0#u8 := by
      intro h0; exact (bne_iff_ne.mp hsyn_b) ((syn_fin_syn_eq _).mpr h0)
    have hv : (s'.built.plan.flags &&& arrive.SYN).val ≠ 0 := fun h0 => hne1 (UScalar.eq_of_val_eq h0)
    rw [UScalar.val_and] at hv
    have hs2 : arrive.SYN.val = 2 ^ 1 := arrive.SYN_val
    rw [hs2, Nat.and_two_pow] at hv
    cases hb : s'.built.plan.flags.val.testBit 1 <;> simp [hb] at hv; rfl
  have htxt65 : s'.built.plan.text.val ≤ 65535 := by
    by_cases h0 : s'.built.plan.text.val = 0
    · omega
    · obtain ⟨_, htot, hmax, _, _⟩ := build_header_and_len _ _ _ _ row s'.built.plan s'.built
        ready.cold_tx_sound ready.tx_ok ready.built_ok
      have h1 := (hspan (Nat.pos_of_ne_zero h0)).1
      have h2 := (hspan (Nat.pos_of_ne_zero h0)).2.1
      have h3 := row.send_buffer.len.hBounds
      have htv : (UScalar.cast .Usize s'.built.plan.text).val = s'.built.plan.text.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
      omega
  have hlim_val : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hlt64_st : s'.built.plan.seq.val + s'.built.plan.text.val < 2 ^ 64 := by
    have hsq := ready.plan_facts.seq_le_max
    have hml := ready.max_lt
    change row.incarnation.send.max.val < seq.LIMIT.val at hml
    omega
  have hat_mk_val : (UScalar.mk (BitVec.ofNat 64 (s'.built.plan.seq.val + s'.built.plan.text.val)) : U64).val =
      s'.built.plan.seq.val + s'.built.plan.text.val := by
    change (BitVec.ofNat 64 (s'.built.plan.seq.val + s'.built.plan.text.val)).toNat = _
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hlt64_st
  have hts_eq : textStart row' = textStart row := by
    unfold textStart conn.Conn.send; rw [hcore.send_una_eq, hcore.send_iss_eq]
  have hfin_slot' : ∀ at' : U64, row'.send.fin = conn.Fin.Sent at' →
      (row'.send.una.val ≤ at'.val → at'.val = textStart row' + row'.send_buffer.len.val) ∧
      (at'.val < row'.send.una.val → row'.send_buffer.len.val = 0) := by
    intro at' hfs
    by_cases hfin_b : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
    · have hbit0 := hbit0_of_fin hfin_b
      obtain ⟨howed, _, huna_le, hend_ge, hfit⟩ := hfinOk hbit0
      have hfs_eq : row'.send.fin = conn.Fin.Sent (UScalar.mk (BitVec.ofNat 64 (s'.built.plan.seq.val + s'.built.plan.text.val))) := by
        change row'.incarnation.send.fin = _; rw [hpost.fin_eq, hfin_b]; rfl
      obtain rfl := conn.Fin.Sent.inj (hfs_eq.symm.trans hfs)
      dsimp only [conn.Conn.send]
      rw [hts_eq, hcore.send_buffer_eq, hcore.send_una_eq, hat_mk_val]
      refine ⟨fun _ => ?_, fun hlt => by omega⟩
      have hsq : s'.built.plan.seq.val ≤ row.incarnation.send.max.val := ready.plan_facts.seq_le_max
      have hspan_v : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826 :=
        span_of_room f_max_span
      have hiss_una : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := f_iss_una
      have huna_nxt : row.incarnation.send.una.val ≤ row.incarnation.send.next.val := f_una_nxt
      by_cases h0 : s'.built.plan.text.val = 0
      · have hmax0 := hRows.send_max_le_buf at_ row hslot hft
        cases hf0 : row.incarnation.send.fin with
        | None => exact absurd hf0 howed
        | Queued =>
          have hmax0' : row.incarnation.send.max.val ≤ textStart row + row.send_buffer.len.val := by
            change row.incarnation.send.max.val ≤ _ at hmax0
            simpa [conn.Conn.send, hf0] using hmax0
          obtain ⟨hseq_nxt, hnxt_ne⟩ := hff.fin_queued_at_next hbit0 hf0
          have hts_def : textStart row = max row.incarnation.send.una.val (row.incarnation.send.iss.val + 1) := rfl
          by_cases hiss_lt : row.incarnation.send.iss.val < row.incarnation.send.una.val
          · omega
          · have hui : row.incarnation.send.una = row.incarnation.send.iss := UScalar.eq_of_val_eq (by omega)
            have hst_in : row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived ∨
                row.incarnation.state = .FinWait1 ∨ row.incarnation.state = .Closing :=
              (hRows.syn_una_iss_sync at_ row hslot hft).2 hui
            have hbuf0 : row.send_buffer.len.val = 0 := by
              rcases hst_in with hss | hsr | hfw1 | hcl
              · have := (hff.synSent_only hss).2.1; rw [this] at hbit0; cases hbit0
              · have hfw1' : row'.state = .FinWait1 := by
                  change row'.incarnation.state = _; rw [hpost.state_eq, hfin_b]; simp [hsr]
                have := hrm'.syn_unacked_no_text hft' (by dsimp only [conn.Conn.send]; rw [hcore.send_una_eq, hcore.send_iss_eq]; exact hui) hfw1'
                rw [hcore.send_buffer_eq] at this; rw [this]; rfl
              · have hfw1' : row'.state = .FinWait1 := by
                  change row'.incarnation.state = _; rw [hpost.state_eq, hfin_b]; simp [hfw1]
                have := hrm'.syn_unacked_no_text hft' (by dsimp only [conn.Conn.send]; rw [hcore.send_una_eq, hcore.send_iss_eq]; exact hui) hfw1'
                rw [hcore.send_buffer_eq] at this; rw [this]; rfl
              · exact absurd hf0 (h_closing_no_queued hcl hui)
            have hnxt_gt : row.incarnation.send.iss.val < row.incarnation.send.next.val := by
              have hne_v : row.incarnation.send.next.val ≠ row.incarnation.send.iss.val :=
                fun heq => hnxt_ne (UScalar.eq_of_val_eq heq)
              omega
            have hseq_v : s'.built.plan.seq.val = row.incarnation.send.next.val := congrArg UScalar.val hseq_nxt
            omega
        | Sent at0 =>
          by_cases hu0 : row.incarnation.send.una.val ≤ at0.val
          · have hat0 : at0.val = textStart row + row.send_buffer.len.val := (f_fin_slot at0 hf0).1 hu0
            have hfin0 := (hrm0.fin_sent_iff hft).1 at0 hf0
            have hfin' := (hrm'.fin_sent_iff hft').1 _ hfs_eq
            rw [hproto', TcpLayerTopTimersSendRfc.ourFinSeq_snoc_sent, hfin0] at hfin'
            simp only [Option.some_or, Option.some.injEq] at hfin'
            rw [hat_mk_val, h0, Nat.add_zero] at hfin'
            have hmod : s'.built.plan.seq.val % 2 ^ 32 = at0.val % 2 ^ 32 := by
              have := congrArg UInt32.toNat hfin'.symm
              simpa [UInt32.toNat_ofNat'] using this
            have hmax0' : row.incarnation.send.max.val ≤ textStart row + row.send_buffer.len.val + 1 := by
              change row.incarnation.send.max.val ≤ _ at hmax0
              simpa [conn.Conn.send, hf0, hu0] using hmax0
            have hts_ge : row.incarnation.send.una.val ≤ textStart row := Nat.le_max_left _ _
            have hbuf_lt : row.send_buffer.len.val < 2 ^ 32 := by
              have := hrm0.send_buf_bytes hft
              have h1 := w_sb.2.1; have h2 := row.send_buffer.len.hBounds
              -- Actually `at0 - una ≤ max - una ≤ 1073741826`! Wait: `at0 ≤ max`?
              -- Check: `at0 = textStart + buf`, and `fin` was sent at `at0` so `at0 < row.send.max`?
              -- Wait: `at0` could be `textStart + buf`, and `row.send.max` is `≥ at0 + 1`?
              -- Let's check: from `hmax0'` we have `max ≤ at0 + 1`, and from `hrm0.snd_sync` / `f_max_span`:
              -- If `at0 ≤ row.send.max`: then `at0 - una ≤ 1073741826 < 2^32`!
              -- Wait: `hend_ge` says `una + buf ≤ seq ≤ max`, so `buf ≤ max - una ≤ 1073741826`, and `textStart ≤ una + 1`, so `at0 ≤ una + 1 + 1073741826 < una + 2^32`!!
              omega
            have hts_le : textStart row ≤ row.incarnation.send.una.val + 1 := by
              unfold textStart conn.Conn.send; omega
            omega
          · exfalso
            have hge := hff.fin_sent_at_ge hbit0 at0 hf0
            omega
      · have hfit' := hfit (Nat.pos_of_ne_zero h0)
        have hts_def : textStart row = max row.incarnation.send.una.val (row.incarnation.send.iss.val + 1) := rfl
        by_cases hiss_lt : row.incarnation.send.iss.val < row.incarnation.send.una.val
        · omega
        · -- `0 < text` and `una = iss`: impossible because `row'.state = .FinWait1` has `send_buffer.len = 0` (`syn_unacked_no_text`) and `hfit'` gives `una + text ≤ una + 0`!
          have hui : row.incarnation.send.una = row.incarnation.send.iss := UScalar.eq_of_val_eq (by omega)
          have hst_in := (hRows.syn_una_iss_sync at_ row hslot hft).2 hui
          have hbuf0 : row.send_buffer.len.val = 0 := by
            rcases hst_in with hss | hsr | hfw1 | hcl
            · have := (hff.synSent_only hss).2.1; rw [this] at hbit0; cases hbit0
            · have hfw1' : row'.state = .FinWait1 := by
                change row'.incarnation.state = _; rw [hpost.state_eq, hfin_b]; simp [hsr]
              have := hrm'.syn_unacked_no_text hft' (by dsimp only [conn.Conn.send]; rw [hcore.send_una_eq, hcore.send_iss_eq]; exact hui) hfw1'
              rw [hcore.send_buffer_eq] at this; rw [this]; rfl
            · have hfw1' : row'.state = .FinWait1 := by
                change row'.incarnation.state = _; rw [hpost.state_eq, hfin_b]; simp [hfw1]
              have := hrm'.syn_unacked_no_text hft' (by dsimp only [conn.Conn.send]; rw [hcore.send_una_eq, hcore.send_iss_eq]; exact hui) hfw1'
              rw [hcore.send_buffer_eq] at this; rw [this]; rfl
            · -- `Closing` with `una = iss`: `send_buffer.len = 0`? Wait: if `Closing`, `fin` is `Sent at0`, and `hfit'` says `seq + text ≤ una + buf`, wait `0 < text` and `una = iss`!
              -- Even simpler: `Closing` with `una = iss` has `row'.state = .Closing`, and `plan` only sends `0 < text` when `textStart = una`? Wait no, `Closing` already sent FIN (`f_fin_slot`), so `at0 = iss + 1 + buf`, and `fin` is retransmitted only with `seq + text = at0`, contradicting `hfit' : seq + text ≤ una + buf < iss + 1 + buf`!
              cases hf0 : row.incarnation.send.fin with
              | None => exact absurd hf0 howed
              | Queued => exact absurd hf0 (h_closing_no_queued hcl hui)
              | Sent at0 =>
                by_cases hu0 : row.incarnation.send.una.val ≤ at0.val
                · have hat0 := (f_fin_slot at0 hf0).1 hu0
                  have hfin0 := (hrm0.fin_sent_iff hft).1 at0 hf0
                  have hfin' := (hrm'.fin_sent_iff hft').1 _ hfs_eq
                  rw [hproto', TcpLayerTopTimersSendRfc.ourFinSeq_snoc_sent, hfin0] at hfin'
                  simp only [Option.some_or, Option.some.injEq] at hfin'
                  rw [hat_mk_val] at hfin'
                  have hmod : (s'.built.plan.seq.val + s'.built.plan.text.val) % 2 ^ 32 = at0.val % 2 ^ 32 := by
                    have := congrArg UInt32.toNat hfin'.symm
                    simpa [UInt32.toNat_ofNat'] using this
                  have hts_val : textStart row = row.incarnation.send.una.val + 1 := by
                    unfold textStart conn.Conn.send; omega
                  rw [hts_val] at hat0
                  omega
                · exfalso
                  have hge := hff.fin_sent_at_ge hbit0 at0 hf0
                  omega
          omega
    · have hfin_f : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
        Bool.eq_false_iff.mpr hfin_b
      have hfs0 : row.send.fin = conn.Fin.Sent at' := by
        change row'.incarnation.send.fin = _ at hfs
        rw [hpost.fin_eq, hfin_f] at hfs; exact hfs
      dsimp only [conn.Conn.send]
      rw [hts_eq, hcore.send_buffer_eq, hcore.send_una_eq]
      exact f_fin_slot at' hfs0
  have hsend_max_buf' : row'.send.max.val ≤ textStart row' + row'.send_buffer.len.val +
      (match row'.send.fin with | .Sent at' => if row'.send.una.val ≤ at'.val then 1 else 0 | _ => 0) := by
    have hmax0 := hRows.send_max_le_buf at_ row hslot hft
    dsimp only [conn.Conn.send] at hmax0 ⊢
    rw [hcur.max_val, hts_eq, hcore.send_buffer_eq]
    apply Nat.max_le.mpr
    constructor
    · rw [hcur.end_val]
      by_cases hfin_b : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
      · have hbit0 := hbit0_of_fin hfin_b
        obtain ⟨_, hbit1, huna_le, _, _⟩ := hfinOk hbit0
        have hsyn_f : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false := by
          have hs0 : (s'.built.plan.flags &&& arrive.SYN) = 0#u8 := by
            apply UScalar.eq_of_val_eq; rw [UScalar.val_and]
            have hs2 : arrive.SYN.val = 2 ^ 1 := arrive.SYN_val
            rw [hs2, Nat.and_two_pow, hbit1]; rfl
          rw [(syn_fin_syn_eq _).mpr hs0]; decide
        have hfs_eq : row'.incarnation.send.fin = conn.Fin.Sent (UScalar.mk (BitVec.ofNat 64 (s'.built.plan.seq.val + s'.built.plan.text.val))) := by
          rw [hpost.fin_eq, hfin_b]; rfl
        have hat_eq := (hfin_slot' _ hfs_eq).1 (by dsimp only [conn.Conn.send]; rw [hcore.send_una_eq, hat_mk_val]; omega)
        rw [hts_eq, hcore.send_buffer_eq, hat_mk_val] at hat_eq
        rw [hfs_eq, hsyn_f, hfin_b, hcore.send_una_eq]
        simp only [Bool.false_eq_true, ↓reduceIte, hat_mk_val,
          show row.incarnation.send.una.val ≤ s'.built.plan.seq.val + s'.built.plan.text.val by omega]
        omega
      · have hfin_f : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
          Bool.eq_false_iff.mpr hfin_b
        have hfin_kept : row'.incarnation.send.fin = row.incarnation.send.fin := by
          rw [hpost.fin_eq, hfin_f]; rfl
        rw [hfin_f, hfin_kept, hcore.send_una_eq]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        by_cases hsyn_b : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true
        · rw [hsyn_b]; simp only [↓reduceIte]
          obtain ⟨hseq_iss, htxt0, _⟩ := hff.syn_at_iss (hbit1_of_syn hsyn_b)
          have hts_iss : row.incarnation.send.iss.val + 1 ≤ textStart row := Nat.le_max_right _ _
          have h0v : (0#u64 : U64).val = 0 := rfl
          rw [hseq_iss, htxt0, h0v]; omega
        · have hsyn_f : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false :=
            Bool.eq_false_iff.mpr hsyn_b
          rw [hsyn_f]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          by_cases h0 : s'.built.plan.text.val = 0
          · rw [h0, Nat.add_zero]
            exact le_trans ready.plan_facts.seq_le_max hmax0
          · have h2 := (hspan (Nat.pos_of_ne_zero h0)).2.1
            have hts_ge : row.incarnation.send.una.val ≤ textStart row := Nat.le_max_left _ _
            cases row.incarnation.send.fin <;> dsimp only <;> (try split) <;> omega
    · cases hf0 : row.incarnation.send.fin with
      | None | Queued =>
        rw [hf0] at hmax0; simp only at hmax0
        cases hfs' : row'.incarnation.send.fin <;> dsimp only <;> (try split) <;> omega
      | Sent at0 =>
        rw [hf0] at hmax0; simp only at hmax0
        by_cases hfin_b : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
        · have hbit0 := hbit0_of_fin hfin_b
          obtain ⟨_, _, huna_le, _, _⟩ := hfinOk hbit0
          have hfs_eq : row'.incarnation.send.fin = conn.Fin.Sent (UScalar.mk (BitVec.ofNat 64 (s'.built.plan.seq.val + s'.built.plan.text.val))) := by
            rw [hpost.fin_eq, hfin_b]; rfl
          rw [hfs_eq, hcore.send_una_eq]
          simp only [hat_mk_val, show row.incarnation.send.una.val ≤ s'.built.plan.seq.val + s'.built.plan.text.val by omega, ↓reduceIte]
          split at hmax0 <;> omega
        · have hfin_f : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
            Bool.eq_false_iff.mpr hfin_b
          have hfin_kept : row'.incarnation.send.fin = conn.Fin.Sent at0 := by
            rw [hpost.fin_eq, hfin_f]; exact hf0
          rw [hfin_kept, hcore.send_una_eq]; exact hmax0
  -- Receive-edge bounds for `row'` (combining `ack_set` and `ack_clear`).
  have hedge_bounds' :
      row.incarnation.recv.edge.val ≤ row'.incarnation.recv.edge.val ∧
      row'.incarnation.recv.edge.val - row'.incarnation.recv.next.val ≤
        ((bufLaw laws).view row'.recv_buffer.storage).length - row'.recv_buffer.len.val ∧
      row'.incarnation.recv.edge.val - row'.incarnation.recv.next.val ≤ 1073741824 ∧
      row'.incarnation.recv.edge.val - row'.incarnation.recv.next.val ≤
        65535 * 2 ^ row'.incarnation.agreed.receive_shift.val ∧
      row'.incarnation.recv.edge.val < seq.LIMIT.val - 1 := by
    rw [hcore.recv_next_eq, hcore.recv_buffer_eq, hcore.agreed_eq]
    by_cases ha : (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8
    · obtain ⟨_, _, _, _, e1, e2, e3, e4, e5, _⟩ := hpost.ack_set ha
      exact ⟨e1, e2, e3, e4, e5⟩
    · have ha0 : (s'.built.plan.flags &&& arrive.ACK) = 0#u8 := Classical.not_not.mp ha
      obtain ⟨_, _, _, _, he⟩ := hpost.ack_clear ha0
      rw [he]; exact ⟨le_refl _, f_ed_rm, f_ed_1g, f_ed_sh, f_ed_lim⟩
  -- `row'.send.max - row'.send.una + finRoom row'.send.fin ≤ 1073741826` and `row'.send.max < LIMIT`:
  -- the FIN, once on the segment, is `Sent` (room 0); else the FIN state is kept.
  have hmax_span' : row'.incarnation.send.max.val - row'.incarnation.send.una.val +
      finRoom row'.incarnation.send.fin ≤ 1073741826 ∧
      row'.incarnation.send.max.val < seq.LIMIT.val := by
    have hroom : finRoom row'.incarnation.send.fin ≤ finRoom row.incarnation.send.fin := by
      rw [hpost.fin_eq]; split <;> simp [finRoom]
    have hb := hmax_bound
    dsimp only [conn.Conn.send] at hb
    rw [hcur.max_val, hcore.send_una_eq]
    have hml : row.incarnation.send.max.val < seq.LIMIT.val := f_max_lim
    have hsp : row.incarnation.send.max.val - row.incarnation.send.una.val +
      finRoom row.incarnation.send.fin ≤ 1073741826 := f_max_span.1
    by_cases hgt : row.incarnation.send.max.val < end1.val
    · obtain ⟨hlim1, hsp1⟩ := hb hgt
      exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
  -- The emit keeps the queue and SND.UNA, and a FIN it sends sits at or past SND.UNA: the end of
  -- the send sequence space is unchanged.
  have hsendEnd' : sendEnd row' + 3 + isnRoom row' ≤ seq.LIMIT.val := by
    have h0 : sendEnd row + 3 + isnRoom row ≤ seq.LIMIT.val := f_max_span.2
    rw [isnRoom_congr hcore.isn_eq]
    suffices heq : sendEnd row' = sendEnd row by omega
    unfold sendEnd
    rw [hts_eq]
    dsimp only [conn.Conn.send]
    rw [hcore.send_buffer_eq, hpost.fin_eq, hcore.send_una_eq]
    congr 1
    by_cases hfin_b : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
    · have hbit0 := hbit0_of_fin hfin_b
      obtain ⟨_, _, huna_le, _, _⟩ := hfinOk hbit0
      simp only [hfin_b, ↓reduceIte]
      rw [hat_mk_val]
      have hle1 : row.incarnation.send.una.val ≤ s'.built.plan.seq.val + s'.built.plan.text.val := by omega
      simp only [hle1, ↓reduceIte]
      cases hf : row.incarnation.send.fin with
      | None => rfl
      | Queued => rfl
      | Sent at0 =>
        dsimp only
        have hun : row.incarnation.send.una.val ≤ row.incarnation.send.next.val := f_una_nxt
        have hle0 : row.incarnation.send.una.val ≤ at0.val := by
          rcases hff.fin_sent_at_ge hbit0 at0 hf with h | h <;> omega
        simp only [hle0, ↓reduceIte]
    · simp only [hfin_b, Bool.false_eq_true, ite_false, ↓reduceIte]
  refine
    { toRowClauses := (hRows.rows at_ row hslot).frame [.coldMask, .coldTx, .coldRx, .state,
        .reset, .closeReport, .sendFin, .sendUna, .sendIss, .sendMax, .sendLen, .recvFin,
        .recvNext, .recvEdge, .recvLen, .ends, .tsOffset, .receiveShift, .scaling, .earlyLen,
        .offerTimestamps, .activeTsOffer, .stamps]
        (by row_same <;> first | (rw [hcore.recv_buffer_eq]) | (exact hpost.r2_syn_ms_eq) | (exact hpost.next_rtt_config_eq))
        (by
          row_rest
          case coldMaskSound =>
            exact hpost.cold_mask_sound
          case liveNoReset =>
            exact fun _ => hcore.reset_eq.trans (hRows.live_no_reset at_ row hslot hnc)
          case liveNoCloseReport =>
            exact fun _ => by
              rw [hcore.reports_eq]; exact hRows.live_no_close_report at_ row hslot hnc
          case estFinNone =>
            exact fun hest' => by
              obtain ⟨hest, hfeq⟩ := sent_established_fin_frame _ _ _ _ s'.clock row row' s'.built hsent ready.rto_ge hest'
              dsimp only [conn.Conn.send]; rw [hfeq]; exact hRows.est_fin_none at_ row hslot hest
          case estRecvFin =>
            exact fun hest' => by
              obtain ⟨hest, hfeq⟩ := sent_established_fin_frame _ _ _ _ s'.clock row row' s'.built hsent ready.rto_ge hest'
              dsimp only [conn.Conn.recv]; rw [hcore.recv_fin_eq]; exact hRows.est_recv_fin at_ row hslot hest
          case synUnaIssSync =>
            exact fun _ => by
              obtain ⟨h1, h2⟩ := hRows.syn_una_iss_sync at_ row hslot hft
              dsimp only [conn.Conn.send, conn.Conn.state] at h1 h2 ⊢
              rw [hcore.send_una_eq, hcore.send_iss_eq]
              constructor
              · intro hst'
                apply h1
                rcases hcore.state_step with e | ⟨_, e2⟩ | ⟨_, e2⟩ | ⟨_, e2⟩
                · rcases hst' with h | h <;> [exact Or.inl (e.symm.trans h); exact Or.inr (e.symm.trans h)]
                · rcases hst' with h | h <;> (rw [e2] at h; cases h)
                · rcases hst' with h | h <;> (rw [e2] at h; cases h)
                · rcases hst' with h | h <;> (rw [e2] at h; cases h)
              · intro hu
                have hst := h2 hu
                rcases hcore.state_step with e | ⟨_, e2⟩ | ⟨_, e2⟩ | ⟨e1, _⟩
                · rwa [e]
                · exact Or.inr (Or.inr (Or.inl e2))
                · exact Or.inr (Or.inr (Or.inl e2))
                · rcases hst with h | h | h | h <;> (rw [e1] at h; cases h)
          case tsOffsetSync =>
            exact (hRows.ts_offset_sync at_ row hslot).frame (fun _ => hft)
              (fun hmay => hmay.of_eq (congrArg conn.Agreed.stamps hcore.agreed_eq) (fun hs => ⟨by
                  have hs' : row'.incarnation.state = .SynSent := hs
                  show row.incarnation.state = .SynSent
                  rcases hcore.state_step with e | ⟨_, e2⟩ | ⟨_, e2⟩ | ⟨_, e2⟩
                  · rw [e] at hs'; exact hs'
                  all_goals (rw [e2] at hs'; cases hs'),
                hcore.same_untouched .offerTs (by decide)⟩))
              hcore.ends_eq hpost.ts_offset_eq
          case receiveShiftSync =>
            exact fun _ => by
              have hss_iff : row'.incarnation.state = .SynSent ↔ row.incarnation.state = .SynSent := by
                rcases hcore.state_step with e | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
                · rw [e]
                · constructor <;> intro h <;> [rw [e2] at h; rw [e1] at h] <;> cases h
                · constructor <;> intro h <;> [rw [e2] at h; rw [e1] at h] <;> cases h
                · constructor <;> intro h <;> [rw [e2] at h; rw [e1] at h] <;> cases h
              have h0 := hRows.receive_shift_sync at_ row hslot hft
              dsimp only [conn.Conn.agreed, conn.Conn.state] at h0 ⊢
              rw [hcore.agreed_eq]
              cases hsc : row.incarnation.agreed.scaling with
              | On =>
                rw [hsc] at h0
                have hr1 : (match row'.incarnation.state, conn.Scaling.On with | .SynSent, _ => tcpShiftFor config.receive_bytes.val | _, .On => tcpShiftFor config.receive_bytes.val | _, .Off => 0) = tcpShiftFor config.receive_bytes.val := by
                  cases row'.incarnation.state <;> rfl
                have hr2 : (match row.incarnation.state, conn.Scaling.On with | .SynSent, _ => tcpShiftFor config.receive_bytes.val | _, .On => tcpShiftFor config.receive_bytes.val | _, .Off => 0) = tcpShiftFor config.receive_bytes.val := by
                  cases row.incarnation.state <;> rfl
                exact h0.trans (hr2.trans hr1.symm)
              | Off =>
                rw [hsc] at h0
                by_cases h1 : row'.incarnation.state = .SynSent
                · rw [h1]; have h2 := hss_iff.mp h1; rw [h2] at h0; exact h0
                · have h2 : row.incarnation.state ≠ .SynSent := fun h => h1 (hss_iff.mpr h)
                  have hr1 : (match row'.incarnation.state, conn.Scaling.Off with | .SynSent, _ => tcpShiftFor config.receive_bytes.val | _, .On => tcpShiftFor config.receive_bytes.val | _, .Off => 0) = 0 := by
                    cases hs' : row'.incarnation.state <;> first | rfl | exact absurd hs' h1
                  have hr2 : (match row.incarnation.state, conn.Scaling.Off with | .SynSent, _ => tcpShiftFor config.receive_bytes.val | _, .On => tcpShiftFor config.receive_bytes.val | _, .Off => 0) = 0 := by
                    cases hs : row.incarnation.state <;> first | rfl | exact absurd hs h2
                  exact h0.trans (hr2.trans hr1.symm)
          case preSyncClean =>
            refine ⟨fun hc => absurd hc hnc', fun hl => absurd hl hnl', fun hss' => ?_⟩
            have hss : row.incarnation.state = .SynSent := by
              change row'.incarnation.state = .SynSent at hss'
              rcases hcore.state_step with e | ⟨_, e2⟩ | ⟨_, e2⟩ | ⟨_, e2⟩
              · exact e.symm.trans hss'
              · rw [e2] at hss'; cases hss'
              · rw [e2] at hss'; cases hss'
              · rw [e2] at hss'; cases hss'
            obtain ⟨p1, p2, p3, p4, p5⟩ := (hRows.pre_sync_clean at_ row hslot).2.2 hss
            dsimp only [conn.Conn.recv, conn.Conn.send, conn.Conn.agreed] at p1 p3 p4 ⊢
            refine ⟨hcore.recv_fin_eq.trans p1, by rw [hcore.recv_buffer_eq]; exact p2, ?_,
              by rw [hcore.agreed_eq]; exact p4, by rw [hcore.early_eq]; exact p5⟩
            rw [hcur.max_val, hcore.send_iss_eq]
            apply Nat.max_le.mpr
            refine ⟨?_, p3⟩
            rw [hcur.end_val]
            by_cases hsyn_b : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true
            · obtain ⟨hseq_i, htxt0, hfin0⟩ := hff.syn_at_iss (hbit1_of_syn hsyn_b)
              have hfin_f : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false := by
                have hf0 : (s'.built.plan.flags &&& arrive.FIN) = 0#u8 := by
                  apply UScalar.eq_of_val_eq; rw [UScalar.val_and]
                  have hf1 : arrive.FIN.val = 2 ^ 0 := arrive.FIN_val
                  rw [hf1, Nat.and_two_pow, hfin0]; rfl
                rw [(syn_fin_fin_eq _).mpr hf0]; decide
              rw [hsyn_b, hfin_f, hseq_i, htxt0]; simp
            · have hsyn_f : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false :=
                Bool.eq_false_iff.mpr hsyn_b
              by_cases hfin_b : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
              · exfalso
                have hbit0 := hbit0_of_fin hfin_b
                have hbit0_f := (hff.synSent_only hss).2.1
                rw [hbit0_f] at hbit0; cases hbit0
              · have hfin_f : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
                  Bool.eq_false_iff.mpr hfin_b
                have htxt0 : s'.built.plan.text.val = 0 := by rw [(hff.synSent_only hss).1]; rfl
                rw [hsyn_f, hfin_f, htxt0]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                exact le_trans ready.plan_facts.seq_le_max p3
          case sendMaxLeBuf =>
            exact fun _ => hsend_max_buf')
      reopen_no_syn_data := fun y m h =>
        hRows.reopen_no_syn_data nm hrm0.in_names inc (by rw [hcs_nm]; simp) y m h
      listen_start_clean := fun hls => absurd hls (nextStart_ne_listen inc2 hrm'.not_ended)
      all_syns_ws := fun hncr => by
        refine ⟨hrm'.our_syns_ws hncr, ?_⟩
        rw [hproto', TcpLayerTopTimersSendRfc.peerSyns_snoc_sent]
        have hncr0 : crossingSyns inc.proto = false := by
          cases hc : crossingSyns inc.proto with
          | false => rfl
          | true =>
            exfalso
            unfold crossingSyns at hc hncr
            rw [hproto', TcpLayerTopTimersSendRfc.rxs_snoc_sent, TcpLayerTopTimersSendRfc.ourSyns_snoc_sent] at hncr
            simp only [Bool.and_eq_true] at hc
            cases hsyn : tx.seg.isSyn <;> simp [hsyn, hc.1, hc.2] at hncr
        exact (hRows.all_syns_ws nm hrm0.in_names inc (by rw [hcs_nm]; simp) hncr0).2
      slot_wf := by
        refine ⟨by rw [hcore.recv_buffer_eq]; exact w_rb,
          by rw [hcore.send_buffer_eq]; exact w_sb,
          by rw [hcore.recv_buffer_eq]; exact w_rc,
          by rw [hcore.send_buffer_eq]; exact w_sc,
          by rw [hcore.early_eq]; exact w_er,
          by rw [hcore.sacked_eq]; exact w_sr,
          ?_, ?_,
          by dsimp only [conn.Conn.ack_delay_ms]; rw [hcore.settings_eq]; exact w_ackd,
          by dsimp only [conn.Conn.challenge]; rw [hcore.challenge_eq, hcore.settings_eq]; exact w_chal,
          by dsimp only [conn.Conn.keep_alive_ms]; rw [hcore.settings_eq]; exact w_ka,
          by dsimp only [conn.Conn.user_timeout_ms]; rw [hcore.settings_eq]; exact w_ut,
          by rw [hcore.settings_eq]; exact hwf0.keep_alive_intvl_ms_ok,
          by rw [hcore.settings_eq]; exact hwf0.keep_alive_probes_ok,
          by dsimp only [conn.Conn.idle, conn.Conn.keep_alive_ms, conn.Conn.user_timeout_ms]; rw [hcore.idle_eq, hcore.settings_eq]; exact w_idl,
          fun hc => absurd hc hnc',
          fun hl => absurd hl hnl',
          fun _ => ?_⟩
        · -- `SackBoardInv`
          obtain ⟨sb1, sb2, sb3⟩ := w_sack
          refine ⟨by rw [hcore.sacked_eq]; exact sb1, by rw [hcore.sacked_eq]; exact sb2, fun r hr => ?_⟩
          rw [hcore.sacked_eq] at hr
          obtain ⟨r1, r2⟩ := sb3 r hr
          rw [hcore.send_una_eq, hcur.max_val]
          exact ⟨r1, le_trans r2 (Nat.le_max_right _ _)⟩
        · -- `RunsInv` (receive window `edge` only grows!)
          obtain ⟨rn1, rn2, rn3⟩ := w_early
          refine ⟨by rw [hcore.early_eq]; exact rn1, by rw [hcore.early_eq]; exact rn2, fun r hr => ?_⟩
          rw [hcore.early_eq] at hr
          obtain ⟨r1, r2⟩ := rn3 r hr
          dsimp only [conn.Conn.recv] at r1 r2 ⊢
          rw [hcore.recv_next_eq, hcore.recv_buffer_eq]
          have hedge_le := hedge_bounds'.1
          exact ⟨r1, by omega⟩
        · -- `HasFourTuple` 30-tuple
          refine ⟨by (try dsimp only [conn.Conn.send, conn.Conn.recv, conn.Conn.agreed, conn.Conn.rtt, conn.Conn.rtt_config, conn.Conn.keep_alive_from, conn.Conn.retrans, conn.Conn.outstanding_since, conn.Conn.last_heard, conn.Conn.congestion, conn.Conn.cc]); rw [hcore.send_iss_eq]; exact f_iss_cy,
            by (try dsimp only [conn.Conn.send, conn.Conn.recv, conn.Conn.agreed, conn.Conn.rtt, conn.Conn.rtt_config, conn.Conn.keep_alive_from, conn.Conn.retrans, conn.Conn.outstanding_since, conn.Conn.last_heard, conn.Conn.congestion, conn.Conn.cc]); rw [hcore.send_iss_eq, hcore.send_una_eq]; exact f_iss_una,
            by (try dsimp only [conn.Conn.send, conn.Conn.recv, conn.Conn.agreed, conn.Conn.rtt, conn.Conn.rtt_config, conn.Conn.keep_alive_from, conn.Conn.retrans, conn.Conn.outstanding_since, conn.Conn.last_heard, conn.Conn.congestion, conn.Conn.cc]); rw [hcore.send_una_eq, hcur.next_val]; split; exact f_una_nxt; exact le_trans f_una_nxt (Nat.le_max_right _ _),
            by (try dsimp only [conn.Conn.send, conn.Conn.recv, conn.Conn.agreed, conn.Conn.rtt, conn.Conn.rtt_config, conn.Conn.keep_alive_from, conn.Conn.retrans, conn.Conn.outstanding_since, conn.Conn.last_heard, conn.Conn.congestion, conn.Conn.cc]); rw [hcur.next_val, hcur.max_val]; have : row.incarnation.send.next.val ≤ row.incarnation.send.max.val := f_nxt_max; split <;> omega,
            hmax_span'.2, ⟨hmax_span'.1, hsendEnd'⟩,
            by (try dsimp only [conn.Conn.send, conn.Conn.recv, conn.Conn.agreed, conn.Conn.rtt, conn.Conn.rtt_config, conn.Conn.keep_alive_from, conn.Conn.retrans, conn.Conn.outstanding_since, conn.Conn.last_heard, conn.Conn.congestion, conn.Conn.cc]); rw [hcore.send_window_eq]; exact f_wnd,
            by (try dsimp only [conn.Conn.send, conn.Conn.recv, conn.Conn.agreed, conn.Conn.rtt, conn.Conn.rtt_config, conn.Conn.keep_alive_from, conn.Conn.retrans, conn.Conn.outstanding_since, conn.Conn.last_heard, conn.Conn.congestion, conn.Conn.cc]); rw [hcore.send_max_window_eq]; exact f_mwnd,
            by (try dsimp only [conn.Conn.send, conn.Conn.recv, conn.Conn.agreed, conn.Conn.rtt, conn.Conn.rtt_config, conn.Conn.keep_alive_from, conn.Conn.retrans, conn.Conn.outstanding_since, conn.Conn.last_heard, conn.Conn.congestion, conn.Conn.cc]); rw [hcore.agreed_eq]; exact f_ssh,
            by (try dsimp only [conn.Conn.send, conn.Conn.recv, conn.Conn.agreed, conn.Conn.rtt, conn.Conn.rtt_config, conn.Conn.keep_alive_from, conn.Conn.retrans, conn.Conn.outstanding_since, conn.Conn.last_heard, conn.Conn.congestion, conn.Conn.cc]); rw [hcore.agreed_eq]; exact f_rsh,
            by (try dsimp only [conn.Conn.send, conn.Conn.recv, conn.Conn.agreed, conn.Conn.rtt, conn.Conn.rtt_config, conn.Conn.keep_alive_from, conn.Conn.retrans, conn.Conn.outstanding_since, conn.Conn.last_heard, conn.Conn.congestion, conn.Conn.cc]); rw [hcore.recv_irs_eq]; exact f_irs_cy,
            by (try dsimp only [conn.Conn.send, conn.Conn.recv, conn.Conn.agreed, conn.Conn.rtt, conn.Conn.rtt_config, conn.Conn.keep_alive_from, conn.Conn.retrans, conn.Conn.outstanding_since, conn.Conn.last_heard, conn.Conn.congestion, conn.Conn.cc]); rw [hcore.recv_irs_eq, hcore.recv_next_eq]; exact f_irs_nxt,
            by (try dsimp only [conn.Conn.send, conn.Conn.recv, conn.Conn.agreed, conn.Conn.rtt, conn.Conn.rtt_config, conn.Conn.keep_alive_from, conn.Conn.retrans, conn.Conn.outstanding_since, conn.Conn.last_heard, conn.Conn.congestion, conn.Conn.cc]); rw [hcore.recv_next_eq]; exact le_trans f_nxt_ed hedge_bounds'.1,
            hedge_bounds'.2.2.1, hedge_bounds'.2.2.2.1, hedge_bounds'.2.2.2.2,
            by (try dsimp only [conn.Conn.send, conn.Conn.recv, conn.Conn.agreed, conn.Conn.rtt, conn.Conn.rtt_config, conn.Conn.keep_alive_from, conn.Conn.retrans, conn.Conn.outstanding_since, conn.Conn.last_heard, conn.Conn.congestion, conn.Conn.cc]); rw [hcore.rtt_config_eq]; exact f_rtt_cfg,
            by (try dsimp only [conn.Conn.send, conn.Conn.recv, conn.Conn.agreed, conn.Conn.rtt, conn.Conn.rtt_config, conn.Conn.keep_alive_from, conn.Conn.retrans, conn.Conn.outstanding_since, conn.Conn.last_heard, conn.Conn.congestion, conn.Conn.cc]); rw [hcore.rtt_eq]; exact f_rtt_b,
            by (try dsimp only [conn.Conn.send, conn.Conn.recv, conn.Conn.agreed, conn.Conn.rtt, conn.Conn.rtt_config, conn.Conn.keep_alive_from, conn.Conn.retrans, conn.Conn.outstanding_since, conn.Conn.last_heard, conn.Conn.congestion, conn.Conn.cc]); rw [hcore.rtt_eq]; exact f_rto_lo,
            by (try dsimp only [conn.Conn.send, conn.Conn.recv, conn.Conn.agreed, conn.Conn.rtt, conn.Conn.rtt_config, conn.Conn.keep_alive_from, conn.Conn.retrans, conn.Conn.outstanding_since, conn.Conn.last_heard, conn.Conn.congestion, conn.Conn.cc]); rw [hcore.rtt_eq]; exact f_rto_hi,
            ?_, ?_, ?_,
            by (try dsimp only [conn.Conn.send, conn.Conn.recv, conn.Conn.agreed, conn.Conn.rtt, conn.Conn.rtt_config, conn.Conn.keep_alive_from, conn.Conn.retrans, conn.Conn.outstanding_since, conn.Conn.last_heard, conn.Conn.congestion, conn.Conn.cc]); rw [hcore.last_heard_eq, hcore.now_eq]; exact f_lh,
            by refine ⟨?_, ?_⟩
               · dsimp only [conn.Conn.ends, conn.Conn.tx_base_sum]; rw [hcore.ends_eq, hcore.tx_base_sum_eq]; exact f_tx.1
               · dsimp only [conn.Conn.ends, conn.Conn.tx_max_len]; rw [hcore.ends_eq, hcore.tx_max_len_eq]; exact f_tx.2,
            by (try dsimp only [conn.Conn.send, conn.Conn.recv, conn.Conn.agreed, conn.Conn.rtt, conn.Conn.rtt_config, conn.Conn.keep_alive_from, conn.Conn.retrans, conn.Conn.outstanding_since, conn.Conn.last_heard, conn.Conn.congestion, conn.Conn.cc]); rw [hpost.congestion_eq, hpost.cc_eq]; exact f_cong,
            hfin_slot',
            hedge_bounds'.2.1,
            by (try dsimp only [conn.Conn.send, conn.Conn.recv, conn.Conn.agreed, conn.Conn.rtt, conn.Conn.rtt_config, conn.Conn.keep_alive_from, conn.Conn.retrans, conn.Conn.outstanding_since, conn.Conn.last_heard, conn.Conn.congestion, conn.Conn.cc]); rw [hcore.now_eq, hnow]; exact hpost.probe_since_ok (by rw [← hnow]; exact f_ps),
            inc2, hlast_nm, by rw [hid]; exact hrm', by rw [hcore.generation_eq]; exact f_gen⟩
          · -- `keep_alive_from ≤ now`
            try dsimp only [conn.Conn.send, conn.Conn.recv, conn.Conn.agreed, conn.Conn.rtt, conn.Conn.rtt_config, conn.Conn.keep_alive_from, conn.Conn.retrans, conn.Conn.outstanding_since, conn.Conn.last_heard, conn.Conn.congestion, conn.Conn.cc]
            rw [hcore.now_eq]
            cases hi : row.incarnation.idle
            · rw [(hpost.idle_off hi).2.2.2.2.2.1]; exact f_kaf
            · rcases (hpost.idle_on hi).2.2.2.1 with h1 | h2
              · rw [h1]; exact f_kaf
              · rw [h2, hnow]
          · -- `una_since ≤ now`
            try dsimp only [conn.Conn.send, conn.Conn.recv, conn.Conn.agreed, conn.Conn.rtt, conn.Conn.rtt_config, conn.Conn.keep_alive_from, conn.Conn.retrans, conn.Conn.outstanding_since, conn.Conn.last_heard, conn.Conn.congestion, conn.Conn.cc]
            rw [hcore.now_eq, hnow]; exact hpost.una_since_le (by rw [← hnow]; exact f_us)
          · -- `outstanding_since ≤ now`
            try dsimp only [conn.Conn.send, conn.Conn.recv, conn.Conn.agreed, conn.Conn.rtt, conn.Conn.rtt_config, conn.Conn.keep_alive_from, conn.Conn.retrans, conn.Conn.outstanding_since, conn.Conn.last_heard, conn.Conn.congestion, conn.Conn.cc]
            rw [hcore.now_eq]
            cases hi : row.incarnation.idle
            · rw [(hpost.idle_off hi).2.2.2.2.2.2]; exact f_os
            · rcases (hpost.idle_on hi).2.2.2.2.1 with h1 | h2
              · rw [h1]; exact f_os
              · rw [h2, hnow]
      closed_inc_ended := fun hnot_own => by
        exfalso
        exact hnot_own ⟨at_, row', hslot'', hnc', rfl, by rw [hid]; exact hrm'⟩
      reopen_saved_sync := fun _ hftw' => by
        have hact0 : ActiveRowInc mem laws s' cs l at_ row inc :=
          ⟨hslot, hnc, by rw [hcs_nm]; simp, hrm0⟩
        have hsr' : row'.state = .SynReceived := by
          by_cases hfin_b : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
          · rw [hpost.reopen_eq, hfin_b] at hftw'
            simp only [↓reduceIte] at hftw'
            cases hst0 : row.incarnation.state <;> simp only [hst0] at hftw'
            case SynReceived =>
              split at hftw' <;> simp_all
            all_goals
              have hsr0 := (hRows.reopen_saved_sync at_ row inc hact0 hftw').1
              change row.incarnation.state = .SynReceived at hsr0
              rw [hst0] at hsr0; cases hsr0
          · have hfin_f : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
              Bool.eq_false_iff.mpr hfin_b
            have hre_eq : row'.reopen = row.reopen := by rw [hpost.reopen_eq, hfin_f]; rfl
            have hst_eq : row'.state = row.state := by change row'.incarnation.state = _; rw [hpost.state_eq, hfin_f]; rfl
            rw [hre_eq] at hftw'
            rw [hst_eq]
            exact (hRows.reopen_saved_sync at_ row inc hact0 hftw').1
        have hsr0 : row.state = .SynReceived := by
          change row'.incarnation.state = .SynReceived at hsr'
          change row.incarnation.state = .SynReceived
          rcases hcore.state_step with e | ⟨_, e2⟩ | ⟨_, e2⟩ | ⟨_, e2⟩
          · exact e.symm.trans hsr'
          · rw [e2] at hsr'; cases hsr'
          · rw [e2] at hsr'; cases hsr'
          · rw [e2] at hsr'; cases hsr'
        have hfin_f : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false := by
          cases hf : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8)
          · rfl
          · have := hpost.state_eq; rw [hf] at this; simp only [↓reduceIte, show row.incarnation.state = .SynReceived from hsr0] at this
            change row'.incarnation.state = .SynReceived at hsr'; rw [this] at hsr'; cases hsr'
        have hre_eq : row'.reopen = row.reopen := by rw [hpost.reopen_eq, hfin_f]; rfl
        have hftw0 : row.reopen.from_tw = true := hre_eq ▸ hftw'
        obtain ⟨_, hst_reop, saved, pre, prev, hsaved, hcs_split, hbody, hbodySeat⟩ :=
          hRows.reopen_saved_sync at_ row inc hact0 hftw0
        have hinit_eq : init = pre ++ [prev] := by
          have h1 : init ++ [inc] = (pre ++ [prev]) ++ [inc] := by
            simpa [List.append_assoc] using hcs_nm.symm.trans hcs_split
          exact List.append_inj_left' h1 rfl
        have hseat' : TcpLayerTopInv.ReopenSeatIss row' := by
          unfold TcpLayerTopInv.ReopenSeatIss at hbodySeat ⊢
          rcases hbodySeat with ⟨hdue, hmx⟩ | hlt
          · exact (ready.syn_seated ⟨hdue, Or.inr hsr0, hmx⟩).elim
          · refine Or.inr ?_
            rw [show row'.send.iss = row.send.iss from hcore.send_iss_eq,
              show row'.reopen.prev_max = row.reopen.prev_max by rw [hre_eq]]
            exact hlt
        refine ⟨hsr', hst_reop, saved, pre, prev, hre_eq.symm ▸ hsaved, ?_, ?_, hseat'⟩
        · rw [hid]
          simp [cs', TcpLayerTopTimersTickReads.csAppend, TcpLayerTopTimersTickReads.extendMany,
            Inc.appendOwn, inc2, hinit_eq, List.append_assoc]
        · dsimp only [TcpLayerTopTimersTickSlot.ReopenBody, conn.Conn.ends, inc2] at hbody ⊢
          have hlc : ∀ {α : Type} (f : UserCall → Option α),
              lastCall (entries inc.log ++ [.sent tx more]) f = lastCall (entries inc.log) f :=
            fun f => TcpLayerTopHandshakeSynRecvRstObsEnd.lastCall_snoc_sent (entries inc.log) tx more f
          have hset : ∀ defaults,
              Settings.read defaults (entries inc.log ++ [.sent tx more]) = Settings.read defaults (entries inc.log) :=
            fun d => by simp only [Settings.read, hlc]
          have hent_inc2 : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log =
              entries inc.log ++ [.sent tx more] := by
            rw [appendOwn_entries]; rfl
          rw [hre_eq, hcore.settings_eq, hcore.ends_eq, hcore.recv_buffer_eq, hcore.now_eq,
            TcpLayerTopFrame.appendOwn_pair, hent_inc2]
          simp only [nagleOn, settingsNow, cubicOn, r2Now, userTimeoutNow, keepAliveNow,
            reportsOn, diffservNow, ttlNow, hlc, hset] at hbody ⊢
          exact hbody }

end PostSlot

#print axioms changedRows_after_emit

end TcpLayerTopTimersRowEmitResidual

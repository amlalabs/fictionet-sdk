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
import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsOpening
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Fields.GenMonoProc
import TcpLayer.Lemmas.Data.General.Go.Reads
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.ProcRow.CrossingNative
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.ProcRow.CrossingNativeFlight
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Compose.SelectedCrossingAwaitedReads
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Row
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Step
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.SynAckOfferedRowFacts
import TcpLayer.Lemmas.Handshake.SynSent.Est.ProcRow.OfferWindowRoom
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Inv.TopInv.RowClauses.Frame
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopDataGeneralProcRow
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopHandshakeConnOps (fromU64U16_val fromU64U32_val)
open TcpLayerTopHandshakeSynSentCrossingRow (CrossingEcnSetup)
open TcpLayerTopHandshakeSynSentCrossingStep (crossingInc)
open TcpLayerTopHandshakeSynSentEstFacts (agreeWs)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentCrossingProcRow

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## The per-slot clauses -/

variable {M Bf Rn Rw Ow : Type}

/-- `ProcRowOk` of the SYN-RECEIVED row `after` that a crossing `<SYN>` (no
ACK, no RST, a positive send MSS) leaves on the SYN-SENT row `row` of slot
`at_` whose SYN was sent (the run of `arrive_syn_sent` on the row at the
arrival's clock), for the record after it read under any `a'` and the call
log with the arrival, given the new row's match (`hmatch'`). The clauses come
from the relation before the arrival at that slot and the native run. -/
theorem crossing_procRowOk {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row after : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {clock : U64} {a' : Agreed} {x : Rx} {m : RecvMore}
    {mss : Option U16} {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {bytes : Slice U8} {v : U64}
    -- the relation before the arrival, at the SYN-SENT row's slot
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row) (hcs : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hst : row.state = .SynSent) (hsent : row.send.iss.val < row.send.max.val)
    (hclock : row.now.val ≤ clock.val) (hclk : s.clock.val ≤ s'.clock.val)
    -- the native crossing branch on the row at the arrival's clock
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock, owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64)
    (harr : arrive.Conn.arrive_syn_sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock } mss ws sack seg bytes
      row.agreed.receive_shift = ok (.None, after))
    -- the new row's match
    (hholdRow : row.ecn.timer_hold = false) (hhold : after.ecn.timer_hold = false)
    (hmatch' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ [TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m])
      (slotRecordId at_ row) after (crossingInc inc a' x m))
    (hopen_a : row.incarnation.opened = .Active) :
    ProcRowOk mem laws (config.places (slotRecordId at_ row)) (TcpLayerTopStart.placesOf laws row) key cookieKey deviceMtu s'
      (l ++ [TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m])
      at_ after (crossingInc inc a' x m) := by
  ------------------------------------------------------------------
  -- The SYN-SENT row before the arrival.
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hact : ActiveRowInc deviceMtu mem laws s cs l at_ row inc :=
    ⟨hslot, (by rw [hst]; intro h; cases h), (by rw [hcs]; simp), hm⟩
  have o_rwf := (hRows.slot_wf at_ row hslot).recv_ring
  have o_swf := (hRows.slot_wf at_ row hslot).send_ring
  have o_rcap := (hRows.slot_wf at_ row hslot).recv_storage
  have o_scap := (hRows.slot_wf at_ row hslot).send_storage
  have o_sack := (hRows.slot_wf at_ row hslot).sack_board
  have o_ad := (hRows.slot_wf at_ row hslot).ack_delay_le
  have o_ch := (hRows.slot_wf at_ row hslot).challenge_le
  have o_kam := (hRows.slot_wf at_ row hslot).keep_alive_ms_ok
  have o_utm := (hRows.slot_wf at_ row hslot).user_timeout_ms_ok
  have o_iff := (hRows.slot_wf at_ row hslot).idle_off_iff
  have o_four := (hRows.slot_wf at_ row hslot).connected
  obtain ⟨o_cyc, o_iu, o_un, o_nm, o_lim, o_mu, -, -, -, o_rs14, -, -, -, -, -, -, o_valid, o_bnd,
    o_rlo, o_rhi, o_kaf, o_us, o_os, o_lh, o_tx, -, o_fin, -, o_ps, o_inc⟩ := o_four hft
  obtain ⟨-, -, -, o_gen⟩ := o_inc
  obtain ⟨-, -, o_max1, o_rsv, o_elen⟩ := (hRows.pre_sync_clean at_ row hslot).2.2 hst
  have huna0 : row.send.una = row.send.iss :=
    (hRows.syn_una_iss_sync at_ row hslot hft).1 (Or.inl hst)
  ------------------------------------------------------------------
  -- The native run.
  obtain ⟨after', harr', f_st, f_gen, f_ends, -, f_now, f_owes, f_ackowed, f_reset, f_reports,
    f_iss, f_una, f_max, f_fin, f_next, f_win, f_mwin, -, -, f_irs, f_rnext, f_edge, -, -,
    f_tr, f_tp, f_ttw, f_ta, f_ss, f_rs, f_rbuf, f_early⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_facts _ _ _ _
      { row with now := clock } mss ws sack seg bytes row.agreed.receive_shift v noAck noRst
      synSet room positive o_rs14
      (TcpLayerTopHandshakeSynSentCrossingRow.crossing_reads_window _ _ _ _
        noAck noRst synSet room positive o_rs14 harr)
  rw [harr] at harr'
  have he := (Prod.mk.inj (TcpLayerArrive.ok_inj harr')).2
  subst after'
  obtain ⟨n_sound, n_sacked, n_sbuf, n_settings, n_ch, n_rtt, n_cfg, n_retrans, n_os, n_tso,
    n_txb, n_txm, n_reopen, n_twf, n_idle, n_isn, n_rsh, n_scal, n_mss, n_rec, n_off, n_on, -⟩ :=
    crossing_native _ _ _ _ row clock mss ws sack seg bytes row.agreed.receive_shift v noAck noRst
      synSet room positive o_rs14 hst huna0 after harr
  have hA_st : after.state = .SynReceived := f_st
  have stampsN := (TcpLayerTopHandshakeSynSentCrossingCompose.crossing_more_native _ _ _ _ row clock
    mss ws sack seg bytes row.agreed.receive_shift v noAck noRst synSet room positive o_rs14 hst
    after harr).2.2.2.1
  have hA_gen : after.generation = row.generation := f_gen
  have hA_ends : after.ends = row.ends := f_ends
  have hA_now : after.now = clock := f_now
  have hA_owes : after.owes = true := f_owes
  have hA_ack : after.ack_owed = true := f_ackowed
  have hA_reset : after.reset = row.reset := f_reset
  have hA_rep : after.reports = row.reports := f_reports
  have hA_iss : after.send.iss = row.send.iss := f_iss
  have hA_una : after.send.una = row.send.una := f_una
  have hA_max : after.send.max = row.send.max := f_max
  have hA_fin : after.send.fin = row.send.fin := f_fin
  have hA_next : after.send.next = row.send.iss := f_next
  have hA_win : after.send.window.val = seg.window.val := f_win
  have hA_mwin : after.send.max_window.val = seg.window.val := f_mwin
  have hA_irs : after.recv.irs.val = seq.CYCLE.val + seg.seq.val := f_irs
  have hA_rnext : after.recv.next.val = seq.CYCLE.val + seg.seq.val + 1 := f_rnext
  have hA_tr : after.timers.retransmit = row.timers.retransmit := f_tr
  have hA_tp : after.timers.persist = row.timers.persist := f_tp
  have hA_ttw : after.timers.time_wait = row.timers.time_wait := f_ttw
  have hA_ta : after.timers.ack = row.timers.ack := f_ta
  have hA_ss : after.agreed.send_shift.val ≤ 14 := f_ss
  have hA_rs : after.agreed.receive_shift.val ≤ 14 := f_rs
  have hA_rbuf : after.recv_buffer = row.recv_buffer := f_rbuf
  have hA_early : after.early = row.early := f_early
  have hA_kam : after.keep_alive_ms = row.keep_alive_ms := by
    show after.settings.keep_alive_ms = _; rw [n_settings]
  have hA_utm : after.user_timeout_ms = row.user_timeout_ms := by
    show after.settings.user_timeout_ms = _; rw [n_settings]
  have hid : slotRecordId at_ after = slotRecordId at_ row := by
    unfold slotRecordId; rw [hA_gen]
  have hmatchA : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ [TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m])
      (slotRecordId at_ after) after (crossingInc inc a' x m) := by
    rw [hid]; exact hmatch'
  ------------------------------------------------------------------
  -- Numbers.
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hseqb : seg.seq.val < 4294967296 := by have := seg.seq.hBounds; simpa using this
  have hwin16 : seg.window.val < 65536 := by have := seg.window.hBounds; simpa using this
  have hv_iss : after.send.iss.val = row.send.iss.val := by rw [hA_iss]
  have hv_una : after.send.una.val = row.send.una.val := by rw [hA_una]
  have hv_max : after.send.max.val = row.send.max.val := by rw [hA_max]
  have hv_next : after.send.next.val = row.send.iss.val := by rw [hA_next]
  have limit : after.recv.next.val + 65535 ≤ U64.max := by
    rw [hA_rnext, hcyc]
    have maxLarge : 8590000128 ≤ U64.max := by scalar_tac
    omega
  obtain ⟨edgeLow, edgeWidth, edgeRoom⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.crossing_window_bounds (bufLaw laws)
      { row with now := clock } after.recv.next after.recv.edge
      ((hRows.slot_wf at_ row hslot).recv_wf (LetGo.not_of_state hst)) limit f_edge
  have hv_ui : row.send.una.val = row.send.iss.val := by rw [huna0]
  have hv_now : after.now.val = clock.val := by rw [hA_now]
  have huna_A : after.send.una = after.send.iss := by rw [hA_una, hA_iss, huna0]
  have hlt : after.send.una.val < after.send.max.val := by omega
  have hlt' : after.send.iss.val < after.send.max.val := by omega
  ------------------------------------------------------------------
  -- The send flight, the congestion state and the buffers.
  have htx : TxChecksumAndMtuOk after := by
    unfold TxChecksumAndMtuOk
    rw [hA_ends, n_txb, n_txm]
    exact o_tx
  have hcwf : CongestionWf after.congestion after.cc.cubic := by
    unfold CongestionWf
    rw [n_rec]
    exact ⟨by omega, o_cyc, by omega⟩
  have hfinA : ∀ at' : U64, after.send.fin = conn.Fin.Sent at' →
      (after.send.una.val ≤ at'.val → at'.val = textStart after + after.send_buffer.len.val) ∧
      (at'.val < after.send.una.val → after.send_buffer.len.val = 0) := by
    intro at' h
    rw [hA_fin] at h
    have ht : textStart after = textStart row := by
      unfold textStart; rw [hA_una, hA_iss]
    rw [ht, hA_una, n_sbuf]
    exact o_fin at' h
  have hps : after.retrans.probe_since = seq.FAR ∨
      after.retrans.probe_since.val ≤ after.now.val := by
    rw [n_retrans]
    rcases o_ps with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  have hsackA : TcpLayerSackInv.SackBoardInv (runsLaw laws) after := by
    unfold TcpLayerSackInv.SackBoardInv
    rw [n_sacked, show after.incarnation.send.una = row.incarnation.send.una from hA_una,
      show after.incarnation.send.max = row.incarnation.send.max from hA_max]
    exact o_sack
  have hrunsA : TcpLayerSackInv.RunsInv (runsLaw laws) after.early after.recv.next.val
      (min after.recv.edge.val
        (after.recv.next.val +
          (after.recv_buffer.size.val - after.recv_buffer.len.val))) := by
    have h0 : after.early.len = 0#usize := by rw [hA_early]; exact o_elen
    refine ⟨by rw [h0]; exact Nat.zero_le _, ?_, ?_⟩
    · rw [h0]; simp [TcpLayerSackInv.boardOf, TcpProtoSpec.SackRecovery.Apart]
    · intro y hy; rw [h0] at hy; simp [TcpLayerSackInv.boardOf] at hy
  ------------------------------------------------------------------
  -- The idle timers (`heard`).
  obtain ⟨d_min, -, d_off, -⟩ := hNB.idle_deadlines_exact at_ row hslot
  have hidle : (after.keep_alive_from.val ≤ after.now.val ∧ after.last_heard.val ≤ after.now.val) ∧
      (after.user_timeout_at ≠ seq.FAR →
        after.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple after.state ∧
        (TcpEffect.undelivered after = true ∨
          (after.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ after.probes_unanswered.val))) ∧
      (after.timers.idle ≠ seq.FAR →
        IdleEligibleOrUserTimeoutActive after ∧
        ∃ t_arm, t_arm ≤ after.now.val ∧ t_arm < after.timers.idle.val) ∧
      (after.timers.idle.val = min after.keep_alive_at.val after.user_timeout_at.val ∧
        (after.keep_alive_ms = seq.FAR → after.keep_alive_owed = conn.KeepAlive.No) ∧
        (after.idle = conn.Idle.Off →
          after.keep_alive_at = seq.FAR ∧ after.user_timeout_at = seq.FAR ∧
          after.keep_alive_owed = conn.KeepAlive.No) ∧
        (after.idle = conn.Idle.On →
          after.keep_alive_at.val = keepAliveDeadline after ∧
          after.user_timeout_at.val = userTimeoutDeadline after) ∧
        KaOwedDue after) ∧
      after.timers.wake.val = min after.timers.retransmit.val
        (min after.timers.ack.val
          (min after.timers.time_wait.val (min after.timers.persist.val after.timers.idle.val))) := by
    cases hidr : row.idle with
    | Off =>
      obtain ⟨e_ka, e_ut, e_idle, e_wake, e_kao, e_kaf, e_lh⟩ := n_off hidr
      obtain ⟨f_ka, f_ut, f_kao⟩ := d_off hidr
      have ka' : after.keep_alive_at = seq.FAR := e_ka.trans f_ka
      have ut' : after.user_timeout_at = seq.FAR := e_ut.trans f_ut
      have kao' : after.keep_alive_owed = conn.KeepAlive.No := e_kao.trans f_kao
      have idle' : after.timers.idle = seq.FAR := UScalar.eq_of_val_eq
        ((congrArg UScalar.val e_idle).trans (d_min.trans (by rw [f_ka, f_ut, Nat.min_self])))
      have hkaf := congrArg UScalar.val e_kaf
      have hlh := congrArg UScalar.val e_lh
      refine ⟨⟨by omega, by omega⟩, fun h => absurd ut' h, fun h => absurd idle' h,
        ⟨by rw [idle', ka', ut', Nat.min_self], fun _ => kao', fun _ => ⟨ka', ut', kao'⟩,
          fun h => ?_, KaOwedDue.of_no kao'⟩, ?_⟩
      · rw [n_idle, hidr] at h
        cases h
      · rw [e_wake, hA_tr, hA_ta, hA_ttw, hA_tp, e_idle]
        exact hNB.timers_wake_eq at_ row hslot
    | On =>
      obtain ⟨e_ka, e_ut, e_idle, e_wake, e_kao, e_kaf, e_lh⟩ := n_on hidr hopen_a
      have hkaf := congrArg UScalar.val e_kaf
      have hlh := congrArg UScalar.val e_lh
      have hutm_ne : after.user_timeout_at ≠ seq.FAR → after.user_timeout_ms ≠ seq.FAR := by
        intro hne hutm
        apply hne
        apply UScalar.eq_of_val_eq
        rw [e_ut]
        exact utd_far_of_utm after hutm
      have hut_le := TcpLayerTopHandshakeSynSentEstProcRow.u64_le_far after.user_timeout_at
      refine ⟨⟨by omega, by omega⟩, fun hne => ⟨hutm_ne hne, by rw [hA_st]; trivial, Or.inl (TcpEffect.undelivered_of_outstanding hlt)⟩,
        fun hne => ?_, ⟨by rw [e_idle, e_ka]; omega, fun _ => e_kao,
          fun h => (by rw [n_idle, hidr] at h; cases h),
          fun _ => ⟨by rw [e_ka, kad_far after hA_st], e_ut⟩, KaOwedDue.of_no e_kao⟩, e_wake⟩
      have hut_ne : after.user_timeout_at ≠ seq.FAR := fun h =>
        hne (UScalar.eq_of_val_eq (by rw [e_idle, h]))
      have hutm := hutm_ne hut_ne
      have hA_op : after.incarnation.opened = .Active := by
        have h := hmatch'.settings_sync.2.2.2.2.2.2.2.2.2
        have h0 := hm.settings_sync.2.2.2.2.2.2.2.2.2
        have hop_same : openedPassively (entries (crossingInc inc a' x m).log) = openedPassively (entries inc.log) := by
          unfold openedPassively
          rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_entries,
            TcpLayerTopHandshakePreEstRxTrace.lastCall_snoc_rx]
        have hop_a' : row.opened = .Active := hopen_a
        rw [hop_same, h0, hop_a'] at h
        cases ha : after.incarnation.opened <;> simp [ha] at h ⊢
      have hA_np : TcpEffect.halfOpenPassive after = false := by
        unfold TcpEffect.halfOpenPassive TcpLayerReturnsToListen.returnsToListen TcpLayerReturnsToListen.openedPassive
        simp [hA_op]
      have hdl := utd_outstanding after hA_st huna_A hlt' hutm hA_np
      have hne' : after.user_timeout_at.val ≠ seq.FAR.val := fun h =>
        hut_ne (UScalar.eq_of_val_eq h)
      have hutv : after.user_timeout_at.val =
          after.retrans.retry_since.val + after.user_timeout_ms.val := by
        rw [e_ut, hdl] at hne' ⊢
        omega
      have hutm1 : 1 ≤ after.user_timeout_ms.val := by
        rcases o_utm with h | h
        · exact absurd (hA_utm.trans h) hutm
        · rw [hA_utm]; exact h.1
      have hos : after.retrans.retry_since.val ≤ after.now.val := by
        rw [n_os]; omega
      refine ⟨⟨n_idle.trans hidr, Or.inr ⟨hut_ne, hutm, by rw [hA_st]; trivial,
        fun h => h.2.2 huna_A, Or.inl (TcpEffect.undelivered_of_outstanding hlt)⟩⟩, after.retrans.retry_since.val, hos, ?_⟩
      rw [e_idle]
      omega
  ------------------------------------------------------------------
  have sizes : TcpLayerTopStart.placesOf laws after = TcpLayerTopStart.placesOf laws row := by
    simp only [TcpLayerTopStart.placesOf, hA_rbuf, n_sbuf, hA_early, n_sacked]
  exact {
    places := sizes
    toRowClauses := (hRows.rows at_ row hslot).frame [.coldMask, .coldTx, .coldRx, .state, .reset,
        .closeReport, .sendFin, .sendUna, .sendIss, .sendMax, .sendLen, .recvFin, .recvNext,
        .recvEdge, .recvLen, .ends, .tsOffset, .receiveShift, .scaling, .earlyLen,
        .offerTimestamps, .activeTsOffer, .stamps]
      (by row_same <;> first | (rw [hA_rbuf]) | (rw [n_retrans]) | (exact n_cfg.2))
      (by
        row_rest
        case coldMaskSound =>
          exact n_sound
        case liveNoReset =>
          exact fun _ => hA_reset.trans
            (hRows.live_no_reset at_ row hslot (by rw [hst]; intro h; cases h))
        case liveNoCloseReport =>
          exact fun _ => by
            rw [hA_rep]
            exact hRows.live_no_close_report at_ row hslot (by rw [hst]; intro h; cases h)
        case estFinNone =>
          exact fun h => by rw [hA_st] at h; cases h
        case closedFinNone =>
          exact fun h => by rw [hA_st] at h; cases h
        case issLt =>
          rw [hA_iss]; exact hRows.iss_lt at_ row hslot
        case estRecvFin =>
          exact fun h => by rw [hA_st] at h; cases h
        case synUnaIssSync =>
          exact fun _ => ⟨fun _ => huna_A, fun _ => Or.inr (Or.inl hA_st)⟩
        case tsOffsetSync =>
          exact (hRows.ts_offset_sync at_ row hslot).frame (fun _ => hft)
            (fun hmay => Or.inr ⟨hst, by
              have hon : after.incarnation.agreed.stamps = .On := hmay.stamps (by rw [hA_st]; nofun)
              rw [stampsN] at hon
              cases hb : (TcpLayerUser.connSynTimestampOffer row && seg.stamps.isSome)
              · simp only [hb] at hon; cases hon
              · simp only [Bool.and_eq_true] at hb; exact hb.1⟩)
            hA_ends n_tso
        case receiveShiftSync =>
          exact fun _ => by
            rw [hA_st, n_scal, n_rsh]
            cases ws with
            | none => rfl
            | some w => exact o_rsv
        case preSyncClean =>
          rw [hA_st]
          exact ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
        case sendMaxLeBuf =>
          exact fun _ => by
            unfold textStart
            rw [hA_max, hA_una, hA_iss]
            omega)
    slot_wf := by
      refine ⟨by rw [hA_rbuf]; exact o_rwf, by rw [n_sbuf]; exact o_swf,
        by rw [hA_rbuf]; exact o_rcap, by rw [n_sbuf]; exact o_scap,
        (hRows.slot_wf at_ row hslot).stored.kept sizes (absurd · (LetGo.not_of_state hst)), hsackA, hrunsA,
        by show after.settings.ack_delay_ms.val ≤ 200; rw [n_settings]; exact o_ad,
        by rw [n_ch, n_settings]; exact o_ch,
        by rw [hA_kam]; exact o_kam, by rw [hA_utm]; exact o_utm,
        by rw [n_settings]; exact (hRows.slot_wf at_ row hslot).keep_alive_intvl_ms_ok,
        by rw [n_settings]; exact (hRows.slot_wf at_ row hslot).keep_alive_probes_ok,
        by rw [n_idle, hA_kam, hA_utm]; exact o_iff,
        fun h => (by rw [hA_st] at h; cases h), fun h => (by rw [hA_st] at h; cases h),
        fun _ => ?_, by
          rw [(crossing_native_flight _ _ _ _ row clock mss ws sack seg bytes row.agreed.receive_shift
            v noAck noRst synSet room positive o_rs14 hst after harr).1, hA_iss, hA_una, hA_max, n_sbuf]
          exact (hRows.slot_wf at_ row hslot).flight,
        (hRows.slot_wf at_ row hslot).initial_none.of_frame hA_iss (crossing_native_flight _ _ _ _ row clock mss ws sack seg bytes row.agreed.receive_shift
          v noAck noRst synSet room positive o_rs14 hst after harr).2 (by rw [hA_max]),
        .of_four (by rw [hA_st]; trivial),
        by rw [n_retrans, hA_una, hA_max]; exact (hRows.slot_wf at_ row hslot).deferred_first⟩
      have hus : after.retrans.una_since.val = row.retrans.una_since.val := by rw [n_retrans]
      have hosv : after.retrans.retry_since.val = row.retrans.retry_since.val := by rw [n_os]
      have hfrA : finRoom after.send.fin = finRoom row.send.fin := by rw [hA_fin]
      have hceil : sendEnd after + 3 + isnRoom after ≤ seq.LIMIT.val := by
        have h6 := o_mu.2
        rw [isnRoom_congr n_isn]
        unfold sendEnd textStart at h6 ⊢
        rw [hA_una, hA_iss, hA_fin, n_sbuf]
        exact h6
      exact ⟨by omega, by omega, by omega, by omega, by omega, ⟨by have := o_mu.1; omega, hceil⟩,
        by omega, by omega, hA_ss, hA_rs, by omega, by omega, by omega, by omega,
        edgeWidth.trans (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow),
        by omega, by rw [n_cfg.1]; exact o_valid, by rw [n_rtt]; exact o_bnd,
        by rw [n_rtt]; exact o_rlo, by rw [n_rtt]; exact o_rhi, hidle.1.1,
        by omega, by omega, hidle.1.2, htx, hcwf, hfinA,
        by rw [hA_rbuf]; exact edgeRoom,
        hps, hmatchA, by rw [hA_gen]; exact o_gen⟩
    rto_floor := fun hne => by
      rw [hA_tr] at hne ⊢
      obtain ⟨t, h1, h2⟩ := hNB.rto_floor at_ row inc hact hne
      exact ⟨t, by omega, (min_le_min_right _ (Nat.add_le_add_left (rtoFloorOf_mono
          (fun held => absurd (hholdRow.symm.trans held) Bool.noConfusion) (by rw [n_rtt])) _)).trans h2⟩
    persist_floor := fun hne => by
      rw [hA_tp] at hne ⊢
      obtain ⟨t, h1, h2⟩ := hNB.persist_floor at_ row inc hact hne
      exact ⟨t, by omega, h2⟩
    time_wait_exact := fun h => by rw [hA_st] at h; cases h
    time_wait_only := fun _ => by
      obtain ⟨t1, t2⟩ := hNB.time_wait_only at_ row hslot (by simp [ClosingTimerInactive, hst])
      exact ⟨hA_ttw.trans t1, n_twf.trans t2⟩
    user_timeout_valid := hidle.2.1
    idle_positive_and_eligible := hidle.2.2.1
    idle_deadlines_exact := hidle.2.2.2.1
    rtt_min_floor := by rw [n_cfg.1]; exact hNB.rtt_min_floor at_ row hslot
    timers_wake_eq := hidle.2.2.2.2
    owed_conn_replies := fun _ => Or.inl (Or.inl hA_owes)
    active_open_syn_due := fun h => by rw [hA_st] at h; cases h
    ack_deadline_armed := fun _ _ _ _ _ =>
      ⟨(by rw [hA_st]; intro h; cases h), (by rw [hA_st]; intro h; cases h),
        (by rw [hA_st]; intro h; cases h), Or.inl ⟨hA_ack, hA_owes⟩⟩
    unacked_rto_armed := fun _ _ => ⟨hlt, Or.inl (Or.inl hA_owes)⟩
    unacked_retransmit_armed := fun _ => by
      rcases hDue.unacked_retransmit_armed at_ row inc hact (by omega) with h1 | h2 | h3
      · exact Or.inl (by rw [hA_tr]; exact h1)
      · exact Or.inr (Or.inl (h2.of_frame (Nat.le_of_eq (by rw [n_rtt]))
          (fun h => by rw [hholdRow] at h; cases h) hclk))
      · rw [hst] at h3; cases h3
    fin_queued_progress := fun _ => Or.inl (Or.inl hA_owes)
    fin_queued_ready := fun _ _ _ _ => .inl (Or.inl hA_owes)
    text_kept := .of_ready (Or.inl hA_owes)
    resend_owed := .of_ready (Or.inl hA_owes)
    unsent_progress := fun _ _ _ _ => Or.inl (Or.inl hA_owes)
    pending_reset_tracked := fun _ => hA_owes
    pending_report_pullable := fun h => absurd hmatchA.no_pending_obl h
    from_tw_clear := by
      rw [n_reopen]
      cases h : row.reopen.from_tw
      · rfl
      · exfalso
        have h1 := (hRows.reopen_saved_sync at_ row inc hact h).1
        rw [hst] at h1
        cases h1
    ecn_hold_clock := fun _ _ h => by rw [hhold] at h; cases h
    fresh_isn := FreshIsnClock.of_sent fun h => by
      have hv := congrArg UScalar.val h
      rw [f_max, f_iss] at hv
      change row.send.max.val = row.send.iss.val at hv
      omega }

#print axioms crossing_procRowOk

end TcpLayerTopHandshakeSynSentCrossingProcRow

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
import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsOpening
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Fields.GenMonoProc
import TcpLayer.Lemmas.Data.General.Go.Reads
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Compose.CrossingShiftNative
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Compose.SelectedCrossingAwaitedReads
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Compose.SelectedCrossingRecovery
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.ProcRow.CrossingNative
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Row
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Row.Ok.CrossingHrow
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Row.Ok.CrossingRowMatchesInc
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Step
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Sync.CrossingSyncNative
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Spec.ReducedThisWindowSnocNp
import TcpLayer.Lemmas.Handshake.SynSent.Est.Burst
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.SynAckOfferedRowFacts
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckAgreedSackSync
import TcpLayer.Lemmas.Handshake.SynSent.PlusJoin.SlotInvSeatSynIssUnsentSynSent
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.FirstSynAck
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Inv.TopInv.RowClauses.Frame
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.ProcRow.CrossingNativeFlight
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopHandshakeSynSentFolded
open TcpLayerStepClock (effNow)
open TcpLayerTopRowsInvPlus
open TcpLayerArrive (ok_inj)
open TcpLayerTopHandshakeArriveBase (netOf)
open TcpLayerTopDataGeneralDefs (TcpObsEq)
open TcpLayerTopHandshakeSynSentDropStep (SynSentDropGuard)
open TcpLayerTopHandshakeSynRecvArmRstItem (rstStamp rstMore tx_tos_rst_spec owedItem_replyRst)
open TcpLayerTopHandshakeSynRecvRstObs (rstHeld rstHeld_ok)
open TcpLayerTopHandshakeSpecs (step_noop_event_with)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynSentPlusJoin

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

theorem crossing_procRowOk_unsent {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row after : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {clock : U64} {a' : Agreed} {x : Rx} {m : RecvMore}
    {mss : Option U16} {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {bytes : Slice U8} {v : U64}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row) (hcs : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hst : row.state = .SynSent) (hmax0 : row.send.max = row.send.iss)
    (hnoSyns : ourSyns inc.proto = [])
    (hclock : row.now.val ≤ clock.val)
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
    (hholdRow : row.ecn.timer_hold = false) (hhold : after.ecn.timer_hold = false)
    (hmatch' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ [TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m])
      (slotRecordId at_ row) after
      (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m))
    (hfreshSeat : row.reopen.from_tw = false →
      FreshIssSelected key row ∧ row.incarnation.isn_chosen_at.val / 1000 ≤ s'.clock.val)
    (hopen_a : row.incarnation.opened = .Active) :
    TcpLayerTopDataGeneralProcRow.ProcRowOk mem laws (config.places (slotRecordId at_ row)) (TcpLayerTopStart.placesOf laws row) key cookieKey deviceMtu s'
      (l ++ [TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m])
      at_ after (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m) := by
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hact : ActiveRowInc deviceMtu mem laws s cs l at_ row inc :=
    ⟨hslot, (by rw [hst]; intro hc; cases hc), (by rw [hcs]; simp), hm⟩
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
  obtain ⟨o_cyc, _, _, _, o_lim, o_fl6, -, -, -, o_rs14, -, -, -, -, -, -, o_valid, o_bnd,
    o_rlo, o_rhi, _, _, _, _, o_tx, -, o_fin, -, o_ps, o_inc⟩ := o_four hft
  obtain ⟨-, -, -, o_gen⟩ := o_inc
  obtain ⟨-, -, _, o_rsv, o_elen⟩ := (hRows.pre_sync_clean at_ row hslot).2.2 hst
  have huna0 : row.send.una = row.send.iss :=
    (hRows.syn_una_iss_sync at_ row hslot hft).1 (Or.inl hst)
  obtain ⟨after', harr', f_st, f_gen, f_ends, -, f_now, f_owes, f_ackowed, f_reset, f_reports,
    f_iss, f_una, f_max, f_fin, f_next, f_win, f_mwin, -, -, f_irs, f_rnext, f_edge, -, -,
    f_tr, f_tp, f_ttw, f_ta, f_ss, f_rs, f_rbuf, f_early⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_facts _ _ _ _
      { row with now := clock } mss ws sack seg bytes row.agreed.receive_shift v noAck noRst
      synSet room positive o_rs14
      (TcpLayerTopHandshakeSynSentCrossingRow.crossing_reads_window _ _ _ _
        noAck noRst synSet room positive o_rs14 harr)
  rw [harr] at harr'
  obtain rfl := (Prod.mk.inj (TcpLayerArrive.ok_inj harr')).2
  obtain ⟨n_sound, n_sacked, n_sbuf, n_settings, n_ch, n_rtt, n_cfg, n_retrans, n_os, n_tso,
    n_txb, n_txm, n_reopen, n_twf, n_idle, n_isn, n_rsh, n_scal, n_mss, n_rec, n_off, n_on, -⟩ :=
    TcpLayerTopHandshakeSynSentCrossingProcRow.crossing_native _ _ _ _ row clock mss ws sack seg
      bytes row.agreed.receive_shift v noAck noRst synSet room positive o_rs14 hst huna0 after harr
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
  have notSent : ¬row.send.iss < row.send.max := by rw [hmax0]; exact lt_irrefl _
  have hA_edge : after.recv.edge = after.recv.next :=
    (Library.ok_inj (by simpa only [TcpEffect.synSentCrossingEdge, notSent, ↓reduceIte] using f_edge)).symm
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
      (slotRecordId at_ after) after
      (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m) := by
    rw [hid]; exact hmatch'
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hseqb : seg.seq.val < 4294967296 := by have := seg.seq.hBounds; simpa using this
  have hwin16 : seg.window.val < 65536 := by have := seg.window.hBounds; simpa using this
  have hv_iss : after.send.iss.val = row.send.iss.val := by rw [hA_iss]
  have hv_una : after.send.una.val = row.send.una.val := by rw [hA_una]
  have hv_max : after.send.max.val = row.send.max.val := by rw [hA_max]
  have hv_next : after.send.next.val = row.send.iss.val := by rw [hA_next]
  have hv_edge : after.recv.edge.val = after.recv.next.val := by rw [hA_edge]
  have hv_ui : row.send.una.val = row.send.iss.val := by rw [huna0]
  have hv_mi : row.send.max.val = row.send.iss.val := by rw [hmax0]
  have hv_now : after.now.val = clock.val := by rw [hA_now]
  have huna_A : after.send.una = after.send.iss := by rw [hA_una, hA_iss, huna0]
  have hmax_A : after.send.max = after.send.iss := by rw [hA_max, hA_iss, hmax0]
  have htx : TxChecksumAndMtuOk after := by
    unfold TxChecksumAndMtuOk; rw [hA_ends, n_txb, n_txm]; exact o_tx
  have hcwf : CongestionWf after.congestion after.cc.cubic := by
    unfold CongestionWf; rw [n_rec]; exact ⟨by omega, o_cyc, by omega⟩
  have hfinA : ∀ at' : U64, after.send.fin = conn.Fin.Sent at' →
      (after.send.una.val ≤ at'.val → at'.val = textStart after + after.send_buffer.len.val) ∧
      (at'.val < after.send.una.val → after.send_buffer.len.val = 0) := by
    intro at' hh
    rw [hA_fin] at hh
    have ht : textStart after = textStart row := by unfold textStart; rw [hA_una, hA_iss]
    rw [ht, hA_una, n_sbuf]
    exact o_fin at' hh
  have hps : after.retrans.probe_since = seq.FAR ∨
      after.retrans.probe_since.val ≤ after.now.val := by
    rw [n_retrans]
    rcases o_ps with hh | hh
    · exact Or.inl hh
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
  obtain ⟨d_min, -, d_off, -⟩ := hNB.idle_deadlines_exact at_ row hslot
  have oldClocks := (hRows.connected hslot hft)
  have keepAliveFrom := oldClocks.keep_alive_from
  have retransSince := oldClocks.una_since
  have outstandingSince := oldClocks.retry_since
  have lastHeard := oldClocks.last_heard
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
      have _ := congrArg UScalar.val e_kaf
      have _ := congrArg UScalar.val e_lh
      refine ⟨⟨by omega, by omega⟩, fun hh => absurd ut' hh, fun hh => absurd idle' hh,
        ⟨by rw [idle', ka', ut', Nat.min_self], fun _ => kao', fun _ => ⟨ka', ut', kao'⟩,
          fun hh => ?_, KaOwedDue.of_no kao'⟩, ?_⟩
      · rw [n_idle, hidr] at hh; cases hh
      · rw [e_wake, hA_tr, hA_ta, hA_ttw, hA_tp, e_idle]
        exact hNB.timers_wake_eq at_ row hslot
    | On =>
      obtain ⟨e_ka, e_ut, e_idle, e_wake, e_kao, e_kaf, e_lh⟩ := n_on hidr hopen_a
      have _ := congrArg UScalar.val e_kaf
      have _ := congrArg UScalar.val e_lh
      have kad_far : keepAliveDeadline after = seq.FAR.val := by
        unfold keepAliveDeadline; simp [hA_st]
      have live := fun runs : after.user_timeout_at ≠ seq.FAR =>
        TcpLayerTopTimersRowEmitResidual.userTimeoutDeadline_lt_far after
          (e_ut ▸ lt_of_le_of_ne (TcpLayerTopTimersTickRow.u64_val_le_far _) fun far => runs (UScalar.eq_of_val_eq far))
          (by rw [hA_st]; trivial) (fun on => ((hA_utm ▸ o_utm).resolve_left on).1)
      refine ⟨⟨by omega, by omega⟩, fun runs => ⟨(live runs).1, (live runs).2.1, (live runs).2.2.2.1⟩,
        fun runs => ?_,
        ⟨by rw [e_idle, e_ka]; exact (Nat.min_eq_right (TcpLayerTopTimersTickRow.u64_val_le_far _)).symm,
          fun _ => e_kao,
          fun hh => (by rw [n_idle, hidr] at hh; cases hh),
          fun _ => ⟨by rw [e_ka, kad_far], e_ut⟩, KaOwedDue.of_no e_kao⟩, e_wake⟩
      have user : after.user_timeout_at ≠ seq.FAR := fun far => runs (UScalar.eq_of_val_eq (by rw [e_idle, far]))
      obtain ⟨on, four, unprobed, waits, later⟩ := live user
      exact ⟨⟨n_idle.trans hidr, .inr ⟨user, on, four, unprobed, waits⟩⟩,
        min (min after.retrans.retry_since.val after.retrans.probe_since.val) after.keep_alive_from.val, by omega, by rw [e_idle, e_ut]; exact later⟩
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
            (hRows.live_no_reset at_ row hslot (by rw [hst]; intro hc; cases hc))
        case liveNoCloseReport =>
          exact fun _ => by
            rw [hA_rep]
            exact hRows.live_no_close_report at_ row hslot (by rw [hst]; intro hc; cases hc)
        case estFinNone =>
          exact fun hh => by rw [hA_st] at hh; cases hh
        case closedFinNone =>
          exact fun h => by rw [hA_st] at h; cases h
        case issLt =>
          rw [hA_iss]; exact hRows.iss_lt at_ row hslot
        case estRecvFin =>
          exact fun hh => by rw [hA_st] at hh; cases hh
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
            | some _ => exact o_rsv
        case preSyncClean =>
          rw [hA_st]
          exact ⟨fun hh => (by cases hh), fun hh => (by cases hh), fun hh => (by cases hh)⟩
        case sendMaxLeBuf =>
          exact fun _ => by
            unfold textStart; rw [hA_max, hA_una, hA_iss]; omega)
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
        fun hh => (by rw [hA_st] at hh; cases hh), fun hh => (by rw [hA_st] at hh; cases hh),
        fun _ => ?_, by
          rw [(TcpLayerTopHandshakeSynSentCrossingProcRow.crossing_native_flight _ _ _ _ row clock mss
            ws sack seg bytes row.agreed.receive_shift v noAck noRst synSet room positive o_rs14 hst
            after harr).1, hA_iss, hA_una, hA_max, n_sbuf]
          exact (hRows.slot_wf at_ row hslot).flight,
        (hRows.slot_wf at_ row hslot).initial_none.of_frame hA_iss (TcpLayerTopHandshakeSynSentCrossingProcRow.crossing_native_flight _ _ _ _ row clock mss ws sack seg bytes row.agreed.receive_shift
          v noAck noRst synSet room positive o_rs14 hst after harr).2 (by rw [hA_max]),
        .of_four (by rw [hA_st]; trivial),
        by rw [n_retrans, hA_una, hA_max]; exact (hRows.slot_wf at_ row hslot).deferred_first⟩
      have hus : after.retrans.una_since.val = row.retrans.una_since.val := by rw [n_retrans]
      have hosv : after.retrans.retry_since.val = row.retrans.retry_since.val := by rw [n_os]
      have hfrA : finRoom after.send.fin = finRoom row.send.fin := by rw [hA_fin]
      have hfr1 := finRoom_le_one row.send.fin
      have hceil : sendEnd after + 3 + isnRoom after ≤ seq.LIMIT.val := by
        have h6 := o_fl6.2
        rw [isnRoom_congr n_isn]
        unfold sendEnd textStart at h6 ⊢
        rw [hA_una, hA_iss, hA_fin, n_sbuf]
        exact h6
      exact ⟨by omega, by omega, by omega, by omega, by omega, ⟨by have := o_fl6.1; omega, hceil⟩,
        by omega, by omega, hA_ss, hA_rs, by omega, by omega, by omega, by omega,
        by rw [hv_edge, Nat.sub_self]; exact Nat.zero_le _,
        by omega, by rw [n_cfg.1]; exact o_valid, by rw [n_rtt]; exact o_bnd,
        by rw [n_rtt]; exact o_rlo, by rw [n_rtt]; exact o_rhi, hidle.1.1,
        by omega, by omega, hidle.1.2, htx, hcwf, hfinA,
        by rw [hv_edge, Nat.sub_self]; exact Nat.zero_le _,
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
    time_wait_exact := fun hh => by rw [hA_st] at hh; cases hh
    time_wait_only := fun _ => by
      obtain ⟨t1, t2⟩ := hNB.time_wait_only at_ row hslot (by simp [ClosingTimerInactive, hst])
      exact ⟨hA_ttw.trans t1, n_twf.trans t2⟩
    user_timeout_valid := hidle.2.1
    idle_positive_and_eligible := hidle.2.2.1
    idle_deadlines_exact := hidle.2.2.2.1
    rtt_min_floor := by rw [n_cfg.1]; exact hNB.rtt_min_floor at_ row hslot
    timers_wake_eq := hidle.2.2.2.2
    owed_conn_replies := fun _ => Or.inl (Or.inl hA_owes)
    active_open_syn_due := fun hh => by rw [hA_st] at hh; cases hh
    ack_deadline_armed := fun _ _ _ _ _ =>
      ⟨(by rw [hA_st]; intro hc; cases hc), (by rw [hA_st]; intro hc; cases hc),
        (by rw [hA_st]; intro hc; cases hc), Or.inl ⟨hA_ack, hA_owes⟩⟩
    unacked_rto_armed := fun t0 hout => by
      exfalso
      have hproj : proj (entries (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m).log) =
          inc.proto ++ [.received x] :=
        TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto inc a' x m
      have hissNone : (sndState a' (inc.proto ++ [.received x])).iss = none :=
        TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil a' _
          (by rw [TcpLayerTopDataRfcRx.ourSyns_snoc_received, hnoSyns])
      change earliestOutstanding a'
        (proj (entries (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m).log)) =
        some t0 at hout
      rw [hproj] at hout
      unfold earliestOutstanding at hout
      dsimp only at hout
      rw [hissNone] at hout
      simp at hout
    unacked_retransmit_armed := fun hlt => by
      have h1 := congrArg UScalar.val huna_A
      have h2 := congrArg UScalar.val hmax_A
      omega
    fin_queued_progress := fun _ => Or.inl (Or.inl hA_owes)
    fin_queued_ready := fun _ _ _ _ => .inl (Or.inl hA_owes)
    text_kept := .of_ready (Or.inl hA_owes)
    resend_owed := .of_ready (Or.inl hA_owes)
    unsent_progress := fun _ _ _ _ => Or.inl (Or.inl hA_owes)
    pending_reset_tracked := fun _ => hA_owes
    pending_report_pullable := fun hh => absurd hmatchA.no_pending_obl hh
    from_tw_clear := by
      rw [n_reopen]
      cases hh : row.reopen.from_tw
      · rfl
      · exfalso
        have h1 := (hRows.reopen_saved_sync at_ row inc hact hh).1
        rw [hst] at h1; cases h1
    ecn_hold_clock := fun _ _ h => by rw [hhold] at h; cases h
    fresh_isn := by
      intro f _ _
      have f0 : row.reopen.from_tw = false := by have := f; rw [n_reopen] at this; exact this
      obtain ⟨sel, le⟩ := hfreshSeat f0
      exact TcpLayerTopHandshakeSynSentCrossingRow.crossing_preserves_fresh_iss _ _ _ _
        { row with now := clock } after mss ws sack seg bytes row.agreed.receive_shift v noAck noRst
        synSet room positive o_rs14 harr (key := key) (cutoff := s'.clock.val) sel le }

/-- The row reads of a seated `SYN-SENT` row whose SYN has not gone (SND.MAX = ISS) across
the peer's crossing `<SYN>` into SYN-RECEIVED (RFC 9293 section 3.10.7.3, fourth check):
no initial SYN of ours is on the log, so no crossing `<SYN,ACK>` is awaited (the marker is
`Settled`); the window is not yet offered (RCV.WND = 0 until `offer_syn_window`); the SYN
we owe is the `<SYN,ACK>` demanded at the start phase, with the ACK owed; and the ISS
choice, the ECN reduction and the first-segment handoff are kept. -/
theorem crossing_row_reads_unsent {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row after : conn.Conn B E} {inc : Inc Msg} {a : Agreed} {x : Rx} {more : RecvMore}
    {mss : Option U16} {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {bytes : Slice U8} {clock v : U64} {shift : U8}
    (state : row.state = .SynSent) (maxIss : row.send.max = row.send.iss)
    (unaIss : row.send.una = row.send.iss)
    (old : TcpLayerTopRowReads.RowReads deviceMtu row inc)
    (seated : row.isn = .Seated)
    (noProc : TcpLayerTopHandshakeSynSentAgreedBase.NoProc inc.proto)
    (noSyns : ourSyns inc.proto = [])
    (phaseStart : phase inc.agreed (proj (entries inc.log)) = .start)
    (noFin : ourFinSeq inc.proto = none)
    (noEct : ectEver inc.proto = false)
    (oldClock : row.now.val ≤ clock.val)
    (processed : x.d.action = .process)
    (settled : after.send_cold.crossing = .Settled)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (syn : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { row with now := clock, owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64) (shiftBound : shift.val ≤ 14)
    (run : arrive.Conn.arrive_syn_sent bR bM eR eM { row with now := clock } mss ws sack
      seg bytes shift = ok (.None, after))
    (unrefused : TcpLayerTopRowReads.EcnUnrefused after
      (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a x more)) :
    TcpLayerTopRowReads.RowReads deviceMtu after
      (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a x more) := by
  have fresh := old.syn_sent state
  have four : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨after', nativeRun, st, -, -, -, nowRead, -, ackOwed, -, -, iss, una, maxRead,
    -, nextRead, -, -, -, -, -, -, edge, -⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_facts bR bM eR eM
      { row with now := clock } mss ws sack seg bytes shift v noAck noRst syn room positive
      shiftBound
      (TcpLayerTopHandshakeSynSentCrossingRow.crossing_reads_window bR bM eR eM
        noAck noRst syn room positive shiftBound run)
  rw [run] at nativeRun
  obtain rfl := (Prod.mk.inj (ok_inj nativeRun)).2
  have kept := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_hrow bR bM eR eM row clock
    oldClock mss ws sack seg bytes shift v noAck noRst syn room positive shiftBound after run
  obtain ⟨_, _, _, _, challenge, _, _, retrans, _⟩ :=
    TcpLayerTopHandshakeSynSentCrossingProcRow.crossing_native bR bM eR eM row clock
      mss ws sack seg bytes shift v noAck noRst syn room positive shiftBound state unaIss after run
  have isnEq := crossing_isn bR bM eR eM row clock mss ws sack seg bytes shift v noAck noRst syn
    room positive shiftBound after run
  have settledInc : after.incarnation.send_cold.crossing = .Settled := settled
  have notAwaited : after.incarnation.send_cold.crossing ≠ .Awaited := by
    rw [settledInc]; intro h0; cases h0
  have stSR : after.state = .SynReceived := st
  have maxEqIss : after.send.max = after.send.iss := by
    have h1 : after.send.max = row.send.max := maxRead
    have h2 : after.send.iss = row.send.iss := iss
    rw [h1, h2, maxIss]
  obtain ⟨probesOff, probesOn, -⟩ := TcpLayerTopHandshakeSynSentCrossingSync.crossing_sync_native
    bR bM eR eM row clock mss ws sack seg bytes shift v noAck noRst syn room positive shiftBound
    state after run
  have probeAnswered : after.probe_answered = row.probe_answered := kept .probeAnswered (by decide)
  have ece := kept .ecnState (by decide)
  simp only [TcpLayerTopFrame.Part.Same] at ece
  have loss := kept .sendColdLoss (by decide)
  simp only [TcpLayerTopFrame.Part.Same] at loss
  have opened := TcpLayerTopHandshakeSynSentCrossingCompose.crossing_congestion_opened bR bM eR eM
    { row with now := clock } mss ws sack seg bytes shift v noAck noRst syn room positive
    shiftBound after run
  -- the crossing SYN keeps SYN-SENT's `early_fin = FAR`: no FIN is kept
  have earlyFar : after.recv_cold.early_fin = seq.FAR := by
    obtain ⟨-, -, -, -, -, -, efinN, -⟩ :=
      TcpLayerTopHandshakeSynSentCrossingCompose.crossing_more_native bR bM eR eM row clock
        mss ws sack seg bytes shift v noAck noRst syn room positive shiftBound state after run
    exact efinN.trans fresh.early_far
  have seen : after.retrans.probe_seen = row.retrans.probe_seen := by rw [retrans]
  have handoffEq : after.retrans.first_handoff = row.retrans.first_handoff := by rw [retrans]
  have phaseNew : phase a inc.proto = .start :=
    (TcpLayerTopHandshakeSynSentAgreedEventCommon.phase_agreed inc.agreed a noProc).symm.trans
      phaseStart
  refine TcpLayerTopRowReads.RowReads.of_states [.SynReceived] (TcpLayerTopRowReads.state_mem_single stSR) ?_
  states_rest
  case first_syn_ack =>
    -- our SYN has not gone, so the crossing keeps `first_syn_ack`, which is `Gone` in SYN-SENT
    have fsa := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_first_syn_ack bR bM eR eM row
      clock mss ws sack seg bytes shift v noAck noRst syn room positive shiftBound after run
    have notSent : ¬ row.incarnation.send.iss < row.incarnation.send.max := by
      show ¬ row.incarnation.send.iss.val < row.incarnation.send.max.val
      rw [show row.incarnation.send.max = row.incarnation.send.iss from maxIss]
      exact Nat.lt_irrefl _
    have gone : row.send_cold.first_syn_ack = .Gone := by
      cases h : row.send_cold.first_syn_ack with
      | Gone => rfl
      | Owed => exact absurd state ((old.first_syn_ack four).2 h).1
    exact TcpLayerTopRowReads.firstSynAck_of_gone_unsent ((fsa.trans (ite_eq_right notSent)).trans gone)
      (Or.inr maxEqIss)
  case fin_past_iss =>
    exact TcpLayerTopRowReads.finPastIss_of_same old.fin_past_iss (fun _ => four) (kept .sendFin (by decide)) iss maxRead
  case mss_pos =>
    exact fun _ => TcpLayerTopHandshakeSynSentCrossingCompose.crossing_mssPos bR bM eR eM row clock
      mss ws sack seg bytes shift v noAck noRst syn room positive shiftBound state after run
  case iss_guard =>
    exact TcpLayerTopHandshakeSynSentCrossingCompose.crossing_issGuard bR bM eR eM row clock
      oldClock mss ws sack seg bytes shift v noAck noRst syn room positive shiftBound state after
      run old
  case timer_resend_cursor =>
    exact TcpLayerTopRowReads.timeoutResendCursor_of_unacked old.timer_resend_cursor four unaIss
      (una.trans (unaIss.trans iss.symm))
      (TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_resend bR bM eR eM row
        clock mss ws sack seg bytes shift v noAck noRst syn room positive shiftBound after run)
      (by rw [opened.2.1]; cases row.incarnation.congestion.recovery <;> decide)
  case fast_recover_lt_ru =>
    exact TcpLayerTopRowReads.fastRecoverLtRu_of_not_fast
      (by rw [opened.2.1]; cases row.incarnation.congestion.recovery <;> decide)
  case fast_una_le =>
    exact TcpLayerTopRowReads.fastUnaLe_of_not_fast
      (by rw [opened.2.1]; cases row.incarnation.congestion.recovery <;> decide)
  case cwnd_le_largest =>
    exact TcpLayerTopRowReads.cwndLeLargest_of_iw opened.2.2.1
      (Nat.le_trans opened.2.2.2.2.2.2.1 (by decide))
      (by rw [opened.2.2.2.2.2.1]; decide)
  case cwnd_floor =>
    -- the crossing opens ssthresh at the largest window and cwnd at least SMSS
    intro _
    refine ⟨?_, fun _ => opened.2.2.2.2.2.2.2.2⟩
    rw [opened.2.2.2.2.2.1]; have := opened.2.2.2.2.2.2.1; omega
  case ka_off_probes =>
    intro _ off
    cases hid : row.idle
    · have ka : after.keep_alive_ms = row.keep_alive_ms := kept .keepAliveMs (by decide)
      change after.incarnation.probes_unanswered = 0#u8
      rw [probesOff hid]
      exact old.ka_off_probes four (ka.symm.trans off)
    · exact (probesOn hid).1
  case ecn_off_quiet =>
    exact TcpLayerTopRowReads.ecnOffQuiet_of_clear (ece.1.trans fresh.ece_clear)
  case ecn_may_mark =>
    exact fun _ _ ready _ =>
      absurd (ready stSR) (by rw [maxEqIss]; exact Nat.lt_irrefl _)
  case ecn_unrefused => exact unrefused
  case challenge_sync =>
    intro _
    obtain ⟨oldWindow, count⟩ := old.challenge_sync four
    rw [challenge]
    refine ⟨by rw [nowRead]; exact oldWindow.trans oldClock, ?_⟩
    intro rb key
    have zeroBound := count rb key
    rw [TcpLayerTopHandshakeSynSentAgreedEventCommon.challengeCountSince_noProc
      _ _ _ _ noProc] at zeroBound
    exact zeroBound.trans (Nat.zero_le _)
  case probe_sync =>
    intro _ _
    have same : TcpLayerTopDataGeneralGoProcAlive.effProbeSent a (inc.proto ++ [.received x]) =
        TcpLayerTopDataGeneralGoProcAlive.effProbeSent inc.agreed inc.proto :=
      (TcpLayerTopHandshakeSynSentCrossingCompose.effProbeSent_crossing a (x := x) noProc).2.trans
        (TcpLayerTopHandshakeSynSentCrossingCompose.effProbeSent_crossing inc.agreed (x := x)
          noProc).1.symm
    rw [seen, probeAnswered, TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto]
    change (_ ↔ TcpLayerTopDataGeneralGoProcAlive.effProbeSent a (inc.proto ++ [.received x]) = true) ∧ _
    rw [same]
    exact old.probe_sync four (by rw [state]; exact conn.State.noConfusion)
  case crossing_taken =>
    exact TcpLayerTopRowReads.crossingTaken_of_no_initialSyn (by
      simp [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto,
        TcpLayerTopDataRfcRx.ourSyns_snoc_received, noSyns])
  case crossing_awaited =>
    exact TcpLayerTopRowReads.crossingAwaited_of_not_awaited notAwaited
  case unsent_wnd =>
    exact fun _ _ => by
      show after.incarnation.recv.edge.val - after.incarnation.recv.next.val ≤ 65535
      have notSent : ¬row.send.iss < row.send.max := by rw [maxIss]; exact lt_irrefl _
      have same : after.incarnation.recv.edge = after.incarnation.recv.next :=
        (Library.ok_inj (by simpa only [TcpEffect.synSentCrossingEdge, notSent, ↓reduceIte] using edge)).symm
      rw [same, Nat.sub_self]
      exact Nat.zero_le _
  case unsent_crossing =>
    exact fun _ _ => notAwaited
  case awaited_syns =>
    exact TcpLayerTopRowReads.awaitedSyns_of_not_awaited notAwaited
  case reopened_settled =>
    exact TcpLayerTopRowReads.reopenedSettled_of_not_awaited notAwaited
  case fin_ack_owed =>
    exact TcpLayerTopRowReads.finAckOwed_of_owed ackOwed
  case awaited_fresh =>
    exact TcpLayerTopRowReads.awaitedFresh_of_not_awaited notAwaited
  case synrecv_max =>
    exact TcpLayerTopRowReads.synRecvMaxLe_of_le (by rw [maxEqIss]; omega)
  case awaited_open =>
    exact TcpLayerTopRowReads.awaitedOpen_of_not_awaited notAwaited
  case awaited_quiet =>
    exact TcpLayerTopRowReads.awaitedQuiet_of_not_awaited notAwaited (by
      rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto,
        TcpLayerTopCloseArriveOpenFinRfc.ectEver_snoc_received]
      exact noEct)
  case syn_unseen =>
    exact fun _ =>
      TcpLayerTopRowSynUnacked.unseen_of_step
        (old.syn_unseen (by rw [state]; exact conn.State.noConfusion)) (fun _ => four)
        (fun same => by rw [← una, ← iss]; exact same)
        (fun probe => by rw [← seen]; exact probe)
  case synack_head =>
    intro _ _
    change TcpLayerTopRowSynUnacked.SynAckHeadLog a
      (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a x more).proto
    rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto]
    have owed : owedReplies a (inc.proto ++ [.received x]) = [.synAck] := by
      rw [TcpLayerTopHandshakeSynSentEstFields.owedReplies_synAck noProc processed, fresh.no_owed]
      simp [demandedReply, processed, phaseNew]
    refine ⟨fun _ => (TcpLayerTopHandshakeSynSentDropSpec.ourFinSeq_snoc_rx x inc.proto).trans noFin, ?_⟩
    intro _ _
    rw [owed]
    exact ⟨rfl, by simp⟩
  case shift_off =>
    exact fun _ _ =>
      TcpLayerTopHandshakeSynSentCrossingCompose.send_shift_off_after_active_crossing
        bR bM eR eM row clock mss ws sack seg bytes shift v noAck noRst syn room positive
        shiftBound state after run
  case synack_ack =>
    exact TcpLayerTopRowReads.synAckAck_of_max maxEqIss
  case isn_chosen =>
    exact old.isn_chosen.of_step
      (fun _ _ f => ⟨.inl state, maxIss, (kept .reopenFromTw (by decide)) ▸ f⟩) isnEq
      (TcpLayerTopHandshakeSynSentCrossingRow.crossing_keeps_isn_chosen_at bR bM eR eM { row with now := clock } after
        mss ws sack seg bytes shift v noAck noRst syn room positive shiftBound run)
      (by rw [nowRead]; exact oldClock)
      (TcpLayerTopRowReads.created_of_append [.received x more]
        (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_entries inc a x more))
  case seat_reads =>
    -- the crossing row's ISS is seated (`seat_syn_iss` runs before the crossing SYN is taken)
    intro _ _ due
    have hd : row.isn = .Due := by rwa [isnEq] at due
    exact absurd (hd.symm.trans seated) (by intro h; cases h)
  case isn_due_passive =>
    exact TcpLayerTopRowReads.isnDuePassive_of_seated (by rw [isnEq]; exact seated)
  case syn_recv_unheld =>
    -- the crossing keeps SYN-SENT's clear ECN hold
    exact fun _ => by rw [ece.2.2.2.1]; exact fresh.hold_clear
  case syn_timers_quiet =>
    -- the crossing keeps SYN-SENT's delayed-ACK and persist deadlines; `heard` keeps or
    -- zeroes the probes
    intro _
    obtain ⟨ack0, per0, prb0⟩ := old.syn_timers_quiet (Or.inl state)
    have ackKept : after.timers.ack = row.timers.ack := kept .timersAck (by decide)
    have perKept := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_persist bR bM eR eM row
      clock mss ws sack seg bytes shift v noAck noRst syn room positive shiftBound after run
    refine ⟨ackKept.trans ack0, perKept.trans per0, ?_⟩
    cases hid : row.idle
    · change after.incarnation.probes_unanswered = 0#u8
      rw [probesOff hid]; exact prb0
    · exact (probesOn hid).1
  case syn_recv_fresh =>
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrecIss, -⟩ :=
      TcpLayerTopHandshakeSynSentCrossingProcRow.crossing_native bR bM eR eM row clock mss ws sack
        seg bytes shift v noAck noRst syn room positive shiftBound state unaIss after run
    exact TcpLayerTopRowReads.synRecvFresh_of_cong
      { mss_eq := opened.1
        not_fast := by rw [opened.2.1]; cases row.incarnation.congestion.recovery <;> decide
        prev_loss_zero := loss.2.2.2.2.2.2.trans fresh.prev_loss_zero
        iw_cap := opened.2.2.1
        early_far := earlyFar
        recover_iss := fun _ => by rw [hrecIss, iss] }
  case rto_armed =>
    exact TcpLayerTopRowReads.rtoArmed_of_una_eq_max
      (by rw [una, maxRead, unaIss, maxIss])
  case syn_recv_lost =>
    exact TcpLayerTopRowReads.synRecvLost_of_fresh
      (by simp [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto,
        TcpLayerTopDataRfcRx.ourSyns_snoc_received, noSyns])
      (by
        rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto]
        cases hl : synLost (inc.proto ++ [.received x])
        · rfl
        · have many := TcpLayerTopHandshakeSynSentEstBurst.synLost_synAck (x := x) noProc
            (fun s hs => by rw [noSyns] at hs; cases hs) hl
          rw [noSyns] at many
          simp at many)

end TcpLayerTopHandshakeSynSentPlusJoin

import TcpLayerTopTimersRowEmitInputs
import TcpLayerTopDataGeneralGoReadsReopens
import TcpLayerTopDataSend
import TcpLayerTopHandshakeHostReadsSwap
import TcpLayerTopTimersEmitRow
import TcpLayerTopHandshakeConnSpecs
import TcpLayerTopHandshakeConnOps
import TcpLayerTopHandshakeSynRecvRstObs
import TcpLayerTopHandshakeSynRecvCrossingAgreed
import TcpLayerTopHandshakeSynRecvRstObsEnd
import TcpLayerTopHandshakeSynRecvRstTrace
import TcpLayerTopHandshakeSynSentDropRow
import TcpLayerTopTimersTickShared
import TcpLayerTopTimersRowEmitActive
import TcpLayerTopRowPeerFinSynAcked
import TcpProtoSpec.Progress
import TcpLayerTopTimersRowEmitResidualSentPostSpec
import TcpLayerTopTimersRowEmitResidualTouchedDefs

/-! # TcpLayerTopTimersRowEmitResidual: ValidTraceUntimed, SentEndpointObl and the minimal residual structures -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Part Fld Obs RowAgree rowBounds_of_rowsInv rowMatchesInc_frame
  Inc.appendOwn appendOwn_log appendOwn_entries appendOwn_proto NonOpenOf hostQuiet_kept)
open TcpLayerTopFrameHost (SlotStep slot_after slot_before
  active_before active_after recordId_eq)
open TcpLayerTopFrameHostRows (ChangedRows nextStart_ne_listen)
open TcpLayerTopFrameHostDue (ChangedNotBefore ChangedDue NoNewAck)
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
open TcpLayerTopTimersSendEndpoint (SentEndpointObl endpointTraceUntimed_and_noPending_snoc_sent)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved emitChangedParts rowSendMore
  emitCallsEvs AuxTraceChainOk RowEmitInputs timer_row_emit prepare_row_origin_spec
  emit_row_exec_spec emit_row_wire_spec)
open TcpLayerTopTimersRowEmitInputs (emitSendLocal emitSendLocal_held_ok
  emitSendLocal_receiveState_snoc emitSendLocal_window_syn emitSendLocal_window_nonSyn
  write_ports_rst_and_data emit_ports_from_pair emit_open_local_addr emit_ipFields_of_routeFree
  emit_ipFields_of_kept emit_open_source_sel_of_no_wildcard emit_locAddr_of_consistent
  emit_finAfter_obl emit_isn_non_first_syn emit_isn_seated_at_clock emit_sendUrg_of_inactive
  emit_sentObl_nonStream reopenOkUntimed_snoc_sent_opened emitAuxNil emitBaseKeptObs
  emit_obs_kept_base sentCore_four_not_tw reopenKept_of_emit rowPathCong_after_emit
  rowSackCong_after_emit RowEmitStepResidual RowEmitResidual rowEmitInputs_of_residual
  timer_row_emit_of_residual recordsInv_after_emit)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

/-! ## Section 6: `ValidTraceUntimed`, `SentEndpointObl`, Minimal Residual, & Assembly (`ValidSentAndMinimalResidual`) -/

section ValidSentAndMinimalResidual

/-- **100% unconditional `IsnClockOk`** for `tcpLocalConfigOf`'s 250 counts/ms ISN clock. -/
theorem isnClockOk_tcp (rb : Usize) (key : Std.Array U8 32#usize) :
    IsnClockOk (tcpLocalConfigOf rb key).isnClock 0 := by
  refine ⟨by decide, fun t₁ t₂ h => ?_, fun t₁ t₂ h => ?_⟩
  · change 250 * t₁ < 250 * t₂; omega
  · change let counts := 250 * t₂ - 250 * t₁
      let ideal := isnCountsPerMs * (t₂ - t₁)
      counts * 1000000 ≤ ideal * 1000000 + 1000000 + 0 * ideal ∧
      ideal * 1000000 ≤ counts * 1000000 + 1000000 + 0 * ideal
    have hrate : isnCountsPerMs = 250 := rfl
    have heq : 250 * t₂ - 250 * t₁ = 250 * (t₂ - t₁) := by omega
    rw [hrate]; dsimp only; rw [heq]; omega

/-- **`RowEmitStepResidual.valid_sent` producer** via `TcpLayerTopTimersSendRfc.validTraceUntimed_snoc_sent`:
auto-discharges `ConnectionPortsOk`, `maxSndWndCap = none`, `TimesOk`, `IsnClockOk`,
`ended = false`, `pendingAbort = false`, and `¬ (lastAck ∧ ourFinAcked)`, isolating ONLY
`TsClockOk`, `IsnKeyedOk`, `ackAllowance` credit, `AgreedOk`, `TIME-WAIT` non-expiry, and `SendOk`. -/
theorem valid_sent_of_minimal {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} {tx : Tx} {more : SendMore}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hvu0 : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key
      (rowNet row.ends.network) 0 inc.agreed inc.proto)
    (hports0 : ∀ y ∈ inc.proto.filterMap (fun e => match e with
        | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
        | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
        | _ => none),
      y = (tx.seg.header.srcPort, tx.seg.header.dstPort))
    (ht : ∀ ev ∈ inc.proto, ev.time ≤ tx.t)
    (hts : (txs (inc.proto ++ [.sent tx])).any
        (fun t => t.seg.tsValues.any (fun q => !t.seg.header.flags.rst || q.1 != 0)) = true →
      TsClockOk (tcpLocalConfigOf config.receive_bytes key).clock 0
        (bytesSent (inc.proto ++ [.sent tx])) mslMs)
    (hack_allow : bareAck inc.agreed inc.proto tx.seg = true →
      windowUpdate inc.agreed inc.proto tx.seg = false →
      0 < (ackAllowance inc.agreed inc.proto).1)
    (hag' : AgreedOk (rowNet row.ends.network).version
      (tcpLocalConfigOf config.receive_bytes key).rcvShiftWanted (inc.proto ++ [.sent tx]) inc.agreed)
    (hntw : timeWait inc.agreed inc.proto = true → tx.t < twAnchor inc.agreed inc.proto + 2 * mslMs)
    (hsend : SendOk (rowNet row.ends.network) (tcpLocalConfigOf config.receive_bytes key)
      inc.agreed inc.proto tx) :
    ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key (rowNet row.ends.network) 0
      inc.agreed (proj (entries inc.log ++ [Entry.sent tx more])) := by
  rw [TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent]
  have hnla : ¬ (lastAck inc.agreed inc.proto = true ∧ ourFinAcked inc.agreed inc.proto = true) := by
    rintro ⟨hla, hofa⟩
    obtain ⟨_, _, h1, h2⟩ := hrm0.state_sync hft
    rw [hla] at h1; rw [hofa] at h2
    cases hs : row.state <;> simp [hs] at h1 h2
  exact TcpLayerTopTimersSendRfc.validTraceUntimed_snoc_sent
    (tcpLocalConfigOf config.receive_bytes) key (rowNet row.ends.network) 0
    inc.agreed inc.proto tx hvu0 hports0
    (fun _ h => by cases h) ht hts
    (fun _ => ⟨isnClockOk_tcp config.receive_bytes key,
      TcpLayerTopTimersRowEmitActive.isnKeyedOk_tcp config.receive_bytes⟩)
    hack_allow hag' hrm0.not_ended hrm0.not_pending_abort hnla
    (fun ⟨htw, hge⟩ => absurd hge (Nat.not_le.mpr (hntw htw)))
    hsend

/-- Stream-specific `SentEndpointObl` clauses isolated when `streamSend = true`
(every non-stream send discharges 19 of 22 `SentEndpointObl` fields automatically via
`emit_sentObl_nonStream`, and even on stream sends `open_local_addr`, `open_source_sel`,
`ipFields_new`, `locAddr_new`, and `finAfter_new` are auto-discharged!). -/
structure EmitStreamOblResidual {M : Type} (net : Network) (lcfg : LocalConfig)
    (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry M)) (x : Tx) (m : SendMore) : Prop where
  retxTim_new :
    let q := proj tr
    fastRetransmit a tr x = false →
    ∀ y, retransmits a q x.seg y = true →
      ((lossEpisode a tr).1.isSome = true ∧ episodeRetransmitted a tr y = false ∧
        (sackIsLost a tr y = true ∨
         (x.seg.firstDataSeq = (sndState a q).una ∧
           (3 ≤ dupAcks a tr ∨
            ∃ j r m', j < tr.length ∧ tr[j]? = some (.received r m') ∧
              (lossEpisode a (tr.take j)).1.isSome = true ∧
              acksNew a (proj (tr.take j)) r = true ∧
              (sndState a (proj (tr.take (j + 1)))).una = (sndState a q).una)))) ∨
      (∃ t0 r0, lastSend cfg.rto a tr y = some (t0, r0) ∧ (t0 : Rat) + r0 ≤ x.t ∧
        (isProbe a q x.seg = false →
          ∃ k e, k < tr.length ∧ tr[k]? = some e ∧ t0 ≤ e.time ∧
            (match e with | .timerExpired _ => True | _ => False) ∧
            ∀ j, k < j → j < tr.length → ∀ s m', tr[j]? = some (.sent s m') →
              occupies s.seg y = false ∨ streamSend a (proj (tr.take j)) s.seg = false)) ∨
      (∃ j t n, tr[j]? = some (.wire (.pathMtuReduced t n)) ∧
        inResponse tr j tr.length = true ∧
        ∃ s, lastTxOf a tr y = some s ∧ n < s.bytes.length + s.loc.ipOptionSize)
  timResend_new :
    ∀ i t, i < tr.length → tr[i]? = some (.timerExpired t) →
      earliestOutstanding a (proj (tr.take i)) ≠ none →
      let nxt₀ := (sndState a (proj (tr.take i))).nxt
      (rxs (proj (tr.take i))).any (fun r => !r.seg.sackValues.isEmpty) = true →
      (∀ k, i < k → k < tr.length → ∀ r m', tr[k]? = some (.received r m') →
        r.d.action = .process → r.seg.sackValues = []) →
      lt32 (sndState a (proj tr)).una nxt₀ = true →
      x.seg.data ≠ [] →
      retransmits a (proj tr) x.seg x.seg.firstDataSeq = true →
      ∀ z, inRange32 (sndState a (proj tr)).una
          (x.seg.firstDataSeq - (sndState a (proj tr)).una).toNat z = true →
        ∃ k y n, i < k ∧ k < tr.length ∧ tr[k]? = some (.sent y n) ∧
          streamSend a (proj (tr.take k)) y.seg = true ∧ occupies y.seg z = true
  r1_ok : R1Ok cfg a (tr ++ [Entry.sent x m])
  r2_new :
    ∀ y, occupies x.seg y = true →
      outstanding (sndState a (proj tr)) y = true →
      ∀ r2, (thresholds cfg a tr y).2 = some r2 →
        (match r2 with
         | .count n => (effectiveTransmissions a tr y).1 < n
         | .elapsed _ | .timeouts _ | .timeoutsAndElapsed _ _ | .both _ _ => reached a tr y x.t r2 = false) ∨
        probesAnswered a (proj tr) = true
  congRec_new_tim :
    ∀ i t, i < tr.length → tr[i]? = some (.timerExpired t) →
      established a (proj (tr.take i)) = true →
      (congestionNow (tr.take i)).isSome = true →
      earliestOutstanding a (proj (tr.take i)) ≠ none →
      x.seg.data ≠ [] →
      ∃ k t' c, i < k ∧ k < tr.length ∧ tr[k]? = some (.congestion t' c) ∧
        c.cwnd ≤ c.smss ∧
        (resentByTimer a (tr.take i) = false →
          c.ssthresh ≤ lossThresholdFor (cubicOn (tr.take i)) (flightSize a (proj (tr.take i))) c.smss)
  congRec_new_ack :
    ∀ i r m', i < tr.length → tr[i]? = some (.received r m') →
      acksNew a (proj (tr.take i)) r = true →
      inRecovery a (tr.take i) = true →
      (lossEpisode a (tr.take i)).1.isNone = true →
      ∀ pc, congestionNow (tr.take i) = some pc →
      x.seg.data ≠ [] →
      ∃ k t c, i < k ∧ k < tr.length ∧ tr[k]? = some (.congestion t c) ∧
        c.cwnd ≤ pc.ssthresh
  congRec_new_pmtu :
    ∀ i t limit, i < tr.length → tr[i]? = some (.wire (.pathMtuReduced t limit)) →
      ∀ pc, congestionNow (tr.take i) = some pc →
      smssCap lcfg net a (tr.take (i + 1)) < pc.smss →
      x.seg.data ≠ [] →
      ∃ k t' c, i < k ∧ k < tr.length ∧ tr[k]? = some (.congestion t' c)
  cwndBnd_new :
    let p := proj tr
    let st := sndState a p
    x.seg.data ≠ [] → established a p = true →
    ∃ c, congestionNow tr = some c ∧ x.seg.data.length ≤ c.smss ∧
      (firstDataAcked a p = false → recoveryEntered a tr = false → 0 < newOctets a p x.seg →
        let iwSegs := if synLost p then 1 else initialWindowSegments c.smss
        (((withPrefix p).filter fun q => match q.2 with
          | .sent t => established a q.1 && streamSend a q.1 t.seg && 0 < newOctets a q.1 t.seg
          | _ => false).length) < iwSegs) ∧
      let sackUsed := (rxs p).any (fun r => !r.seg.sackValues.isEmpty) || sackAgreed p
      let limited := decide (1 ≤ dupAcks a tr ∧ dupAcks a tr ≤ 2) && !inRecovery a tr &&
        (!sackUsed || newSackInfo p)
      let rwnd := ((peerAckWindow a p).map (·.2)).getD 0
      ∀ i < x.seg.data.length,
        let y := x.seg.firstDataSeq + UInt32.ofNat i
        (y - st.una).toNat < min c.cwnd rwnd ∨
        (rwnd = 0 ∧ (y - st.una).toNat = 0) ∨
        (sentBefore a p y = true ∧ OrigInWindow a p y ∧ (y - st.una).toNat < c.cwnd) ∨
        (limited = true ∧ sentBefore a p y = false ∧ (y - st.una).toNat < c.cwnd + 2 * c.smss ∧
          (y - st.una).toNat < rwnd)
  eceTim_new :
    ∀ i r m', i < tr.length → tr[i]? = some (.received r m') → r.d.action = .process →
      r.seg.header.flags.ece = true → ecnMayMark (proj (tr.take i)) = true →
      reducedThisWindow a (tr.take i) = false →
      ∀ c, congestionNow (tr.take i) = some c → c.cwnd ≤ c.smss →
      0 < newOctets a (proj tr) x.seg →
      ∃ k t, i < k ∧ k < tr.length ∧ tr[k]? = some (.timerExpired t) ∧
        (r.t : Rat) + rtoAtReaction cfg.rto a tr i ≤ (t : Rat)
  ecnResp_new :
    ∀ i r m' pc, i < tr.length → tr[i]? = some (.received r m') → r.d.action = .process →
      r.seg.header.flags.ece = true → established a (proj (tr.take i)) = true →
      ecnMayMark (proj (tr.take i)) = true → congestionNow (tr.take i) = some pc →
      reducedThisWindow a (tr.take i) = false →
      x.seg.data ≠ [] →
      ∃ k t c, i < k ∧ k < tr.length ∧ tr[k]? = some (.congestion t c) ∧
        c.cwnd ≤ (if cubicOn (tr.take i) then max (7 * flightSize a (proj (tr.take i)) / 10) c.smss
          else max (pc.cwnd / 2) c.smss) ∧
        c.ssthresh ≤ lossThresholdFor (cubicOn (tr.take i)) (flightSize a (proj (tr.take i))) c.smss
  cwndRed_new_cong :
    ∀ i t c pc, i < tr.length → tr[i]? = some (.congestion t c) →
      congestionNow (tr.take i) = some pc → c.cwnd < pc.cwnd →
      isRecoveryDeflation a (tr.take i) = false → ectEver (proj (tr.take i)) = true →
      x.seg.header.flags.syn = false → newData a (proj tr) x.seg = true →
      isProbe a (proj tr) x.seg = false →
      ∃ k t', i < k ∧ k < tr.length ∧ tr[k]? = some (.wire (.cwndReduced t'))
  cwndRed_new_tim :
    ∀ i t, i < tr.length → tr[i]? = some (.timerExpired t) →
      established a (proj (tr.take i)) = true → ectEver (proj (tr.take i)) = true →
      x.seg.header.flags.syn = false → newData a (proj tr) x.seg = true →
      isProbe a (proj tr) x.seg = false →
      ∃ k t', i < k ∧ k < tr.length ∧ tr[k]? = some (.wire (.cwndReduced t'))
  cwndRed_new_ece :
    ∀ i r m' pc, i < tr.length → tr[i]? = some (.received r m') → r.d.action = .process →
      r.seg.header.flags.ece = true → established a (proj (tr.take i)) = true →
      ecnMayMark (proj (tr.take i)) = true → ectEver (proj (tr.take i)) = true →
      congestionNow (tr.take i) = some pc →
      pc.cwnd ≤ pc.smss → reducedThisWindow a (tr.take i) = false →
      x.seg.header.flags.syn = false → newData a (proj tr) x.seg = true →
      isProbe a (proj tr) x.seg = false →
      ∃ k t', i < k ∧ k < tr.length ∧ tr[k]? = some (.wire (.cwndReduced t'))
  open_refused :
    ∀ i t l b r e, i < tr.length → tr[i]? = some (.refused t (.openActive l b r) e) →
      (b = true ∨ net.remoteInvalid = true) →
      x.seg.isInitialSyn = true →
      ∃ k t' l' b' r', k < tr.length ∧ tr[k]? = some (.user t' (.openActive l' b' r'))
  push_new :
    cfg.pushFlags = false →
    0 < newOctets a (proj tr) x.seg →
    queued a (tr ++ [Entry.sent x m]) = 0 →
    x.seg.header.flags.psh = true
  recovery_round_ok : RecoveryRoundOk a (tr ++ [Entry.sent x m]) cfg.rto
  lossRec7_ok :
    ∀ i s n ep r, (tr ++ [Entry.sent x m])[i]? = some (.sent s n) →
      streamSend a (proj ((tr ++ [Entry.sent x m]).take i)) s.seg = true →
      (lossEpisode a ((tr ++ [Entry.sent x m]).take i)).1 = some ep →
      minRttSample ((tr ++ [Entry.sent x m]).take i) = some r →
      (((List.range (tr ++ [Entry.sent x m]).length).filter fun k =>
        decide (i ≤ k) &&
        match (tr ++ [Entry.sent x m])[k]? with
        | some (Entry.sent w _) =>
            decide (w.t < s.t + r) &&
            streamSend a (proj ((tr ++ [Entry.sent x m]).take k)) w.seg &&
              decide (0 < w.seg.segLen) &&
              (lossEpisode a ((tr ++ [Entry.sent x m]).take k)).1.isSome
        | _ => false).length ≤ max (ep.segments / 2) 1)
  sendData_new :
    let p := proj tr
    ∀ i < x.seg.data.length, sentBefore a p (x.seg.firstDataSeq + UInt32.ofNat i) = false →
      (sendStream tr)[sentNew a tr + newIndex a p x.seg i]? = some (x.seg.data.getD i 0)
  first_syn_isn :
    x.seg.header.flags.syn = true → (sndState a (proj tr)).iss = none →
      x.seg.header.seq = UInt32.ofNat (lcfg.isnClock x.t +
        lcfg.isnOffset net x.seg.header.srcPort x.seg.header.dstPort)

/-- **Per-arm `SentEndpointObl` producer**:
* on non-stream sends (`streamSend = false`, covering pure ACK and keep-alive), calls
  `emit_sentObl_nonStream` directly (discharging 19/22 fields automatically);
* on stream sends (`streamSend = true`), auto-discharges `open_local_addr`, `open_source_sel`,
  `ipFields_new`, `locAddr_new`, `finAfter_new` (via `emit_finAfter_obl`), non-first-SYN
  `isn_new` (via `emit_isn_non_first_syn`), and inactive `sendUrg_new` (via
  `emit_sendUrg_of_inactive`)! -/
theorem sent_obl_of_minimal {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {pl : output.Plan} {tx : Tx}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hfinOk : TcpLayerSegmentFin.FinOk row pl)
    (hseq_le_max : pl.seq.val ≤ row.incarnation.send.max.val)
    (hbuf_lt : pl.flags.val.testBit 0 = true → row.send_buffer.len.val < 2147483648)
    (hnet : network inc.pair = some (rowNet row.ends.network))
    (hloc : tx.loc = emitSendLocal inc.agreed inc.proto row pl.seq tx.seg)
    (hno_rst : tx.seg.header.flags.rst = false)
    (hseq : tx.seg.header.seq = UInt32.ofNat pl.seq.val)
    (hdlen : tx.seg.data.length = pl.text.val)
    (hsyn_bit : tx.seg.header.flags.syn = pl.flags.val.testBit 1)
    (hfin_bit : tx.seg.header.flags.fin = pl.flags.val.testBit 0)
    (hR1 : R1Ok tcpEndpointConfig inc.agreed (entries inc.log))
    (hLR : LossRecoveryOk inc.agreed (entries inc.log) tcpEndpointConfig.rto)
    (hno_wild : ∀ t b r, Entry.user t (.openActive none b r) ∉ entries inc.log)
    (hroute_free : userRoute (entries inc.log) = none ∧ returnRoutes (entries inc.log) = [])
    (hloc_cons :
      (∀ i y n, i < (entries inc.log).length → (entries inc.log)[i]? = some (.sent y n) →
        n.localAddress = (rowNet row.ends.network).localAddress) ∧
      (∀ i y n, i < (entries inc.log).length → (entries inc.log)[i]? = some (.received y n) →
        n.localAddress = (rowNet row.ends.network).localAddress))
    (hfin_cursor : tx.seg.header.flags.fin = true →
      row.incarnation.send.iss.val < row.incarnation.send.una.val ∨
      (pl.text.val = 0 ∧ row.send_buffer.len.val = 0 ∧
        textStart row ≤ row.incarnation.send.max.val))
    (hka : keepAliveForm (sndState inc.agreed inc.proto) tx.seg = true →
      (keepAliveNow tcpEndpointConfig (entries inc.log)).1 = true ∧
      (∀ r, ((rxs inc.proto).filter (fun r => r.d.action == .process)).getLast? = some r →
        r.t + (keepAliveNow tcpEndpointConfig (entries inc.log)).2 ≤ tx.t) ∧
      ∀ tk, lastKeepAliveTime inc.agreed inc.proto = some tk →
        (tk : Rat) + (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto ≤ (tx.t : Rat))
    (hwu : bareAck inc.agreed inc.proto tx.seg = true →
      windowUpdate inc.agreed inc.proto tx.seg = true →
      (ackAllowance inc.agreed inc.proto).1 = 0 →
      ∀ j t n, j < (entries inc.log).length → (entries inc.log)[j]? = some (.sent t n) →
        t.seg.header.flags.ack = true → t.seg.header.flags.syn = false →
        t.seg.header.flags.rst = false →
        (∀ k, j < k → k < (entries inc.log).length → ∀ y o, (entries inc.log)[k]? = some (.sent y o) →
          !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst)) →
        (receivedStream ((entries inc.log).take j)).length < (receivedStream (entries inc.log)).length)
    (hurg_active : row.incarnation.send_cold.urgent_active = true →
      tx.seg.header.flags.rst = false → tx.seg.header.flags.syn = false →
      keepAliveForm (sndState inc.agreed inc.proto) tx.seg = false →
      ∀ iss, (sndState inc.agreed inc.proto).iss = some iss →
        match urgentEndOffset (entries inc.log) with
        | none => tx.loc.sndUp = none
        | some off =>
          let segOff := segStreamOffset inc.agreed inc.proto tx.seg.header.seq
          if ackedStreamOffset inc.agreed inc.proto < off ∧ segOff < off then
            if off - segOff < 2 ^ 31 then tx.loc.sndUp = some (iss + 1 + UInt32.ofNat off)
            else
              ∃ up, tx.loc.sndUp = some up ∧
                lt32 tx.seg.header.seq up = true ∧ 65536 ≤ (up - tx.seg.header.seq).toNat
          else tx.loc.sndUp = none)
    (hstream_obl : streamSend inc.agreed inc.proto tx.seg = true →
      EmitStreamOblResidual (rowNet row.ends.network) (tcpLocalConfigOf config.receive_bytes key)
        tcpEndpointConfig inc.agreed (entries inc.log) tx (rowSendMore row inc.pair)) :
    SentEndpointObl (rowNet row.ends.network) (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (entries inc.log) tx (rowSendMore row inc.pair) := by
  have hopen_loc := emit_open_local_addr row inc.pair (rowNet row.ends.network) hnet
  have hipf := emit_ipFields_of_routeFree hrm0 ⟨hroute_free.2, hroute_free.1⟩
  have hlocAddr := emit_locAddr_of_consistent row inc.pair (rowNet row.ends.network)
    (entries inc.log) hnet hloc_cons.1 hloc_cons.2
  have hurg : tx.seg.header.flags.rst = false → tx.seg.header.flags.syn = false →
      keepAliveForm (sndState inc.agreed inc.proto) tx.seg = false →
      ∀ iss, (sndState inc.agreed inc.proto).iss = some iss →
        match urgentEndOffset (entries inc.log) with
        | none => tx.loc.sndUp = none
        | some off =>
          let segOff := segStreamOffset inc.agreed inc.proto tx.seg.header.seq
          if ackedStreamOffset inc.agreed inc.proto < off ∧ segOff < off then
            if off - segOff < 2 ^ 31 then tx.loc.sndUp = some (iss + 1 + UInt32.ofNat off)
            else
              ∃ up, tx.loc.sndUp = some up ∧
                lt32 tx.seg.header.seq up = true ∧ 65536 ≤ (up - tx.seg.header.seq).toNat
          else tx.loc.sndUp = none := by
    cases hua : row.incarnation.send_cold.urgent_active
    · exact emit_sendUrg_of_inactive hft hrm0 hua hloc
    · exact hurg_active hua
  by_cases hs : streamSend inc.agreed inc.proto tx.seg = true
  · have hso := hstream_obl hs
    exact
      { retxTim_new := hso.retxTim_new
        timResend_new := hso.timResend_new
        r1_ok := hso.r1_ok
        r2_new := fun _ => hso.r2_new
        keepAlive_new := hka
        congRec_new_tim := fun i t hi ht he hc ho _ hd => hso.congRec_new_tim i t hi ht he hc ho hd
        congRec_new_ack := fun i r m' hi hr ha hir hln pc hpc _ hd => hso.congRec_new_ack i r m' hi hr ha hir hln pc hpc hd
        congRec_new_pmtu := fun i t lim hi hp pc hpc hlt _ hd => hso.congRec_new_pmtu i t lim hi hp pc hpc hlt hd
        cwndBnd_new := fun _ hd he => hso.cwndBnd_new hd he
        eceTim_new := hso.eceTim_new
        ecnResp_new := fun i r m' pc hi hr hp hece he hm hpc hnr _ hd =>
          hso.ecnResp_new i r m' pc hi hr hp hece he hm hpc hnr hd
        cwndRed_new_cong := hso.cwndRed_new_cong
        cwndRed_new_tim := hso.cwndRed_new_tim
        cwndRed_new_ece := hso.cwndRed_new_ece
        sendUrg_new := hurg
        winUpd_new := hwu
        open_local_addr := hopen_loc
        open_source_sel := emit_open_source_sel_of_no_wildcard (rowNet row.ends.network)
          (entries inc.log) tx (rowSendMore row inc.pair) hno_wild
        open_refused := hso.open_refused
        push_new := hso.push_new
        ipFields_new := hipf
        recovery_round_ok := hso.recovery_round_ok
        lossRec7_ok := hso.lossRec7_ok
        locAddr_new := hlocAddr
        sendData_new := fun _ => hso.sendData_new
        isn_new := fun hsyn hiss => hso.first_syn_isn hsyn hiss
        finAfter_new := fun hfin hrst =>
          emit_finAfter_obl hft hrm0 hfinOk hseq_le_max (hbuf_lt (hfin_bit.symm.trans hfin))
            hseq hdlen hsyn_bit hfin_bit (hfin_cursor hfin) hfin hrst }
  · have hns : streamSend inc.agreed inc.proto tx.seg = false := Bool.eq_false_iff.mpr hs
    exact emit_sentObl_nonStream (rowNet row.ends.network) (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (entries inc.log) tx (rowSendMore row inc.pair)
      hns hno_rst hR1 hLR hopen_loc hno_wild hipf hlocAddr hka hwu hurg

/-- `hfin_cursor` of an emitted segment with the FIN bit: either our SYN is
acknowledged, or (SND.UNA = ISS) no text is queued or planned and the text start
ISS + 1 is at or below SND.MAX. At SND.UNA = ISS the row is SYN-SENT, SYN-RECEIVED,
FIN-WAIT-1 or CLOSING (`RowsInv.syn_una_iss_sync`); SYN-SENT plans no FIN
(`PlanFlagFacts.synSent_only`); the send buffer is empty in SYN-RECEIVED (`hsr`), in
FIN-WAIT-1 (`RowMatchesInc.syn_unacked_no_text`) and in CLOSING
(`RowReads.closing_no_text`), so `FinOk` leaves no text. A queued FIN goes at
SND.NXT, past ISS (`PlanFlagFacts.fin_queued_at_next`); a sent FIN goes again at its
own position (`hres`), which is the text start (`slot_wf`); either way at or below
SND.MAX (`seq_le_max`). -/
theorem emitStep_hfin_cursor {B E : Type} {row : conn.Conn B E} {pl : output.Plan}
    (hff : PlanFlagFacts row pl)
    (hfinOk : TcpLayerSegmentFin.FinOk row pl)
    (hseq_max : pl.seq.val ≤ row.incarnation.send.max.val)
    (hiss_una : row.send.iss.val ≤ row.send.una.val)
    (huna_nxt : row.send.una.val ≤ row.send.next.val)
    (hfin_at : ∀ at' : U64, row.send.fin = conn.Fin.Sent at' →
      row.send.una.val ≤ at'.val → at'.val = textStart row + row.send_buffer.len.val)
    (hsync : row.send.una = row.send.iss →
      row.state = .SynSent ∨ row.state = .SynReceived ∨ row.state = .FinWait1 ∨
        row.state = .Closing)
    (hsr : row.state = .SynReceived → row.send.una = row.send.iss →
      pl.flags.val.testBit 0 = true → row.send_buffer.len = 0#usize)
    (hfw : row.state = .FinWait1 → row.send.una = row.send.iss →
      row.send_buffer.len = 0#usize)
    (hcl : TcpLayerTopRowReads.ClosingNoText row)
    (hres : ∀ at0, row.incarnation.send.fin = conn.Fin.Sent at0 →
      pl.flags.val.testBit 0 = true → pl.seq.val + pl.text.val = at0.val) :
    pl.flags.val.testBit 0 = true →
    row.incarnation.send.iss.val < row.incarnation.send.una.val ∨
    (pl.text.val = 0 ∧ row.send_buffer.len.val = 0 ∧
      textStart row ≤ pl.seq.val ∧ pl.seq.val ≤ row.incarnation.send.max.val) := by
  intro hbit
  by_cases hu : row.send.una = row.send.iss
  · right
    have huv : row.send.una.val = row.send.iss.val := congrArg UScalar.val hu
    have hlen : row.send_buffer.len = 0#usize := by
      rcases hsync hu with h | h | h | h
      · have h0 := (hff.synSent_only h).2.1
        rw [h0] at hbit; cases hbit
      · exact hsr h hu hbit
      · exact hfw h hu
      · exact hcl h hu
    have hlenv : row.send_buffer.len.val = 0 := by rw [hlen]; rfl
    obtain ⟨hnone, -, huna_seq, -, hpos⟩ := hfinOk hbit
    have huna_seq' : row.send.una.val ≤ pl.seq.val := huna_seq
    have htext : pl.text.val = 0 := by
      by_contra hne
      have h1 : pl.seq.val + pl.text.val ≤ row.send.una.val + row.send_buffer.len.val :=
        hpos (Nat.pos_of_ne_zero hne)
      omega
    have hiss_seq : row.send.iss.val + 1 ≤ pl.seq.val := by
      cases hf : row.incarnation.send.fin with
      | None => exact absurd hf hnone
      | Queued =>
        obtain ⟨hseq, hne⟩ := hff.fin_queued_at_next hbit hf
        have hseqv : pl.seq.val = row.send.next.val := by rw [hseq]
        have hne' : row.send.next.val ≠ row.send.iss.val := fun h =>
          hne (UScalar.eq_of_val_eq h)
        omega
      | Sent at0 =>
        have h1 := hres at0 hf hbit
        have h2 := hfin_at at0 hf (by omega)
        unfold textStart at h2
        omega
    refine ⟨htext, hlenv, ?_, hseq_max⟩
    unfold textStart
    show max row.send.una.val (row.send.iss.val + 1) ≤ pl.seq.val
    omega
  · left
    have hne : row.send.una.val ≠ row.send.iss.val := fun h => hu (UScalar.eq_of_val_eq h)
    show row.send.iss.val < row.send.una.val
    omega

/-- **Ultra-minimal per-step residual** after discharging `PlanFlagFacts`/`no_rst_bit`, `SentPost`,
`ChangedRows`, `ChangedNotBefore`, `ChangedDue`, 45/62 `RowMatchesInc` fields (via
`rowMatchesInc_frame`), `write_syn_ack_ts_iff` + retransmitted `<SYN,ACK>`, `IncReopens`
(non-reopened and non-first-SYN), `IsnClockOk`, `ValidTraceUntimed` scaffolding, and
non-stream + stream-header `SentEndpointObl` fields! -/
structure RowEmitMinimalStep {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    (s' s'' : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg))
    (l : List (CallsEv Msg)) (at_ : Usize) (row row' : conn.Conn Bf Rn)
    (init : List (Inc Msg)) (inc : Inc Msg)
    (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (out' : Slice U8) (seg : TcpProtoSpec.Segment) (end1 : U64) : Prop where
  -- 1. Planner / wire bit facts not yet carried by `RowEmitInputs`:
  win_le : seg.header.flags.ack = true →
    (if seg.isSyn then seg.header.window.toNat
     else seg.header.window.toNat * 2 ^ rcvShiftNow inc.agreed inc.proto) ≤
      row'.incarnation.recv.edge.val - row.incarnation.recv.next.val
  seq_ge : row.incarnation.send.una.val ≤ s'.built.plan.seq.val ∨
    s'.built.plan.seq.val + 1 = row.incarnation.send.una.val
  sr_fin_buf : row.state = .SynReceived → row.send.una = row.send.iss →
    s'.built.plan.flags.val.testBit 0 = true → row.send_buffer.len = 0#usize
  fin_resent_at : ∀ at0, row.incarnation.send.fin = conn.Fin.Sent at0 →
    s'.built.plan.flags.val.testBit 0 = true →
    s'.built.plan.seq.val + s'.built.plan.text.val = at0.val
  early_fin_bound : row.recv_cold.early_fin = seq.FAR ∨ row.recv_cold.early_fin.val < row.recv.edge.val
  send_buf_lt : ∀ at' : U64, row.send.fin = conn.Fin.Sent at' → row.send.una.val ≤ at'.val →
    row.send_buffer.len.val < 2147483648
  -- 2. Crisp `ChangedRows` / `ChangedDue` side conditions:
  send_ceiling : row.send.max.val < end1.val →
    end1.val < seq.LIMIT.val ∧ end1.val - row.send.una.val ≤ 1073741826
  closing_no_queued : row.state = .Closing → row.send.una = row.send.iss →
    row.send.fin ≠ conn.Fin.Queued
  unacked_rx_le :
    (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8 →
    ∀ idx rx q, idx < inc.proto.length →
      inc.proto[idx]? = some (.received rx) →
      TcpProtoSpec.needsAck inc.agreed (inc.proto.take idx) rx = true →
      TcpProtoSpec.receiveArrival inc.agreed (inc.proto.take idx)
        (TcpProtoSpec.receiveState inc.agreed (inc.proto.take idx)) rx = some q →
      (∀ k t, idx < k → k < inc.proto.length → inc.proto[k]? = some (.sent t) →
        TcpProtoSpec.acksRx inc.agreed (inc.proto.take idx) rx t = false) →
      le32 q.next (UInt32.ofNat row.incarnation.recv.next.val) = true
  -- 4. First passive `<SYN,ACK>` / reopen initial `<SYN>` clauses:
  hprev_syn_ack_ts : ∀ first, (txs inc.proto).find? (fun u => u.seg.isSynAck) = some first →
    (!first.seg.tsValues.isEmpty) = inc.agreed.tsOk
  hfirst_syn_ack_ts : (txs inc.proto).find? (fun u => u.seg.isSynAck) = none →
    seg.isSynAck = true → (ourSyns inc.proto).any (·.isInitialSyn) = false →
    ∀ syn, peerInitialSyn inc.proto = some syn →
      inc.agreed.tsOk = (passiveSynOffer inc.agreed (entries inc.log) inc.start.isReopened && !syn.tsValues.isEmpty)
  -- 5. Irreducible `ValidTraceUntimed` core:
  hts_clock :
    let tx : Tx :=
      { t := s'.clock.val, seg := seg, bytes := tcpOcts out'.val,
        ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1)),
        dontFragment := true, loc := emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg }
    (txs (inc.proto ++ [.sent tx])).any
      (fun t => t.seg.tsValues.any (fun q => !t.seg.header.flags.rst || q.1 != 0)) = true →
    TsClockOk (tcpLocalConfigOf config.receive_bytes key).clock 0
      (bytesSent (inc.proto ++ [.sent tx])) mslMs
  hack_allow : bareAck inc.agreed inc.proto seg = true →
    windowUpdate inc.agreed inc.proto seg = false →
    0 < (ackAllowance inc.agreed inc.proto).1
  hag' :
    let tx : Tx :=
      { t := s'.clock.val, seg := seg, bytes := tcpOcts out'.val,
        ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1)),
        dontFragment := true, loc := emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg }
    AgreedOk (rowNet row.ends.network).version
      (tcpLocalConfigOf config.receive_bytes key).rcvShiftWanted (inc.proto ++ [.sent tx]) inc.agreed
  hntw : timeWait inc.agreed inc.proto = true → s'.clock.val < twAnchor inc.agreed inc.proto + 2 * mslMs
  hsend :
    let tx : Tx :=
      { t := s'.clock.val, seg := seg, bytes := tcpOcts out'.val,
        ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1)),
        dontFragment := true, loc := emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg }
    SendOk (rowNet row.ends.network) (tcpLocalConfigOf config.receive_bytes key)
      inc.agreed inc.proto tx
  -- 6. Irreducible `SentEndpointObl` core (3 non-stream + stream-specific):
  hka : keepAliveForm (sndState inc.agreed inc.proto) seg = true →
    (keepAliveNow tcpEndpointConfig (entries inc.log)).1 = true ∧
    (∀ r, ((rxs inc.proto).filter (fun r => r.d.action == .process)).getLast? = some r →
      r.t + (keepAliveNow tcpEndpointConfig (entries inc.log)).2 ≤ s'.clock.val) ∧
    ∀ tk, lastKeepAliveTime inc.agreed inc.proto = some tk →
      (tk : Rat) + (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto ≤ (s'.clock.val : Rat)
  hwu : bareAck inc.agreed inc.proto seg = true →
    windowUpdate inc.agreed inc.proto seg = true →
    (ackAllowance inc.agreed inc.proto).1 = 0 →
    ∀ j t n, j < (entries inc.log).length → (entries inc.log)[j]? = some (.sent t n) →
      t.seg.header.flags.ack = true → t.seg.header.flags.syn = false →
      t.seg.header.flags.rst = false →
      (∀ k, j < k → k < (entries inc.log).length → ∀ y o, (entries inc.log)[k]? = some (.sent y o) →
        !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst)) →
      (receivedStream ((entries inc.log).take j)).length < (receivedStream (entries inc.log)).length
  hurg_active :
    let loc := emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg
    row.incarnation.send_cold.urgent_active = true →
    seg.header.flags.rst = false → seg.header.flags.syn = false →
    keepAliveForm (sndState inc.agreed inc.proto) seg = false →
    ∀ iss, (sndState inc.agreed inc.proto).iss = some iss →
      match urgentEndOffset (entries inc.log) with
      | none => loc.sndUp = none
      | some off =>
        let segOff := segStreamOffset inc.agreed inc.proto seg.header.seq
        if ackedStreamOffset inc.agreed inc.proto < off ∧ segOff < off then
          if off - segOff < 2 ^ 31 then loc.sndUp = some (iss + 1 + UInt32.ofNat off)
          else
            ∃ up, loc.sndUp = some up ∧
              lt32 seg.header.seq up = true ∧ 65536 ≤ (up - seg.header.seq).toNat
        else loc.sndUp = none
  hstream_obl :
    let tx : Tx :=
      { t := s'.clock.val, seg := seg, bytes := tcpOcts out'.val,
        ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1)),
        dontFragment := true, loc := emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg }
    streamSend inc.agreed inc.proto seg = true →
    EmitStreamOblResidual (rowNet row.ends.network) (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (entries inc.log) tx (rowSendMore row inc.pair)
  -- 7. Irreducible `RowMatchesInc` touched fields (17 of 62; other 45 discharged via `rowMatchesInc_frame`!):
  touched_res :
    let nm := slotRecordId at_ row
    let tx : Tx :=
      { t := s'.clock.val, seg := seg, bytes := tcpOcts out'.val,
        ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1)),
        dontFragment := true, loc := emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg }
    let more := rowSendMore row inc.pair
    let evs := emitCallsEvs nm inc.pair s'.clock.val tx more emitAuxNil
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    EmitTouchedResidual (bufLaw laws) (runsLaw laws) (l ++ evs) nm row' inc2

/-- Host-wide minimal residual quantified over prepared row emit steps. -/
structure RowEmitMinimalResidual {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) : Prop where
  step :
    ∀ {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {at_ : Usize}
      {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
      {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
      {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64},
      let nm := slotRecordId at_ row
      let net := rowNet row.ends.network
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s' cs l →
      NotBeforeInv mem laws s' cs l →
      DueInv mem laws s' cs l →
      SlotSome mem s' at_ row →
      SlotSome mem s'' at_ row' →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s''.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows →
      (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s''.rows j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j) →
      s''.clock = s'.clock →
      s''.reports_owed = s'.reports_owed →
      s''.advice_owed = s'.advice_owed →
      PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len →
      TcpLayerSegmentFin.FinOk row s'.built.plan →
      TcpLayerSegmentFin.PlanTextSpan row s'.built.plan →
      row.now = s'.clock →
      output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built out = ok (true, out') →
      output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok row' →
      SentCorePreserved row row' →
      SentCursor row s'.built.plan row' end1 →
      SentPost (bufLaw laws) row row' s'.built s'.clock end1 →
      cs nm = init ++ [inc] →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc →
      TcpProtoSpec.Encodes net seg (tcpOcts out'.val) →
      seg.header.seq = UInt32.ofNat s'.built.plan.seq.val →
      (seg.header.flags.ack = true → seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val) →
      seg.data.length = s'.built.plan.text.val →
      seg.header.flags.syn = s'.built.plan.flags.val.testBit 1 →
      seg.header.flags.fin = s'.built.plan.flags.val.testBit 0 →
      (∃ h, TcpLayerTopInv.TcpTopRel mem laws config key s' l h) →
      (∃ (s0 : Tcp M Bf Rn Rw Ow) (now0 : U64),
        (tcpTakes mem).LayerInst.prepare s0 now0 = ok (some hd, s')) →
      s'.prepared = .Row at_ →
      RowEmitMinimalStep mem laws config key s' s'' cs l at_ row row' init inc hd out' seg end1

end ValidSentAndMinimalResidual

#print axioms isnClockOk_tcp

#print axioms valid_sent_of_minimal

#print axioms sent_obl_of_minimal

end TcpLayerTopTimersRowEmitResidual

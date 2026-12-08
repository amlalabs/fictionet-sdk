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
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs.End
import TcpLayer.Lemmas.Sack.Newest
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.ClosuresKeptOne
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.EmitObsKeptBase
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowMatchesIncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowSackCongAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.PairMemStateOfTcbsOfFourTuple
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentPostSpec
import TcpLayer.Lemmas.Timers.Send.Endpoint.EndpointTraceUntimedAndNoPendingSnocSent
import TcpLayer.Lemmas.Timers.Send.Endpoint.SentEndpointObl
import TcpLayer.Lemmas.Timers.Send.Rfc

/-! # TcpLayerTopTimersRowEmitResidual: the observers an emit keeps (Obs.Kept) -/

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
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved emitChangedParts rowSendMore emitCallsEvs
  AuxTraceChainOk prepare_row_origin_spec emit_row_exec_spec emit_row_wire_spec)
open TcpLayerTopTimersRowEmitInputs (emitSendLocal emitSendLocal_held_ok
  emitSendLocal_receiveState_snoc emitSendLocal_window_syn emitSendLocal_window_nonSyn
  write_ports_rst_and_data emit_ports_from_pair emit_open_local_addr emit_ipFields_of_routeFree
  emit_ipFields_of_kept emit_open_source_sel_of_no_wildcard emit_locAddr_of_consistent
  emit_finAfter_obl emit_isn_non_first_syn emit_isn_seated_at_clock emit_sendUrg_of_inactive
  emit_sentObl_nonStream reopenOkUntimed_snoc_sent_opened emitAuxNil emitBaseKeptObs
  emit_obs_kept_base sentCore_four_not_tw reopenKept_of_emit rowPathCong_after_emit
  rowSackCong_after_emit recordsInv_after_emit)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

/-! ## Section 4: Extended `Obs.Kept` and `RowMatchesInc` Frame (`TouchedFields`) -/

section TouchedFields

/-- Exact row parts that `output.Conn.sent` may modify (dropping `.congestion` from
`emitChangedParts`, since `SentPost.congestion_eq` proves `row'.congestion = row.congestion`
unconditionally). -/
def emitRealChangedParts : List Part :=
  [.state, .reopenFromTw, .ecnState, .sendNext, .sendMax, .sendFin, .recvEdge, .recvUnack,
   .sendColdTs, .sendColdLoss, .lastAckSent, .ackOwed, .timersAck, .retransState,
   .timersRetransmit, .probesUnanswered, .keepAliveFrom, .keepAliveOwed,
   .probeAnswered, .outstandingSince, .karn, .probeAt, .resend]

/-- Every row part outside `emitRealChangedParts` is unconditionally preserved by `output.Conn.sent`. -/
theorem emitRealChangedParts_same {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {lwB : PoolProofs.Lawful bR bM}
    {row row' : conn.Conn B E} {b : output.Built} {now end1 : U64}
    (hcore : SentCorePreserved row row')
    (hpost : SentPost lwB row row' b now end1) :
    ∀ p : Part, p ∉ emitRealChangedParts → p.Same row row' := by
  intro p hp
  cases p
  case congestion =>
    exact hpost.congestion_eq
  case repair =>
    exact congrArg congestion.Congestion.repair hpost.congestion_eq
  all_goals
    first
    | exact (hp (by decide)).elim
    | exact hcore.same_untouched _ (by decide)

/-- Extended observer groups preserved across `[.entry (.sent tx more)]` (`emitAuxNil`)
on a live row with `emitSendLocal` and `tx.seg.header.flags.rst = false`. -/
def emitAllKeptObs : List Obs :=
  [.names, .awaits, .rxProc, .pfx, .pathRoom,
   .live, .obl, .calls, .rcv, .listenLog, .settingsRead, .closures, .newest, .invalidAckAt]

private theorem awaitingRstClose_snoc_sent (p : List Event) (tx : Tx) :
    awaitingRstClose (p ++ [.sent tx]) = false := by
  simp [awaitingRstClose, lastRxTx]

theorem phase_ne_start_snoc_sent (a : Agreed) (p : List Event) (tx : Tx)
    (hns : phase a p ≠ .start) :
    phase a (p ++ [.sent tx]) ≠ .start := by
  unfold phase at hns ⊢
  rw [TcpLayerTopTimersSendRfc.established_snoc_sent,
    TcpLayerTopTimersSendRfc.peerSyn_snoc_sent, TcpLayerTopTimersSendRfc.ourSyns_snoc_sent]
  by_cases h1 : (established a p || (peerSyn p).isSome && (ourFinSeq (p ++ [.sent tx])).isSome) = true
  · rw [ite_eq_left h1]; intro h; cases h
  · rw [ite_eq_right h1]
    by_cases h2 : (peerSyn p).isSome = true
    · rw [ite_eq_left h2]; intro h; cases h
    · rw [ite_eq_right h2]
      have hps_f : (peerSyn p).isSome = false := Bool.eq_false_iff.mpr h2
      have hest_f : established a p = false := by
        cases he : established a p
        · rfl
        · exact absurd (by simp [he]) h1
      rw [hest_f, hps_f] at hns
      simp only [Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hns
      cases hos : (ourSyns p).isEmpty
      · cases hsyn : tx.seg.isSyn <;> simp [hsyn, hos]
      · rw [hos] at hns; exact absurd rfl hns

private theorem recvOctets_held_subset (a : Agreed) (p : List Event) :
    ∀ h ∈ (recvOctets a p).held,
      ∃ q, receiveState a p = some q ∧ q.queued.contains h.1 = true := by
  induction p using List.reverseRecOn with
  | nil =>
    intro h hm
    simp [recvOctets, withPrefix, withPrefixAux] at hm
  | append_singleton init e ih =>
    intro h hm
    unfold recvOctets at hm
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at hm
    have hrs_eq : receiveState a (init ++ [e]) =
        match e with
        | .received r =>
            (receiveArrival a init (receiveState a init) r).map fun q =>
              { q with queued := r.d.queued,
                       fin := q.fin.filter (fun f => q.finDone || r.d.queued.contains f) }
        | .sent x => (receiveState a init).map fun q =>
            { q with queued := q.queued.filter (fun y => x.loc.held y || q.fin == some y) }
        | _ => receiveState a init := by
      unfold receiveState
      rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      unfold receiveStep
      cases e <;> rfl
    cases e with
    | received r =>
      dsimp only [recvOctetStep] at hm
      cases hq : receiveState a (init ++ [.received r]) with
      | none =>
        rw [hq] at hm
        obtain ⟨q0, hq0, _⟩ := ih h hm
        rw [hrs_eq, hq0] at hq
        simp only [Option.map_eq_none_iff] at hq
        unfold receiveArrival at hq
        exfalso
        cases ht : r.taken <;> simp [ht] at hq
        cases hfd : q0.finDone <;> simp [hfd] at hq
      | some c =>
        rw [hq] at hm
        dsimp only at hm
        exact ⟨c, rfl, (List.mem_filter.mp hm).2⟩
    | sent x =>
      dsimp only [recvOctetStep] at hm
      cases hq : receiveState a (init ++ [.sent x]) with
      | none =>
        rw [hq] at hm
        obtain ⟨q0, hq0, _⟩ := ih h hm
        rw [hrs_eq, hq0] at hq
        cases hq
      | some c =>
        rw [hq] at hm
        dsimp only at hm
        exact ⟨c, rfl, (List.mem_filter.mp hm).2⟩
    | closed _ _ | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _
    | pathProbeRequested _ _ _ | closeRequested _ =>
      dsimp only [recvOctetStep] at hm
      rw [hrs_eq]
      exact ih h hm

theorem recvOctets_snoc_sent_of_eq (a : Agreed) (p : List Event) (tx : Tx)
    (hrs : receiveState a (p ++ [.sent tx]) = receiveState a p) :
    recvOctets a (p ++ [.sent tx]) = recvOctets a p := by
  unfold recvOctets
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only [recvOctetStep]
  rw [hrs]
  cases hq : receiveState a p with
  | none => rfl
  | some q =>
    have hfilt : (recvOctets a p).held.filter (fun h => q.queued.contains h.1) = (recvOctets a p).held := by
      apply List.filter_eq_self.mpr
      intro h hm
      obtain ⟨q', hq', hc⟩ := recvOctets_held_subset a p h hm
      rw [hq] at hq'; obtain rfl := Option.some.inj hq'; exact hc
    change { recvOctets a p with held := (recvOctets a p).held.filter (fun h => q.queued.contains h.1) } =
      recvOctets a p
    rw [hfilt]

private theorem startPrefix_snoc_sent_ne_start (a : Agreed) (l : List (Ev Msg)) (tx : Tx) (more : SendMore)
    (hns : phase a (proj (entries (l ++ [.entry (.sent tx more)]))) ≠ .start) :
    startPrefix a (l ++ [.entry (.sent tx more)]) = startPrefix a l := by
  unfold startPrefix
  have hlen : (l ++ [Ev.entry (Entry.sent tx more)]).length = l.length + 1 := by simp
  rw [hlen, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
  have hlast_f : (phase a (proj (entries ((l ++ [Ev.entry (Entry.sent tx more)]).take (l.length + 1)))) ==
      Phase.start) = false := by
    rw [List.take_of_length_le (by simp)]
    exact beq_false_of_ne hns
  rw [hlast_f]
  simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
  have hcongr : (List.range (l.length + 1)).filter (fun n =>
      phase a (proj (entries ((l ++ [Ev.entry (Entry.sent tx more)]).take n))) == Phase.start) =
      (List.range (l.length + 1)).filter (fun n =>
      phase a (proj (entries (l.take n))) == Phase.start) := by
    apply List.filter_congr
    intro n hn
    have hle : n ≤ l.length := Nat.lt_succ_iff.mp (List.mem_range.mp hn)
    rw [List.take_append_of_le_length hle]
  rw [hcongr]
  have hle_last : (((List.range (l.length + 1)).filter (fun n =>
      phase a (proj (entries (l.take n))) == Phase.start)).getLast?.getD 0) ≤ l.length := by
    cases hgl : ((List.range (l.length + 1)).filter (fun n =>
        phase a (proj (entries (l.take n))) == Phase.start)).getLast? with
    | none => simp
    | some k =>
      have hmem : k ∈ (List.range (l.length + 1)).filter (fun n =>
          phase a (proj (entries (l.take n))) == Phase.start) := List.mem_of_getLast? hgl
      have hk := List.mem_range.mp (List.mem_filter.mp hmem).1
      simp; omega
  exact List.take_append_of_le_length hle_last

theorem listenCarried_snoc_sent_ne_start (a : Agreed) (l : List (Ev Msg))
    (tx : Tx) (more : SendMore)
    (hns : phase a (proj (entries (l ++ [.entry (.sent tx more)]))) ≠ .start) :
    listenCarried a (l ++ [.entry (.sent tx more)]) = listenCarried a l := by
  unfold listenCarried
  rw [startPrefix_snoc_sent_ne_start a l tx more hns]
  dsimp only
  have hlen : (startPrefix a l).length ≤ l.length := by
    unfold startPrefix; simp
  rw [List.drop_append_of_le_length hlen, List.filter_append]
  simp

variable {M Bf Rn Rw Ow : Type}

/-- **Extended `Obs.Kept` proof** for all 11 observer groups in `emitAllKeptObs` across
`emitCallsEvs ... emitAuxNil` and `[.entry (.sent tx more)]`. -/
theorem emit_obs_kept_all
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {at_ : Usize} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} {planSeq : U64} {tx : Tx} {more : SendMore}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hloc : tx.loc = emitSendLocal inc.agreed inc.proto row planSeq tx.seg)
    (hno_rst : tx.seg.header.flags.rst = false)
    (htr0 : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key
      (rowNet row.ends.network) 0 tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened)
    (ht_le : ∀ y ∈ entries inc.log, y.time ≤ tx.t)
    (hvu' : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key
      (rowNet row.ends.network) 0 inc.agreed (inc.proto ++ [.sent tx]))
    (hobl : SentEndpointObl (rowNet row.ends.network) (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (entries inc.log) tx more inc.start.isReopened)
    (hsyn_ack_ts : tx.seg.isSynAck = true → (ourSyns inc.proto).any (·.isInitialSyn) = false →
      ∀ syn, peerInitialSyn inc.proto = some syn →
        (!tx.seg.tsValues.isEmpty) =
          (match (txs inc.proto).find? (fun u => u.seg.isSynAck) with
           | some first => !first.seg.tsValues.isEmpty
           | none => passiveSynOffer inc.agreed (entries inc.log) inc.start.isReopened &&
               !syn.tsValues.isEmpty))
    (opened : tx.seg.isInitialSyn = true → openedActively (entries inc.log) = true) :
    let nm := slotRecordId at_ row
    let evs := emitCallsEvs nm inc.pair tx.t tx more emitAuxNil
    let sfx : List (Ev Msg) := [.entry (.sent tx more)]
    ∀ o ∈ emitAllKeptObs, o.Kept nm l inc (l ++ evs) sfx := by
  intro nm evs sfx o ho
  have hbase := emit_obs_kept_base nm l inc tx.t tx more
  have hproto : (Inc.appendOwn inc sfx).proto = inc.proto ++ [.sent tx] := by
    rw [appendOwn_proto]; rfl
  have hentries : entries (Inc.appendOwn inc sfx).log = entries inc.log ++ [.sent tx more] := by
    rw [appendOwn_entries]; rfl
  have hlog : (Inc.appendOwn inc sfx).log = inc.log ++ [.entry (.sent tx more)] :=
    appendOwn_log inc sfx
  have hne : ended inc.proto = false := hrm0.not_ended
  have hnar : awaitingRstClose inc.proto = false := hrm0.not_awaiting_rst
  have he' : ended (inc.proto ++ [.sent tx]) = false := by
    rw [TcpLayerTopTimersSendRfc.ended_snoc_sent, hne, hnar]; rfl
  have hnot_listen : row.state ≠ .Listen := fun hl => by rw [hl] at hft; exact hft
  have hlist0 : listening (entries inc.log) = false := by
    have hl := hrm0.listening_eq
    cases hs : row.state <;> simp [HasFourTuple, hs] at hft hl <;> exact hl
  have hrcv_eq : receiveState inc.agreed (inc.proto ++ [.sent tx]) = receiveState inc.agreed inc.proto :=
    emitSendLocal_receiveState_snoc inc.agreed inc.proto row planSeq tx hloc
  have hphase_ns : phase inc.agreed inc.proto ≠ .start →
      phase inc.agreed (inc.proto ++ [.sent tx]) ≠ .start :=
    phase_ne_start_snoc_sent inc.agreed inc.proto tx
  cases o <;> simp [emitAllKeptObs] at ho
  case closures => exact TcpLayerTopStreamClosed.closures_kept_one trivial
  case newest =>
    simp only [Obs.Kept, TcpLayerTopFrame.keptOf, hproto]
    intro y h
    rwa [TcpLayerTopSackNewest.newestOctet_snoc_nonrx _ _ _ rfl] at h
  case invalidAckAt =>
    simp only [Obs.Kept, TcpLayerTopFrame.keptOf, hproto]
    intro rb k
    exact TcpProtoSpec.invalidAckAt_snoc_nonReceived _ _ _ _ (fun _ h => by cases h)
  case names => exact hbase .names (by decide)
  case awaits => exact hbase .awaits (by decide)
  case rxProc => exact hbase .rxProc (by decide)
  case pfx => exact hbase .pfx (by decide)
  case pathRoom => exact hbase .pathRoom (by decide)
  case live =>
    simp only [Obs.Kept, TcpLayerTopFrame.keptOf, hproto, hentries]
    refine ⟨fun _ => he', fun _ => awaitingRstClose_snoc_sent inc.proto tx,
      fun _ => TcpLayerTopTimersSendRfc.pendingAbort_snoc_sent_nonRst inc.agreed inc.proto tx hno_rst,
      fun hna => by rw [List.any_append]; simp [hna, Entry.abortCall],
      fun hlive => ?_⟩
    unfold connectionLive at hlive ⊢
    rw [TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent, show proj (entries inc.log) = inc.proto from rfl, he']
    change _ at hlive
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hlive ⊢
    refine ⟨?_, trivial⟩
    rcases hlive.1 with hop | ⟨hreo, hns⟩
    · left; rw [List.any_append]; simp [hop]
    · right; exact ⟨hreo, hphase_ns hns⟩
  case obl =>
    simp only [Obs.Kept, TcpLayerTopFrame.keptOf, hentries]
    intro hno0
    have hvu'' : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key
        (rowNet row.ends.network) 0 inc.agreed (proj (entries inc.log ++ [Entry.sent tx more])) := by
      rw [TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent]; exact hvu'
    exact (endpointTraceUntimed_and_noPending_snoc_sent (tcpLocalConfigOf config.receive_bytes) key
      (rowNet row.ends.network) 0 tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened
      tx more htr0 hno0 ht_le (fun hr => by rw [hno_rst] at hr; cases hr)
      hne hrm0.no_abort_call hvu'' hobl
      (fun hsyn hpassive => hsyn_ack_ts hsyn (by
        change (ourSyns (proj (entries inc.log))).any (·.isInitialSyn) = false
        simpa using hpassive)) opened).2
  case calls =>
    simp only [Obs.Kept, TcpLayerTopFrame.keptOf, hlog, TcpLayerTopHandshakeSynRecvRstObsEnd.entries_snoc_sent]
    have hlc : ∀ {α : Type} (f : UserCall → Option α),
        lastCall (entries inc.log ++ [.sent tx more]) f = lastCall (entries inc.log) f :=
      fun f => TcpLayerTopHandshakeSynRecvRstObsEnd.lastCall_snoc_sent (entries inc.log) tx more f
    have hset : ∀ defaults,
        Settings.read defaults (entries inc.log ++ [.sent tx more]) = Settings.read defaults (entries inc.log) :=
      fun d => by simp only [Settings.read, hlc]
    refine ⟨?_, TcpLayerTopHandshakeSynRecvRstObsEnd.listens_snoc_sent tx more inc.log,
      by rw [List.any_append]; simp [Entry.closeCall],
      by simp only [nagleOn, settingsNow, hlc],
      by unfold cubicOn; rw [hset],
      by simp only [r2Now, settingsNow, hlc],
      by unfold userTimeoutNow; rw [hset],
      by simp only [keepAliveNow, settingsNow, hlc],
      by simp only [reportsOn, settingsNow, hlc],
      by simp only [diffservNow, settingsNow, hlc],
      by simp only [ttlNow, settingsNow, hlc],
      by unfold openedPassively; rw [hlc]⟩
    unfold listening at hlist0 ⊢
    rw [hlc, TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent,
      show proj (entries inc.log) = inc.proto from rfl, he',
      TcpLayerTopTimersSendRfc.peerSyn_snoc_sent, TcpLayerTopTimersSendRfc.ourSyns_snoc_sent]
    rw [show proj (entries inc.log) = inc.proto from rfl, hne] at hlist0
    simp only [Bool.not_false, Bool.and_true] at hlist0
    rw [hne]
    cases hsyn : tx.seg.isSyn with
    | false => simp [hsyn]
    | true =>
      have hne_s : (ourSyns inc.proto ++ [tx.seg]).isEmpty = false := by cases ourSyns inc.proto <;> rfl
      simp [hsyn, hne_s, hlist0]
  case rcv =>
    simp only [Obs.Kept, TcpLayerTopFrame.keptOf, hproto]
    refine ⟨hrcv_eq, by unfold peerFinSeq; rw [hrcv_eq], ?_, ?_, ?_, ?_, ?_⟩
    · unfold rcvUpOffset
      rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    · unfold rcvdData
      rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.map_append, List.sum_append]
      simp
    · unfold peerOctets; rw [recvOctets_snoc_sent_of_eq inc.agreed inc.proto tx hrcv_eq]
    · unfold acceptedBytes
      rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    · exact recvOctets_snoc_sent_of_eq inc.agreed inc.proto tx hrcv_eq
  case listenLog =>
    simp only [Obs.Kept, TcpLayerTopFrame.keptOf]
    intro b port hll
    have hlt := hll.2.1
    rw [hlist0] at hlt; cases hlt
  case settingsRead =>
    simp only [Obs.Kept, TcpLayerTopFrame.keptOf, hentries]
    have hlc : ∀ {α : Type} (f : UserCall → Option α),
        lastCall (entries inc.log ++ [.sent tx more]) f = lastCall (entries inc.log) f :=
      fun f => TcpLayerTopHandshakeSynRecvRstObsEnd.lastCall_snoc_sent (entries inc.log) tx more f
    exact ⟨tsOfferSetting_snoc_other inc.agreed (entries inc.log) inc.start.isReopened _
        (fun _ _ h => by cases h),
      by simp only [challengeLimitNow, settingsNow, hlc],
      by simp only [challengeIntervalNow, settingsNow, hlc], by simp only [settingsNow, Settings.read, hlc]⟩

end TouchedFields

#print axioms emitRealChangedParts_same

#print axioms emit_obs_kept_all

end TcpLayerTopTimersRowEmitResidual

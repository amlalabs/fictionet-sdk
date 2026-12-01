import TcpLayerTopTimersProgressWrap
import TcpLayerTopRowRecoveryFrame
import TcpLayerTopCloseArriveDeferredControl
import TcpLayerTopDataArriveQuietInputs
import TcpLayerTopDataArriveDueClose
import TcpLayerTopDataCloseDueCompose
import TcpLayerTopCloseArriveOpenDueClose
import TcpLayerTopTimersTickResidual
import TcpLayerTopTimersTickHeldFuture
import TcpLayerTopHandshakeSynSentDuePlus
import TcpLayerTopTimersTickRelCalm
import TcpLayerTopTimersTickEcnRel
import TcpLayerTopTimersTickEcnShape
import TcpLayerTopTimersTickDeferredReceiptBackoffRecords
import TcpLayerTopTimersTickRtoOk
import TcpLayerTopTimersTickRtoShape
import TcpLayerTopTimersTickCloseIdle
import TcpLayerTopTimersTickCloseR2
import TcpLayerTopRowsInvPlusTimers
import TcpLayerTopRowsInvPlusClose
import TcpLayerTopRowSack
import TcpLayerTopRowPath
import TcpLayerTopRowReads
import TcpLayerTopRowRecovery
import TcpLayerTopDataArriveDuePlusHelpers

/-! # TcpLayerTopDataArriveDuePlus: open-data RowRecords across an RTO backoff -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusSteps
open TcpLayerTopRowsInvPlusTimers
open TcpLayerTopRowRecovery
open TcpLayerTopRowReads
open TcpLayerTopRowPath
open TcpLayerTopRowSack
open TcpLayerTopTimersChosen
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickCalmIdle
open TcpLayerTopTimersTickCalmTail
open TcpLayerTopTimersTickRtoShape
open TcpLayerTopAssembly
open TcpLayerTopFrame
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickRto
open TcpLayerTopTimersRtoRfc
open TcpLayerTopTimersTickRtoCond
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickRtoOk
open TcpLayerTopTimersTickEcnShape
open TcpLayerTopTimersTickEcnRel
open TcpLayerTopTimersTickHeldFuture
open TcpLayerTopTimersTickDeferredReceipt
open TcpLayerTopTimersTickResidual
open TcpLayerTopTimersTickCloseLog
open TcpLayerTopCloseArriveCommon
open TcpLayerTopDataArriveDueClose
open TcpLayerTopDataArriveDueKeep
open TcpLayerTopDataCloseDueCompose
open TcpLayerTopDataArriveQuietInputs
open TcpLayerTopCloseArriveDeferredControl
open TcpLayerScoreboard (ok_inj)
set_option autoImplicit false

namespace TcpLayerTopDataArriveDuePlus

section OpenDueTickPlus
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Preserved fields outside `TickRtoShape` needed by open-data `RowRecords`. -/
private theorem open_rto_backoff_extra_fields
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {slot : Usize}
    {row rowI r2 row1 : conn.Conn Bf Rn} {a' : Bool} {at' pt' wt' : U64}
    (hinv : SlotInv laws config key cs l clk ro ao slot row)
    (hbr : TickRtoBackoff row clk)
    (openRow : IsOpenDataState row.state)
    (hk : IdleKept
      ({ ({ row with now := clk } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
      rowI clk)
    (hstep : output.Conn.retransmit_timeout mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst rowI clk = ok r2)
    (hrow1 : row1 = { r2 with
      incarnation.ack_owed := a',
      incarnation.timers := { r2.timers with ack := at', persist := pt', wake := wt' } }) :
    row1.send_cold.path_mss = row.send_cold.path_mss ∧
      row1.retrans.probe_seen = row.retrans.probe_seen ∧
      row1.retrans.first_handoff = row.retrans.first_handoff ∧
      row1.incarnation.last_send = row.incarnation.last_send ∧
      row1.recv.fin = row.recv.fin ∧
      row1.send_cold.largest_flight_segment = row.send_cold.largest_flight_segment := by
  have ⟨_, _, _, _, hlt, noR2⟩ := hbr
  have hft : HasFourTuple row.state := open_four openRow
  obtain ⟨_, _, _, _, _, a6, _, _, _, _, _, _, _, _, _, _, a17, a18, a19, a20, _, _, _, _,
    _, a26, _⟩ := hinv.slot_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  obtain ⟨_, _, _, _, _, _, f7, _, _, f10, _, _, _, _, _, _, _, _, f19, f20, f21⟩ :=
    idleKept_fields hk
  have hI_eqs : rowI.send_cold = row.send_cold ∧
      rowI.incarnation.last_send = row.incarnation.last_send ∧
      rowI.recv = row.recv := by
    rcases hk with rfl | ⟨_, r1, _, _, _, _, hr1, rfl, _⟩
    · exact ⟨rfl, rfl, rfl⟩
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩
  have hltI : rowI.send.una.val < rowI.send.max.val := by rw [f10]; exact hlt
  have flight : rowI.send.max ≠ rowI.send.una := fun same => by
    rw [same] at hltI; exact Nat.lt_irrefl _ hltI
  have noR2AfterIdle : ¬ RtoR2Hit rowI clk := fun reached =>
    noR2 ((rtoR2Hit_idleKept hk).mp reached)
  obtain ⟨rtoRow, rtoRun, _, backoff⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    rowI clk (Nat.le_of_lt hltI) (by rw [f10]; exact (span_of_room a6))
    (by rw [f19]; exact a26.1) (by rw [f21]; exact hinv.rtt_min_floor.2)
    (by rw [f21]; exact a17) (by rw [f20]; exact a18)
    (by rw [f20]; exact a19) (by rw [f20]; exact a20)
  have rtoEq : r2 = rtoRow := ok_inj (hstep.symm.trans rtoRun)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, afterRto, _⟩ :=
    ((backoff noR2AfterIdle).resolve_left (fun waiting => flight waiting.1)).2
  dsimp only at afterRto
  rw [hrow1, rtoEq]
  by_cases advice : RtoR1Due rowI clk <;>
    unfold RtoR1Due at advice <;>
    dsimp only at advice <;>
    simp only [advice, ↓reduceIte] at afterRto <;>
    rw [afterRto] <;>
    exact ⟨congrArg (·.path_mss) hI_eqs.1, congrArg (·.probe_seen) f7,
      congrArg (·.first_handoff) f7, hI_eqs.2.1, congrArg (·.fin) hI_eqs.2.2,
      congrArg (·.largest_flight_segment) hI_eqs.1⟩

/-- `RowRecords` across an RTO backoff on an open data row (both open-window
and zero-window probe modes). -/
theorem rowRecords_open_rto_backoff
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {slot : Usize}
    {row row1 : conn.Conn Bf Rn} {inc : Inc Msg}
    (hinv : SlotInv laws config key cs l clk ro ao slot row)
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId slot row) row inc)
    (old : RowRecords (runsLaw laws) row inc)
    (openRow : IsOpenDataState row.state)
    (hbr : TickRtoBackoff row clk)
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row clk = ok row1)
    (retry : BackoffRetry (tcpLocalConfigOf config.receive_bytes key) inc row clk)
    (containsAfter :
      let es := rtoEntries inc row row1.congestion clk
      let after := Inc.appendOwn inc (es.map Ev.entry)
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp row.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate →
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp row1.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto after.agreed (entries after.log)).estimate) :
    let es := rtoEntries inc row row1.congestion clk
    RowRecords (runsLaw laws) row1 (Inc.appendOwn inc (es.map Ev.entry)) := by
  dsimp only at containsAfter ⊢
  set es := rtoEntries inc row row1.congestion clk
  set afterInc := Inc.appendOwn inc (es.map Ev.entry)
  have hft : HasFourTuple row.state := open_four openRow
  obtain ⟨_, issUna, unaNext, nextMax, _, flightLe, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, congWf, _⟩ := hinv.slot_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  obtain ⟨_, rowI, r2, a', at', pt', wt', ⟨hk, _⟩, hstep, _, _, _, hrow1,
    hkarn_false, hdeadline, _, _, huna_since, _, _, hack_timer, howed_mono, _, hnext_rto, _,
    hecn, hcong, hloss, fields, _, _, keptParts⟩ :=
    tick_rto_shape
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      hinv rfl hbr hrun
  have hlossWin := hloss
  obtain ⟨hpath_mss, hprobe_seen, hfirst_handoff, hlast_send, hrecv_fin, hlfs⟩ :=
    open_rto_backoff_extra_fields hinv hbr openRow hk hstep hrow1
  have hstate : row1.state = row.state := keptParts .state (by decide)
  have hopen1 : IsOpenDataState row1.state := hstate ▸ openRow
  have hnotSs1 : row1.state ≠ .SynSent := isOpenDataState_ne_synSent hopen1
  have hnotSr1 : row1.state ≠ .SynReceived := isOpenDataState_ne_synReceived hopen1
  have hiss : row1.send.iss = row.send.iss := keptParts .sendIss (by decide)
  have huna : row1.send.una = row.send.una := keptParts .sendUna (by decide)
  have hsmax : row1.send.max = row.send.max := keptParts .sendMax (by decide)
  have houtstanding : row.send.una.val < row.send.max.val := hbr.2.2.2.2.1
  have hrewind : row1.send.next.val = row1.send.una.val := by
    rw [hnext_rto, huna]; split_ifs with hui <;> simp [hui]
  have hentries : entries afterInc.log = entries inc.log ++ es := by
    rw [appendOwn_entries, entries_map_entry]
  have hagreed : afterInc.agreed = inc.agreed := appendOwn_agreed _ _
  have hproto_cw : afterInc.proto =
      cwOpt (!TcpLayerTopTimersTickRtoShape.rtoProbe row && ectEver inc.proto) clk.val inc.proto := by
    change proj (entries (Inc.appendOwn inc (es.map Ev.entry)).log) = _
    rw [appendOwn_entries, entries_map_entry]
    exact proj_backoff (entries inc.log) clk.val _ _ _ _
  let esRest : List (Entry Msg) := backoffRest clk.val (rtoCong inc row row1.congestion)
    (!TcpLayerTopTimersTickRtoShape.rtoProbe row && ectEver inc.proto) (rtoR1Hit row clk) (rtoR1Report row clk)
  have hlog_cons : entries afterInc.log = entries inc.log ++ .timerExpired clk.val :: esRest := by
    rw [hentries]; exact congrArg (entries inc.log ++ ·) (rtoBackoffEntries_eq _ _ _ _ _)
  have hlog_app : entries afterInc.log = (entries inc.log ++ [.timerExpired clk.val]) ++ esRest := by
    rw [hlog_cons]; simp
  have hquiet : ∀ e ∈ esRest, TcpLayerTopRowRecovery.Quiet e :=
    fun _ he => quiet_of_restKind (restKind_of_mem he)
  have hRec1 : RowRecovery row1 afterInc := by
    have heo : earliestOutstanding inc.agreed inc.proto = some (UInt32.ofNat row.send.una.val) := by
      rw [TcpLayerTopTimersTickRow.earliestOutstanding_of_row matched hft issUna
        (unaNext.trans nextMax) (span_of_room flightLe), ite_eq_left houtstanding]
    have hsent : row.send.iss.val < row.send.max.val := by omega
    have hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val :=
      (matched.snd_sync hft hsent).2.2.1
    have hrec_max : row1.congestion.recover.val + 1 = row.send.max.val := by
      have h0 := hcong.2.2.1; omega
    have hcnt : row1.retrans.retransmissions.val =
        min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired clk.val])
          (UInt32.ofNat row.send.una.val)) U8.max := by
      rw [fields.counted_expiry]; exact retry.1
    have hlastText : lastTextSendAt (entries afterInc.log) = lastTextSendAt (entries inc.log) := by
      unfold lastTextSendAt
      have htx : txs (proj (entries afterInc.log)) = txs inc.proto := by
        change txs afterInc.proto = txs inc.proto
        rw [hproto_cw, TcpLayerTopTimersTickRtoRmiQuiet.txs_cw]
      rw [htx]; rfl
    -- the timeout rewinds SND.NXT and moves the congestion, retry, RTT, Karn, timer and
    -- send-cold parts; every field is read against the log with the timer entries appended
    refine TcpLayerTopRowRecovery.rowRecovery_frame old.1
      [.sendNext, .recover, .recovery, .limitedSent, .retryClock, .handoff, .karn, .rtt,
        .lastSend, .timerRetransmit, .timerHold, .probeSince, .largestFlight, .resentEnd, .repair,
        .resend, .limitedCredit, .epBudget, .epSent, .epPartial, .limitedBit]
      ?_ [] (fun _ h => nomatch h) ?_
    · intro p hp
      cases p <;> simp at hp <;> simp only [TcpLayerTopRowRecovery.RPart.Same] <;>
        first
        | exact keptParts .state (by decide)
        | exact keptParts .sendIss (by decide)
        | exact keptParts .sendUna (by decide)
        | exact keptParts .sendMax (by decide)
        | exact keptParts .sendFin (by decide)
        | exact keptParts .sendWindow (by decide)
        | rw [show row1.agreed = row.agreed from keptParts .agreed (by decide)]
    · intro f _
      cases f
      case newreno_sync =>
        exact fun _ _ => by
          have hend : newRenoRecoveryEnd afterInc.agreed (entries afterInc.log) =
              some (UInt32.ofNat row.send.max.val) := by
            rw [hagreed, hlog_app,
              append_quiet_of_snoc _ (newRenoRecoveryEnd_snoc_quiet inc.agreed) _ _ hquiet,
              newRenoRecoveryEnd_snoc_timer]
            change (if (earliestOutstanding inc.agreed inc.proto).isSome then
              some (sndState inc.agreed inc.proto).nxt else _) = _
            rw [heo, hnxt]; simp
          rw [hend, huna, hsmax, hrec_max]
          refine ⟨fun e he => ?_, fun he => by cases he⟩
          cases he
          exact ⟨rfl, Nat.le_of_lt houtstanding, Or.inl (Nat.le_refl _)⟩
      case limited_sync =>
        exact fun _ _ _ _ => by
          rw [hagreed, hlog_app,
            append_quiet_of_snoc _ (limitedSent_snoc_quiet inc.agreed) _ _ hquiet,
            limitedSent_snoc_timer]
          exact Nat.zero_le _
      case retrans_origin_sync =>
        exact fun _ _ => by
          obtain ⟨hpos, hsince, _⟩ := old.1.retrans_origin_sync hft houtstanding
          have hpos1 : earliestRtoPosition inc.agreed (entries inc.log ++ [.timerExpired clk.val]) =
              some (UInt32.ofNat row.send.una.val) := by
            rw [earliestRtoPosition_snoc_timer, hpos]
          obtain ⟨p1, p2, p3⟩ := rto_append_quiet inc.agreed _ esRest hquiet _ hpos1
          rw [hagreed, hlog_app, huna, huna_since.2, p1, p2, p3,
            ordinaryRtoStallSince_snoc_timer inc.agreed _ clk.val _ hpos]
          exact ⟨rfl, hsince, hcnt⟩
      case rto_sync =>
        exact fun _ _ rp hrp => by
          have hold := old.1.rto_sync hft hsent
          have hpt : rtoRecoveryPoint afterInc.agreed (entries afterInc.log) =
              some (UInt32.ofNat row.send.max.val) := by
            rw [hagreed, hlog_app,
              append_quiet_of_snoc _ (rtoRecoveryPoint_snoc_quiet inc.agreed) _ _ hquiet,
              rtoRecoveryPoint_snoc_timer]
            have heo' : earliestOutstanding inc.agreed (proj (entries inc.log)) =
                some (UInt32.ofNat row.send.una.val) := heo
            have hnxt' : (sndState inc.agreed (proj (entries inc.log))).nxt =
                UInt32.ofNat row.send.max.val := hnxt
            rw [heo', hnxt', ite_eq_left_of_eq_true _ _ (eq_true Option.isSome_some)]
            cases hr0 : rtoRecoveryPoint inc.agreed (entries inc.log) with
            | none => rfl
            | some r0 =>
              dsimp only
              obtain ⟨hr0e, hr0_una, hr0_max⟩ := hold r0 hr0
              by_cases hlt : lt32 r0 (UInt32.ofNat row.send.max.val) = true
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
                by_cases heq : row.congestion.recover.val + 1 = row.send.max.val
                · rw [hr0e, heq]
                · have hlt' : lt32 (UInt32.ofNat (row.congestion.recover.val + 1))
                      (UInt32.ofNat row.send.max.val) = true :=
                    lt32_of_nat_diff (row.congestion.recover.val + 1) row.send.max.val
                      (Nat.lt_of_le_of_ne hr0_max heq)
                      (Nat.lt_of_le_of_lt (Nat.sub_le_sub_left (Nat.le_trans hr0_una (Nat.le_succ _)) row.send.max.val)
                        (Nat.lt_of_le_of_lt (span_of_room flightLe) (by decide)))
                  exact absurd (hr0e ▸ hlt') hlt
          rw [hpt] at hrp
          obtain rfl := Option.some.inj hrp
          rw [huna, hsmax, hrec_max]
          exact ⟨rfl, by omega, Nat.le_refl _⟩
      case handoff_sync =>
        exact fun _ hidle => by
          rw [huna, hsmax] at hidle
          exact absurd (congrArg UScalar.val hidle) (Nat.ne_of_lt houtstanding)
      case syn_resent_timeout =>
        exact fun hss => absurd hss hnotSs1
      case karn_unsampled =>
        exact karnUnsampled_of_timeout hlog_app hquiet
      case rto_est_sync =>
        exact fun _ => containsAfter (old.1.rto_est_sync hft)
      case last_send_sync =>
        exact lastSendLe_of_same old.1.last_send_sync (fun _ => hft) hlast_send hlastText
      case deferred_origin =>
        exact fun _ => DeferredOriginRowInv.of_flight
          (by rw [huna, hsmax]; exact houtstanding)
          (by rw [hfirst_handoff]; exact (old.1.deferred_origin hft).flight_no_handoff houtstanding)
          (by
            rw [hagreed, hlog_app]
            exact syn_prefix_sync_append_quiet inc.agreed _ _ hquiet
              (syn_prefix_sync_snoc_timer inc.agreed _ clk.val (old.1.deferred_origin hft).syn_prefix_sync))
      case una_since_far =>
        exact old.1.una_since_far.of_armed hft (Or.inl houtstanding)
          (fun h0 => by have hlt := hbr.2.2.2.1.2; rw [h0] at hlt; exact Nat.lt_irrefl _ hlt)
          huna_since.2
      case flight_cover =>
        exact flightCover_of old.1.flight_cover (fun _ => hft) hiss
          (Nat.le_of_eq (by rw [huna])) (Nat.le_of_eq (by rw [hsmax])) (fun p hp => by
            rw [show row1.send.fin = row.send.fin from keptParts .sendFin (by decide)]; exact hp)
          (Nat.le_of_eq (by rw [hlfs])) hagreed ⟨es, hentries⟩
      case fast_gate =>
        exact TcpLayerTopRowRecovery.FastGate.of_timeout old.1.fast_gate (fun _ => hft)
          (by rw [hstate])
          (by rw [show row1.agreed = row.agreed from keptParts .agreed (by decide)])
          (keptParts .repair (by decide))
          (by rw [hsmax]; exact hrec_max)
          (fun hl => TcpLayerTopRowRecovery.LimitedOk.of_zero (fields.limited_zero hl))
          (TcpLayerTopTimersTickRtoShape.CongestionBackoff.not_fast hcong)
      case dup_idle =>
        exact TcpLayerTopRowRecovery.dupIdle_of_zero (by rw [hagreed, hlog_app, TcpLayerTopRowRecovery.append_quiet_of_snoc _ (TcpLayerTopRowRecovery.dupAcks_snoc_quiet inc.agreed) _ _ hquiet, TcpLayerTopRowRecovery.dupAcks_snoc_timer_zero])
      case resent_sync =>
        exact TcpLayerTopTimersTickRecordInputs.resentSync_backoff matched
          old.1.resent_sync (fun _ => hft) hft issUna houtstanding heo hiss huna hsmax hloss.1
          hcong.2.2.2.1 hagreed hlog_cons hquiet
      case go_back =>
        exact GoBackCover.of_caught (Nat.le_of_eq hrewind)
      case go_back_pending =>
        exact GoBackPending.of_rewind hlog_app hquiet hagreed heo hnxt huna hsmax
          hrewind (span_of_room flightLe)
  have hag : row1.agreed = row.agreed := keptParts .agreed (by decide)
  have hstamps_eq : row1.agreed.stamps = row.agreed.stamps := congrArg (·.stamps) hag
  have hfinAck : FinAckOwed row1 := by
    intro _ _ fin1 neFar1
    rcases hack_timer with hfar | hsame
    · exact absurd hfar neFar1
    · exact howed_mono (old.2.1.fin_ack_owed hft (isOpenDataState_ne_timeWait openRow)
        (hrecv_fin ▸ fin1) (hsame ▸ neFar1))
  have hReads1 : RowReads row1 afterInc := by
    refine TcpLayerTopRowReads.RowReads.frame old.2.1 backoffChangedParts keptParts
      [.isn, .activeTsOffer, .ecnHold, .reducedUntil, .persist, .resend, .timerResentEnd]
      (by xparts_by [hfirst_handoff, fields.challenge_eq, hprobe_seen, hecn.1])
      (.challenge :: TcpLayerTopRowReads.RObs.protoGroups)
      (fun o ho => by
        -- the backoff appends at most one `cwndReduced`: a quiet, non-closing event
        cases o
        case challenge => exact TcpLayerTopRowReads.RObs.challenge_of_append hagreed _ hentries
        case reduction => exact absurd ho (by decide)
        all_goals
          have hp := hproto_cw
          cases cw : (!TcpLayerTopTimersTickRtoShape.rtoProbe row && ectEver inc.proto)
          · rw [cw] at hp
            exact TcpLayerTopRowReads.RObs.kept_of_proto hagreed hp _ (by decide)
          · rw [cw] at hp
            exact TcpLayerTopRowReads.RObs.kept_of_quietEv hagreed hp
              (TcpLayerTopTimersTickRtoRmiQuiet.quiet_cwndReduced _) (fun _ _ h => by cases h) _
              (by decide))
      TcpLayerTopRowReads.allStates (TcpLayerTopRowReads.mem_allStates _) ?_
    reads_rest
    case timer_resend_cursor =>
      exact fun _ t => TcpLayerTopTimersTickRtoOk.timer_resend_cursor_backoff hinv hbr hrun t
    case iss_guard =>
      -- the RTO clears the hold and puts the marker at SND.MAX
      exact TcpLayerTopRowReads.issGuard_of_max hecn.2.1 (Nat.le_of_eq (by rw [hecn.2.2.2, hsmax]))
        (by rw [huna, hsmax]; exact houtstanding)
    case syn_sent =>
      exact fun hss => absurd hss hnotSs1
    case fin_ack_owed =>
      exact hfinAck
    case synack_ack =>
      exact synAckAck_of_step old.2.1.synack_ack hstate
        (fun h => by rw [hagreed, hproto_cw] at h; exact synAck_mem_cw h) hsmax hiss howed_mono huna
    case seat_reads =>
      exact seatReads_of_state ⟨hnotSs1, hnotSr1⟩
    case isn_due_passive =>
      exact isnDuePassive_of_state hnotSr1
    case syn_recv_unheld =>
      exact synRecvUnheld_of_state hnotSr1
    case syn_timers_quiet =>
      exact synTimersQuiet_of_state ⟨hnotSs1, hnotSr1⟩
    case syn_recv_fresh =>
      exact synRecvFresh_of_not_synRecv hnotSr1
    case rto_armed =>
      exact TcpLayerTopRowReads.rtoArmed_of_deadline_val (by rw [fields.clock_eq]; exact hdeadline)
    case syn_recv_lost =>
      exact synRecvLost_of_not_synRecv hnotSr1
    case fw1_syn_cong =>
      exact fun hfw hu => by
        have hu0 : row.send.una = row.send.iss := by rw [← huna, ← hiss]; exact hu
        obtain ⟨h0, -⟩ := old.2.1.fw1_syn_cong (by rw [← hstate]; exact hfw) hu0
        have hle := TcpLayerTopTimersTickRtoShape.CongestionBackoff.cwnd_le_mss hcong hu0
        exact ⟨⟨hcong.1.trans (h0.mss_eq.trans (congrArg (·.send_mss) hag).symm),
          TcpLayerTopTimersTickRtoShape.CongestionBackoff.not_fast hcong,
          (hlossWin.2.2 h0.not_fast).2.trans h0.prev_loss_zero,
          Nat.le_trans hle (TcpLayerTopRowReads.le_initialWindow _)⟩, fun _ => hle⟩
    case syn_sent_timeout =>
      exact TcpLayerTopRowReads.synSentTimeoutCwnd_of_not hnotSs1
    case mss_pos =>
      -- the RTO keeps SMSS (`CongestionBackoff`)
      exact fun _ => by rw [hcong.1]; exact old.2.1.mss_pos hft
    case fast_recover_lt_ru =>
      exact fastRecoverLtRu_of_not_fast (TcpLayerTopTimersTickRtoShape.CongestionBackoff.not_fast hcong)
    case fast_una_le =>
      exact fastUnaLe_of_not_fast (TcpLayerTopTimersTickRtoShape.CongestionBackoff.not_fast hcong)
    case cwnd_le_largest =>
      exact fun _ => TcpLayerTopTimersTickRtoShape.CongestionBackoff.le_largest hcong
        (old.2.1.cwnd_le_largest hft).1 (old.2.1.cwnd_le_largest hft).2 congWf.1 (span_of_room flightLe)
      -- RFC 6298 section 5.5, RFC 5681 section 3.1: the RTO at SND.UNA = ISS sets one SMSS
  have hPath1 : RowPathCong row1 afterInc :=
    old.2.2.1.of_append (RowPathCong.same_state hstate)
      (congrArg (·.network) (keptParts .ends (by decide)))
      hpath_mss hcong.1 hstamps_eq hentries
      (fun e he _ _ => by
        rcases mem_backoff he with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;>
          exact ⟨(by intro h; cases h), (by intro h; cases h)⟩)
  have hSack1 : RowSackCong (runsLaw laws) row1 afterInc :=
    RowSackCong.of_empty (by rw [fields.sacked_eq]; rfl)
      (fun _ => by
        rw [hagreed, hentries]
        exact TcpLayerTopTimersTickRtoRmiLog.sackedBlocks_rtoBackoff _ _ _ _ _ _ _)
  exact ⟨hRec1, hReads1, hPath1, hSack1⟩

end OpenDueTickPlus

end TcpLayerTopDataArriveDuePlus

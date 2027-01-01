import TcpLayer.Effect.Alive.SetKeepAliveIntvl
import TcpLayer.Effect.Alive.SetKeepAliveProbes
import TcpLayer.Effect.Conn.ApplySetting
import TcpLayer.Lemmas.Timers.Tick.Close.Row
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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Frame
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.User.Helpers.RetransRtoSnocDataUser
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.FirstSynAck
import TcpLayer.Lemmas.Row.Reads.Frame.Frame
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.Log
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.R1
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.RetransOriginSyncSame
import TcpLayer.Lemmas.Row.Recovery.Retx
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Sack.First
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Quiet
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

/-! # Kits for the row records of a changed row

Producers of `RowRecords` and `LastRecords` for a row a step rewrites: a
step that keeps every field the
records read and grows the log by quiet entries (`rowRecords_of_append`), a
SEND or RECEIVE call (`rowRecords_of_snoc_dataUser`), and a step that moves
only the rows' clocks (`recordsInv_of_closeStep`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusSteps

section
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}

/-- SEND and RECEIVE calls add no protocol input and leave the SYN timer alone. -/
theorem expiry_of_dataUser {row next : conn.Conn Bf Rn} {inc inc' : Inc Msg} {e : Entry Msg}
    (old : TcpLayerSynExpiry.Row row inc) (user : TcpLayerTopDataRfc.IsDataUserEntry e)
    (state : next.state = row.state) (timer : next.timers.retransmit = row.timers.retransmit)
    (log : entries inc'.log = entries inc.log ++ [e]) (agreed : inc'.agreed = inc.agreed) :
    TcpLayerSynExpiry.Row next inc' :=
  old.frame_entries state timer log agreed
    (TcpLayerSynExpiry.activeOpen_frame log (by
      rcases user with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl))
    (by
      intro v member
      obtain rfl := List.mem_singleton.mp member
      rcases user with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
        exact fun _ => id)
    (congrArg RtoState.rto
      (TcpLayerTopDataUserHelpers.retrans_rto_snoc_dataUser _ _ _ user).2.2.2.1)

/-! ## The row records over a step that keeps the fields they read

A kit for `hnew`: a row that keeps its state and every field the four records
read, against its log grown by quiet entries (no timeout, no loss signal, no
path-MTU event, no SYN sent), keeps its records. -/

/-- The cold send fields the records read are kept: the Limited Transmit count, the path
MSS and the crossing marker (a SEND with URG moves only the urgent pointer). -/
structure SendColdKept {Bf Rn : Type} (row row' : conn.Conn Bf Rn) : Prop where
  limited : row'.send_cold.limited_sent = row.send_cold.limited_sent
  path : row'.send_cold.path_mss = row.send_cold.path_mss
  crossing : row'.send_cold.crossing = row.send_cold.crossing
  prev_loss : row'.send_cold.prev_loss_end = row.send_cold.prev_loss_end
  largest : row'.send_cold.largest_flight_segment = row.send_cold.largest_flight_segment
  resent : row'.send_cold.timer_resent = row.send_cold.timer_resent
  round_until : row'.send_cold.ep_round_until = row.send_cold.ep_round_until
  round_last : row'.send_cold.ep_last_seq = row.send_cold.ep_last_seq
  sack_dups : row'.send_cold.sack_dups = row.send_cold.sack_dups

theorem SendColdKept.of_eq {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    (h : row'.send_cold = row.send_cold) : SendColdKept row row' :=
  ⟨by rw [h], by rw [h], by rw [h], by rw [h], by rw [h], by rw [h], by rw [h], by rw [h], by rw [h]⟩

/-- The retransmission fields the records read are kept: the stall's start, a deferred first hand-off, the
probe's clock and timer value and, while something is outstanding or deferred, the count. -/
structure RetransKept {Bf Rn : Type} (row row' : conn.Conn Bf Rn) : Prop where
  since : row'.retrans.retry_since = row.retrans.retry_since
  handoff : row'.retrans.first_handoff = row.retrans.first_handoff
  probe_since : row'.retrans.probe_since = row.retrans.probe_since
  probe_ms : row'.retrans.probe_ms = row.retrans.probe_ms
  count : (row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred) →
    row'.retrans.retransmissions = row.retrans.retransmissions

theorem RetransKept.of_eq {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    (h : row'.retrans = row.retrans) : RetransKept row row' :=
  ⟨by rw [h], by rw [h], by rw [h], by rw [h], fun _ => by rw [h]⟩

/-- A quiet entry adds no arrival to the log. -/
theorem rxs_snoc_quiet (tr : List (Entry Msg)) (e : Entry Msg) (q : TcpLayerTopRowRecovery.Quiet e) :
    rxs (proj (tr ++ [e])) = rxs (proj tr) := by
  rcases q.1 with h | ⟨t, rfl⟩
  · have hp : proj (tr ++ [e]) = proj tr := by
      unfold proj
      rw [List.filterMap_append]
      simp [h]
    rw [hp]
  · have hp : proj (tr ++ [Entry.wire (.cwndReduced t)]) = proj tr ++ [.cwndReduced t] := by
      unfold proj
      rw [List.filterMap_append]
      simp [Entry.event?]
    rw [hp]
    exact TcpProtoSpec.Progress.rxs_quiet (TcpLayerTopTimersTickRtoRmiQuiet.quiet_cwndReduced t) _

/-- Quiet entries keep the owed <SYN,ACK> read of the log: their events are
none or `cwndReduced`, which no reply reads. -/
private theorem quiet_projected_cwnd (es : List (Entry Msg))
    (quiet : ∀ e ∈ es, TcpLayerTopRowRecovery.Quiet e) :
    ∀ e ∈ proj es, ∃ t, e = .cwndReduced t := by
  intro ev hev
  obtain ⟨e, he, hee⟩ := List.mem_filterMap.mp hev
  rcases (quiet e he).1 with hn | ⟨t, rfl⟩
  · rw [hn] at hee; cases hee
  · exact ⟨t, (Option.some.inj hee).symm⟩

theorem synAckHead_append_quiet (a : Agreed) (tr es : List (Entry Msg))
    (quiet : ∀ e ∈ es, TcpLayerTopRowRecovery.Quiet e)
    (h : TcpLayerTopRowSynUnacked.SynAckHeadLog a (proj tr)) :
    TcpLayerTopRowSynUnacked.SynAckHeadLog a (proj (tr ++ es)) := by
  rw [HostCalls.Uniq.proj_append]
  exact TcpLayerTopRowSynUnacked.head_append_cwnd (quiet_projected_cwnd es quiet) h

/-- A quiet suffix keeps the entire reply queue. -/
theorem owedReplies_append_quiet (a : Agreed) (tr es : List (Entry Msg))
    (quiet : ∀ e ∈ es, TcpLayerTopRowRecovery.Quiet e) :
    owedReplies a (proj (tr ++ es)) = owedReplies a (proj tr) := by
  rw [HostCalls.Uniq.proj_append]
  exact TcpLayerTopRowSynUnacked.owedReplies_cwnd _ _ _ (quiet_projected_cwnd es quiet)

/-- Quiet entries refuse no ECN. -/
theorem ecnRefused_append_quiet (tr es : List (Entry Msg))
    (quiet : ∀ e ∈ es, TcpLayerTopRowRecovery.Quiet e) :
    ecnRefused (proj (tr ++ es)) = ecnRefused (proj tr) := by
  rw [HostCalls.Uniq.proj_append]
  refine TcpLayerEcnRefused.ecnRefused_append fun e member => ?_
  obtain ⟨t, rfl⟩ := quiet_projected_cwnd es quiet e member
  exact TcpLayerTopTimersTickRtoRmiQuiet.quiet_cwndReduced t

/-- A quiet entry keeps the timestamp state of the log. -/
theorem tsState_snoc_quiet_entry (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (q : TcpLayerTopRowRecovery.Quiet e) : tsState a (proj (tr ++ [e])) = tsState a (proj tr) := by
  rcases q.1 with h | ⟨t, rfl⟩
  · have hp : proj (tr ++ [e]) = proj tr := by
      unfold proj
      rw [List.filterMap_append]
      simp [h]
    rw [hp]
  · have hp : proj (tr ++ [Entry.wire (.cwndReduced t)]) = proj tr ++ [.cwndReduced t] := by
      unfold proj
      rw [List.filterMap_append]
      simp [Entry.event?]
    rw [hp]
    unfold tsState
    rw [TcpProtoSpec.Progress.withPrefix_append, List.foldl_append]
    rfl

theorem rowRecords_of_append_finAckOwed {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {es : List (Entry Msg)} (h : RowRecords deviceMtu lwE row inc)
    (state : row'.state = row.state) (send : row'.send = row.send)
    (congestion : row'.congestion = row.congestion) (retrans : RetransKept row row')
    (sendCold : SendColdKept row row') (agreedRow : row'.agreed = row.agreed)
    (ends : row'.ends = row.ends) (ka : row'.keep_alive_ms = row.keep_alive_ms)
    (probes : row'.probes_unanswered = row.probes_unanswered)
    (ece : row'.ecn.ece_owed = row.ecn.ece_owed) (clock : row.now.val ≤ row'.now.val)
    (challenge : row'.challenge = row.challenge)
    (synSent : row'.state = .SynSent → TcpLayerTopRowReads.SynSentFresh row' inc')
    (probeSeen : row'.retrans.probe_seen = row.retrans.probe_seen)
    (answered : row'.probe_answered = row.probe_answered)
    (effProbes : TcpLayerTopDataGeneralGoProcAlive.effProbeSent inc'.agreed inc'.proto =
      TcpLayerTopDataGeneralGoProcAlive.effProbeSent inc.agreed inc.proto)
    (crossing : TcpLayerTopRowReads.CrossingTaken row inc → TcpLayerTopRowReads.CrossingTaken row' inc')
    (awaited : TcpLayerTopRowReads.CrossingAwaited row inc →
      TcpLayerTopRowReads.CrossingAwaited row' inc')
    (karnUnsampled : TcpLayerTopRowRecovery.KarnUnsampled row inc →
      TcpLayerTopRowRecovery.KarnUnsampled row' inc')
    (rtoEst : TcpLayerTopRowRecovery.RtoEst row inc → TcpLayerTopRowRecovery.RtoEst row' inc')
    (lastSend : row'.incarnation.last_send = row.incarnation.last_send)
    (board : row'.sacked = row.sacked)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ es)
    (quiet : ∀ e ∈ es, TcpLayerTopRowRecovery.Quiet e)
    (noPath : ∀ e ∈ es, ∀ t n, e ≠ .wire (.pathMtuReduced t n) ∧ e ≠ .wire (.pathMtuConfirmed t n))
    (mono : TcpProtoSpec.ecnMayMark inc.proto = true → TcpProtoSpec.ecnMayMark inc'.proto = true)
    (recvNext : row'.recv.next = row.recv.next) (recvEdge : row'.recv.edge = row.recv.edge)
    (recvIrs : row'.recv.irs = row.recv.irs) (fromTw : row'.reopen.from_tw = row.reopen.from_tw)
    (finAckOwed : TcpLayerTopRowReads.FinAckOwed row → TcpLayerTopRowReads.FinAckOwed row')
    (lastAck : row'.last_ack_sent = row.last_ack_sent)
    (offer : TcpLayerUser.connSynTimestampOffer row' = TcpLayerUser.connSynTimestampOffer row)
    (tsBytes : row'.send_cold.ts_bytes = row.send_cold.ts_bytes)
    (tsBytesAt : row'.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at)
    (closingNoText : TcpLayerTopRowReads.ClosingNoText row →
      TcpLayerTopRowReads.ClosingNoText row')
    (origin : TcpLayerTopRowRecovery.DeferredOriginRowInv row inc →
      TcpLayerTopRowRecovery.DeferredOriginRowInv row' inc')
    (sinceFar : TcpLayerTopRowRecovery.UnaSinceFar row → TcpLayerTopRowRecovery.UnaSinceFar row')
    (synAckAck : TcpLayerTopRowReads.SynAckAckOwed row inc →
      TcpLayerTopRowReads.SynAckAckOwed row' inc')
    (seat : TcpLayerTopRowReads.SeatReads row inc → TcpLayerTopRowReads.SeatReads row' inc')
    (rtoArmed : TcpLayerTopRowReads.RtoArmed row → TcpLayerTopRowReads.RtoArmed row')
    (issGuard : TcpLayerTopRowReads.IssGuard row → TcpLayerTopRowReads.IssGuard row')
    (earlyFin : row'.recv_cold.early_fin = row.recv_cold.early_fin)
    (recvFin : row'.recv.fin = row.recv.fin)
    (isnDue : TcpLayerTopRowReads.IsnDuePassive row → TcpLayerTopRowReads.IsnDuePassive row' := by
      exact fun o => TcpLayerTopRowReads.isnDuePassive_of_same o rfl rfl rfl rfl rfl rfl)
    (fastRu : TcpLayerTopRowReads.FastRecoverLtRu row → TcpLayerTopRowReads.FastRecoverLtRu row' := by
      exact fun o => TcpLayerTopRowReads.fastRecoverLtRu_of_same o rfl rfl rfl rfl)
    (isnKept : row'.state = .SynSent ∨ row'.state = .SynReceived → row'.isn = row.isn ∧
      row'.incarnation.isn_chosen_at = row.incarnation.isn_chosen_at := by exact fun _ => ⟨rfl, rfl⟩)
    (unheld : TcpLayerTopRowReads.SynRecvUnheld row → TcpLayerTopRowReads.SynRecvUnheld row' := by
      exact fun o => TcpLayerTopRowReads.synRecvUnheld_of_same o rfl rfl)
    (synTimers : TcpLayerTopRowReads.SynTimersQuiet row → TcpLayerTopRowReads.SynTimersQuiet row' := by
      exact fun o => TcpLayerTopRowReads.synTimersQuiet_of_same o rfl rfl (fun _ => rfl) rfl)
    (cursor : TcpLayerTopRowReads.TimeoutResendCursor row → TcpLayerTopRowReads.TimeoutResendCursor row' := by
      exact fun o => TcpLayerTopRowReads.timeoutResendCursor_of_same o rfl rfl rfl rfl rfl)
    (resendEq : row'.incarnation.resend = row.incarnation.resend := by rfl)
    (creditEq : row'.send_cold.limited_credit = row.send_cold.limited_credit := by rfl)
    (budgetEq : row'.send_cold.ep_seg_budget = row.send_cold.ep_seg_budget := by rfl)
    (sentEq : row'.send_cold.ep_seg_sent = row.send_cold.ep_seg_sent := by rfl)
    (partialEq : row'.send_cold.ep_partial = row.send_cold.ep_partial := by rfl)
    (limitedEq : (row.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0 →
      (row'.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0 := by intro h; exact h)
    (rxtEq : row'.send_cold.rxt = row.send_cold.rxt := by rr_keep)
    (fsaEq : row'.send_cold.first_syn_ack = row.send_cold.first_syn_ack := by rr_keep)
    (earlyEq : row'.early = row.early := by rr_keep)
    (advisedKept : (row'.send.una.val < row'.send.max.val ∨ row'.retrans.first_handoff = .Deferred) →
      row'.retrans.r1_advised = true → row'.settings.reports = .On →
      row.retrans.r1_advised = true ∧ row.settings.reports = .On := by rr_adv)
    (iwRow : TcpLayerTopRowIwCount.IwCount row inc' → TcpLayerTopRowIwCount.IwCount row' inc' := by iw_row)
    (ltRow : TcpLayerTopRowIwCount.LtCredit row inc' → TcpLayerTopRowIwCount.LtCredit row' inc' := by lt_row)
    (timerStart : TcpLayerTopRowRecovery.TimerStart row inc → TcpLayerTopRowRecovery.TimerStart row' inc' := by timer_keep)
    (holdStart : TcpLayerTopRowRecovery.HoldStart row inc → TcpLayerTopRowRecovery.HoldStart row' inc' := by hold_keep)
    (may : TcpLayerTopRowRecovery.MaySendUna row' → TcpLayerTopRowRecovery.MaySendUna row := by may_keep) :
    RowRecords deviceMtu lwE row' inc' := by
  obtain ⟨recovery, reads, path, sack⟩ := h
  have htx : txs inc'.proto = txs inc.proto := by
    change txs (proj (entries inc'.log)) = txs (proj (entries inc.log))
    rw [log]
    exact TcpLayerTopRowRecovery.append_quiet_of_snoc (fun tr => txs (proj tr))
      (fun tr e q => TcpLayerTopRowRecovery.txs_snoc_quiet tr e q) _ es quiet
  have hrx : rxs inc'.proto = rxs inc.proto := by
    change rxs (proj (entries inc'.log)) = rxs (proj (entries inc.log))
    rw [log]
    exact TcpLayerTopRowRecovery.append_quiet_of_snoc (fun tr => rxs (proj tr))
      (fun tr e q => rxs_snoc_quiet tr e q) _ es quiet
  have passive : passiveOpen inc'.proto = passiveOpen inc.proto := by
    unfold passiveOpen peerSyn
    rw [hrx]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact recovery.append_quiet (probeSince := retrans.probe_since)
      (answered := TcpEffect.resendAnswered_frame answered send) (may := may) (timerStart := timerStart) (holdStart := holdStart) (iwRow := iwRow) (ltRow := ltRow) (advisedKept := advisedKept) (fun four => state ▸ four) (by rw [send]) (by rw [send])
      (by rw [send]) (by rw [send]) (by rw [congestion]) sendCold.limited
      retrans.since retrans.count retrans.handoff agreed log quiet (fun st => state ▸ st) (by rw [congestion])
      karnUnsampled rtoEst
      (fun old => TcpLayerTopRowRecovery.lastSendLe_of_same old (fun four => state ▸ four) lastSend
        (by rw [log]; exact TcpLayerTopRowRecovery.lastTextSendAt_append_quiet _ _ quiet))
      origin sinceFar
      (fun old => TcpLayerTopRowRecovery.flightCover_of_same old (fun four => state ▸ four) send
        sendCold.largest agreed ⟨es, log⟩)
      sendCold.resent
      (fun o => TcpLayerTopRowRecovery.FastGate.append_quiet o (fun f => state ▸ f)
        (by rw [state]) (by rw [send]) (by rw [send]) (by rw [congestion]) (by rw [congestion])
        (by rw [congestion]) (by rw [agreedRow]) resendEq creditEq
        budgetEq sentEq partialEq agreed log quiet limitedEq)
      (by rw [send]) rxtEq resendEq
      ⟨sentEq, sendCold.round_until, sendCold.round_last, partialEq, budgetEq⟩ (by rw [congestion])
  · refine TcpLayerTopRowReads.RowReads.frame reads ([.timersAck, .recvUnack, .recvColdUrgent, .opened, .ackOwed, .sendBuffer, .timersRetransmit, .rtt, .sendColdLoss, .recvColdInvalidAck, .retransState] ++ TcpLayerTopRowReads.unreadParts)
      (by parts_by [state, send, congestion, sendCold.crossing, agreedRow, ka, probes, answered, recvNext, recvEdge, recvIrs, fromTw, lastAck, offer, tsBytes, tsBytesAt, earlyFin, recvFin, earlyEq])
      ([.isn, .isnChosenAt, .activeTsOffer, .ecnHold, .reducedUntil, .persist, .resend, .timerResent])
      (by xparts_by [retrans.handoff, probeSeen, challenge, ece, creditEq, fsaEq])
      ([.challenge, .ecnMark, .ecnRefused, .probes])
      (fun o ho => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl | rfl
        · exact TcpLayerTopRowReads.RObs.challenge_of_append agreed es log
        · exact mono
        · show ecnRefused (proj (entries inc.log)) = false → ecnRefused (proj (entries inc'.log)) = false
          rw [log, ecnRefused_append_quiet _ _ quiet]
          exact id
        · exact effProbes)
      TcpLayerTopRowReads.allStates
      (TcpLayerTopRowReads.mem_allStates _) ?_
    reads_rest
    case syn_sent =>
      exact synSent
    case crossing_taken =>
      exact crossing reads.crossing_taken
    case crossing_awaited =>
      exact awaited reads.crossing_awaited
    case awaited_syns =>
      have old := reads.awaited_syns
      exact TcpLayerTopRowReads.awaitedSyns_of_same old state sendCold.crossing passive
          (fun syns => ⟨TcpLayerTopRowReads.peerSynIrs_of_same syns.1 recvIrs hrx,
            TcpLayerTopRowReads.ourSynIss_of_same syns.2 (by rw [send]) (by rw [send]) htx⟩)
    case fin_ack_owed =>
      exact finAckOwed reads.fin_ack_owed
    case awaited_fresh =>
      have old := reads.awaited_fresh
      exact TcpLayerTopRowReads.awaitedFresh_of_same old state sendCold.crossing
          (by rw [agreedRow]) offer lastAck recvNext recvIrs tsBytes tsBytesAt clock passive
          (fun t => by unfold bytesSent; rw [htx])
          (by
            rw [agreed]
            change tsState inc.agreed (proj (entries inc'.log)) = tsState inc.agreed (proj (entries inc.log))
            rw [log]
            exact TcpLayerTopRowRecovery.append_quiet_of_snoc (fun tr => tsState inc.agreed (proj tr))
              (fun tr e q => tsState_snoc_quiet_entry inc.agreed tr e q) _ es quiet)
          (by unfold ourSyns; rw [htx])
    case awaited_open =>
      have old := reads.awaited_open
      exact TcpLayerTopRowReads.awaitedOpen_of_same old state sendCold.crossing
          (by rw [agreedRow]) (by rw [agreedRow]) (TcpLayerTopRowReads.awaitedLogOk_of_eq hrx htx)
    case awaited_quiet =>
      have old := reads.awaited_quiet
      exact TcpLayerTopRowReads.awaitedQuiet_of_same old state sendCold.crossing passive ece
          (by unfold ectEver; rw [htx])
    case synack_head =>
      intro four ntw
      exact (fun hd => by
        unfold TcpLayerTopRowSynUnacked.SynAckOwedHead at hd ⊢
        rw [agreed]
        change TcpLayerTopRowSynUnacked.SynAckHeadLog inc.agreed (proj (entries inc'.log))
        rw [log]
        exact synAckHead_append_quiet inc.agreed _ es quiet hd) (reads.synack_head (state ▸ four) (state ▸ ntw))
    case closing_no_text =>
      exact closingNoText reads.closing_no_text
    case synack_ack =>
      exact synAckAck reads.synack_ack
    case first_syn_ack =>
      exact TcpLayerTopRowReads.firstSynAck_of_step reads.first_syn_ack state (by rw [send])
        (by rw [send]) (by rw [send]) fsaEq
        (by unfold ourSyns; rw [htx])
    case seat_reads =>
      exact seat reads.seat_reads
    case isn_due_passive =>
      exact isnDue reads.isn_due_passive
    case fast_recover_lt_ru =>
      exact fastRu reads.fast_recover_lt_ru
    case syn_recv_unheld =>
      exact unheld reads.syn_recv_unheld
    case syn_timers_quiet =>
      exact synTimers reads.syn_timers_quiet
    case timer_resend_cursor =>
      exact cursor reads.timer_resend_cursor
    case syn_recv_fresh =>
      have old := reads.syn_recv_fresh
      exact fun st => TcpLayerTopRowReads.synRecvFresh_of_kept old state congestion agreedRow
          sendCold.prev_loss earlyFin (by rw [send]) (by rw [send]) (isnKept (.inr st)).1 st
    case isn_chosen =>
      exact fun opening => reads.isn_chosen.of_same state (by rw [send]) (by rw [send]) fromTw (isnKept opening).1
        (isnKept opening).2 clock (TcpLayerTopRowReads.created_of_append es log) opening
    case rto_armed =>
      exact rtoArmed reads.rto_armed
    case iss_guard =>
      exact issGuard reads.iss_guard
    case syn_recv_lost =>
      have old := reads.syn_recv_lost
      exact TcpLayerTopRowReads.synRecvLost_of_log old state (by rw [congestion])
          (by rw [congestion]) (by rw [send]) (by rw [send])
          (by unfold ourSyns; rw [htx]) hrx
    case fw1_syn_cong =>
      have old := reads.fw1_syn_cong
      exact TcpLayerTopRowReads.fw1SynCong_of_kept old state congestion (by rw [agreedRow])
          sendCold.prev_loss (by rw [send]) (by rw [send])
          (by unfold ourSyns; rw [htx]) hrx
  · exact path.of_append (TcpLayerTopRowPath.RowPathCong.same_state state) (by rw [ends])
      sendCold.path (by rw [congestion]) (by rw [agreedRow]) (sm := by rw [agreedRow]) (ss := fun h => by rwa [state] at h) log noPath
  · exact sack.of_quiet (waits := state.trans) (fun four => state ▸ four) (.of_state state) agreed log quiet send board resendEq
      (by rw [congestion]) rxtEq (by rw [congestion])
      (Nat.le_of_eq (congrArg UScalar.val sendCold.sack_dups))

theorem rowRecords_of_append {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {es : List (Entry Msg)} (h : RowRecords deviceMtu lwE row inc)
    (state : row'.state = row.state) (send : row'.send = row.send)
    (congestion : row'.congestion = row.congestion) (retrans : row'.retrans = row.retrans)
    (sendCold : SendColdKept row row') (agreedRow : row'.agreed = row.agreed)
    (ends : row'.ends = row.ends) (ka : row'.keep_alive_ms = row.keep_alive_ms)
    (probes : row'.probes_unanswered = row.probes_unanswered)
    (ece : row'.ecn.ece_owed = row.ecn.ece_owed) (clock : row.now.val ≤ row'.now.val)
    (challenge : row'.challenge = row.challenge)
    (synSent : row'.state = .SynSent → TcpLayerTopRowReads.SynSentFresh row' inc')
    (probeSeen : row'.retrans.probe_seen = row.retrans.probe_seen)
    (answered : row'.probe_answered = row.probe_answered)
    (effProbes : TcpLayerTopDataGeneralGoProcAlive.effProbeSent inc'.agreed inc'.proto =
      TcpLayerTopDataGeneralGoProcAlive.effProbeSent inc.agreed inc.proto)
    (crossing : TcpLayerTopRowReads.CrossingTaken row inc → TcpLayerTopRowReads.CrossingTaken row' inc')
    (awaited : TcpLayerTopRowReads.CrossingAwaited row inc →
      TcpLayerTopRowReads.CrossingAwaited row' inc')
    (karnUnsampled : TcpLayerTopRowRecovery.KarnUnsampled row inc →
      TcpLayerTopRowRecovery.KarnUnsampled row' inc')
    (rtoEst : TcpLayerTopRowRecovery.RtoEst row inc → TcpLayerTopRowRecovery.RtoEst row' inc')
    (lastSend : row'.incarnation.last_send = row.incarnation.last_send)
    (board : row'.sacked = row.sacked)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ es)
    (quiet : ∀ e ∈ es, TcpLayerTopRowRecovery.Quiet e)
    (noPath : ∀ e ∈ es, ∀ t n, e ≠ .wire (.pathMtuReduced t n) ∧ e ≠ .wire (.pathMtuConfirmed t n))
    (mono : TcpProtoSpec.ecnMayMark inc.proto = true → TcpProtoSpec.ecnMayMark inc'.proto = true)
    (recvNext : row'.recv.next = row.recv.next) (recvEdge : row'.recv.edge = row.recv.edge)
    (recvIrs : row'.recv.irs = row.recv.irs) (fromTw : row'.reopen.from_tw = row.reopen.from_tw)
    (recvFin : row'.recv.fin = row.recv.fin) (ackTimer : row'.timers.ack = row.timers.ack)
    (ackOwed : row.ack_owed = true → row'.ack_owed = true)
    (lastAck : row'.last_ack_sent = row.last_ack_sent)
    (offer : TcpLayerUser.connSynTimestampOffer row' = TcpLayerUser.connSynTimestampOffer row)
    (tsBytes : row'.send_cold.ts_bytes = row.send_cold.ts_bytes)
    (tsBytesAt : row'.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at)
    (closingNoText : TcpLayerTopRowReads.ClosingNoText row →
      TcpLayerTopRowReads.ClosingNoText row')
    (retransmit : row'.timers.retransmit = row.timers.retransmit)
    (hold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (reduced : row'.ecn.reduced_until = row.ecn.reduced_until)
    (isn : row'.isn = row.isn)
    (rto : row'.rtt.rto = row.rtt.rto)
    (earlyFin : row'.recv_cold.early_fin = row.recv_cold.early_fin)
    (noRed : (row.state = .SynSent ∨ row.state = .SynReceived) → row.send.max = row.send.iss →
      row.isn = .Due → ∀ e ∈ es, TcpLayerTopRowReads.NoRedEntry e :=
      by intro _ _ _ e he; simp at he)
    (opened : row'.opened = row.opened := by rfl)
    (chosen : row'.incarnation.isn_chosen_at = row.incarnation.isn_chosen_at := by rfl)
    (persist : row.state = .SynSent ∨ row.state = .SynReceived →
      row'.timers.persist = row.timers.persist := by exact fun _ => rfl)
    (cursor : TcpLayerTopRowReads.TimeoutResendCursor row → TcpLayerTopRowReads.TimeoutResendCursor row' := by
      exact fun o => TcpLayerTopRowReads.timeoutResendCursor_of_same o rfl rfl rfl rfl rfl)
    (resendEq : row'.incarnation.resend = row.incarnation.resend := by rfl)
    (creditEq : row'.send_cold.limited_credit = row.send_cold.limited_credit := by rfl)
    (budgetEq : row'.send_cold.ep_seg_budget = row.send_cold.ep_seg_budget := by rfl)
    (sentEq : row'.send_cold.ep_seg_sent = row.send_cold.ep_seg_sent := by rfl)
    (partialEq : row'.send_cold.ep_partial = row.send_cold.ep_partial := by rfl)
    (limitedEq : (row.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0 →
      (row'.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0 := by intro h; exact h)
    (rxtEq : row'.send_cold.rxt = row.send_cold.rxt := by rr_keep)
    (fsaEq : row'.send_cold.first_syn_ack = row.send_cold.first_syn_ack := by rr_keep)
    (earlyEq : row'.early = row.early := by rr_keep)
    (advisedKept : (row'.send.una.val < row'.send.max.val ∨ row'.retrans.first_handoff = .Deferred) →
      row'.retrans.r1_advised = true → row'.settings.reports = .On →
      row.retrans.r1_advised = true ∧ row.settings.reports = .On := by rr_adv)
    (iwRow : TcpLayerTopRowIwCount.IwCount row inc' → TcpLayerTopRowIwCount.IwCount row' inc' := by iw_row)
    (ltRow : TcpLayerTopRowIwCount.LtCredit row inc' → TcpLayerTopRowIwCount.LtCredit row' inc' := by lt_row)
    (ackSource : row.state = .SynReceived → row'.ack_owed = true → row.ack_owed = true :=
      by intro _ flag; exact flag)
    (timerStart : TcpLayerTopRowRecovery.TimerStart row inc → TcpLayerTopRowRecovery.TimerStart row' inc' := by timer_keep)
    (holdStart : TcpLayerTopRowRecovery.HoldStart row inc → TcpLayerTopRowRecovery.HoldStart row' inc' := by hold_keep)
    (may : TcpLayerTopRowRecovery.MaySendUna row' → TcpLayerTopRowRecovery.MaySendUna row := by may_keep) :
    RowRecords deviceMtu lwE row' inc' :=
  rowRecords_of_append_finAckOwed (may := may) (timerStart := timerStart) (holdStart := holdStart) (iwRow := iwRow) (ltRow := ltRow) (advisedKept := advisedKept) (rxtEq := rxtEq) (fsaEq := fsaEq) (earlyEq := earlyEq) (resendEq := resendEq)
    (creditEq := creditEq) (budgetEq := budgetEq) (sentEq := sentEq) (partialEq := partialEq)
    (limitedEq := limitedEq)
    (unheld := fun o => TcpLayerTopRowReads.synRecvUnheld_of_same o state hold)
    (synTimers := fun o st => by rw [ackTimer, persist (state ▸ st), probes]; exact o (state ▸ st)) h state send congestion (.of_eq retrans) sendCold agreedRow ends ka
    probes ece clock challenge synSent probeSeen answered effProbes crossing awaited karnUnsampled
    rtoEst lastSend board agreed log quiet noPath mono recvNext recvEdge recvIrs fromTw
    (fun old => TcpLayerTopRowReads.finAckOwed_of_same old state recvFin ackTimer ackOwed)
    lastAck offer tsBytes tsBytesAt closingNoText
    (fun old => old.append_quiet state send retransmit hold (by rw [retrans]) (by rw [retrans])
      agreed log quiet)
    (fun old => old.of_same (fun four => state ▸ four) (by rw [send]) (by rw [send])
      (by rw [retrans]) (by rw [retrans]) retransmit)
    (fun old => TcpLayerTopRowReads.synAckAck_of_step old state
      (fun member => by
        rw [agreed, show inc'.proto = proj (entries inc.log ++ es) from congrArg proj log,
          owedReplies_append_quiet _ _ _ quiet] at member
        exact member)
      (by rw [send]) (by rw [send]) ackOwed (by rw [send]) fsaEq
      (fun received _ flag => .inr ⟨ackSource received flag, fun _ member => by
        rw [agreed, show inc'.proto = proj (entries inc.log ++ es) from congrArg proj log,
          owedReplies_append_quiet _ _ _ quiet]
        exact member⟩))
    (fun old => TcpLayerTopRowReads.seatReads_of_append old state (by rw [send]) (by rw [send])
      reduced isn (by rw [retrans]) (by rw [congestion]; exact id) hold agreed es log noRed)
    (fun old => TcpLayerTopRowReads.rtoArmed_of_same old state hold (by rw [send]) (by rw [send])
      retransmit rto clock)
    (fun old => TcpLayerTopRowReads.issGuard_of_same old state (by rw [send]) (by rw [send]) hold
      congestion (by rw [send]) (by rw [send]) reduced)
    earlyFin recvFin
    (fun o => TcpLayerTopRowReads.isnDuePassive_of_same o state (by rw [send]) (by rw [send]) isn
      opened fromTw)
    (fun o => TcpLayerTopRowReads.fastRecoverLtRu_of_same o state agreedRow congestion reduced)
    (fun _ => ⟨isn, chosen⟩) cursor

/-- A SEND or RECEIVE call, answered or refused, is quiet. -/
theorem quiet_of_dataUser {e : Entry Msg} (he : TcpLayerTopDataRfc.IsDataUserEntry e) :
    TcpLayerTopRowRecovery.Quiet e := by
  rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
    exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩

theorem not_sent_of_dataUser {e : Entry Msg} (he : TcpLayerTopDataRfc.IsDataUserEntry e) :
    ∀ z m, e ≠ .sent z m := by
  rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
    exact fun _ _ => nofun

theorem not_path_of_dataUser {e : Entry Msg} (he : TcpLayerTopDataRfc.IsDataUserEntry e) :
    ∀ t n, e ≠ .wire (.pathMtuReduced t n) ∧ e ≠ .wire (.pathMtuConfirmed t n) := by
  rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
    exact fun _ _ => ⟨nofun, nofun⟩

/-- **The kit for a SEND or RECEIVE call** (answered or refused) that keeps the fields the
records read: the log gains the call, which is no protocol event, and the row keeps its
records. The SYN-SENT clause is the caller's (`synSent`), from the old row's. -/
theorem orphanDeadlineStep_dataUser {B E : Type}
    {row next : conn.Conn B E} {inc extended : Inc Msg} {event : Entry Msg}
    (kind : TcpLayerTopDataRfc.IsDataUserEntry event)
    (log : entries extended.log = entries inc.log ++ [event]) (agreed : extended.agreed = inc.agreed)
    (state : next.state = row.state) (owner : next.orphaned = row.orphaned)
    (timer : next.timers.time_wait = row.timers.time_wait) (marker : next.tw_at_far = row.tw_at_far) :
    OrphanDeadlineStep row next inc extended :=
  TcpLayerTopTimersTickCloseRow.orphanDeadlineStep_quiet log agreed
    (TcpLayerTopDataRfc.isDataUserEntry_isReaction_false kind)
    (TcpLayerTopDataRfc.isDataUserEntry_event?_none kind) state owner timer marker

theorem rowRecords_of_snoc_dataUser {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {e : Entry Msg} (h : RowRecords deviceMtu lwE row inc) (he : TcpLayerTopDataRfc.IsDataUserEntry e)
    (state : row'.state = row.state) (send : row'.send = row.send)
    (congestion : row'.congestion = row.congestion) (retrans : row'.retrans = row.retrans)
    (sendCold : SendColdKept row row') (agreedRow : row'.agreed = row.agreed)
    (ends : row'.ends = row.ends) (ka : row'.keep_alive_ms = row.keep_alive_ms)
    (probes : row'.probes_unanswered = row.probes_unanswered)
    (ecn : row'.ecn = row.ecn) (clock : row.now.val ≤ row'.now.val)
    (challenge : row'.challenge = row.challenge)
    (synSent : (row.state = .SynSent → TcpLayerTopRowReads.SynSentFresh row inc) →
      row'.state = .SynSent → TcpLayerTopRowReads.SynSentFresh row' inc')
    (answered : row'.probe_answered = row.probe_answered)
    (karn : row'.karn = row.karn) (rtt : row'.rtt = row.rtt)
    (lastSend : row'.incarnation.last_send = row.incarnation.last_send)
    (sacked : row'.sacked = row.sacked)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ [e])
    (recvNext : row'.recv.next = row.recv.next) (recvEdge : row'.recv.edge = row.recv.edge)
    (recvIrs : row'.recv.irs = row.recv.irs) (fromTw : row'.reopen.from_tw = row.reopen.from_tw)
    (recvFin : row'.recv.fin = row.recv.fin) (ackTimer : row'.timers.ack = row.timers.ack)
    (ackOwed : row.ack_owed = true → row'.ack_owed = true)
    (lastAck : row'.last_ack_sent = row.last_ack_sent)
    (offer : TcpLayerUser.connSynTimestampOffer row' = TcpLayerUser.connSynTimestampOffer row)
    (tsBytes : row'.send_cold.ts_bytes = row.send_cold.ts_bytes)
    (tsBytesAt : row'.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at)
    (closingNoText : TcpLayerTopRowReads.ClosingNoText row →
      TcpLayerTopRowReads.ClosingNoText row')
    (retransmit : row'.timers.retransmit = row.timers.retransmit)
    (isn : row'.isn = row.isn)
    (earlyFin : row'.recv_cold.early_fin = row.recv_cold.early_fin)
    (opened : row'.opened = row.opened := by rfl)
    (chosen : row'.incarnation.isn_chosen_at = row.incarnation.isn_chosen_at := by rfl)
    (persist : row.state = .SynSent ∨ row.state = .SynReceived →
      row'.timers.persist = row.timers.persist := by exact fun _ => rfl)
    (cursor : TcpLayerTopRowReads.TimeoutResendCursor row → TcpLayerTopRowReads.TimeoutResendCursor row' := by
      exact fun o => TcpLayerTopRowReads.timeoutResendCursor_of_same o rfl rfl rfl rfl rfl)
    (resendEq : row'.incarnation.resend = row.incarnation.resend := by rfl)
    (creditEq : row'.send_cold.limited_credit = row.send_cold.limited_credit := by rfl)
    (budgetEq : row'.send_cold.ep_seg_budget = row.send_cold.ep_seg_budget := by rfl)
    (sentEq : row'.send_cold.ep_seg_sent = row.send_cold.ep_seg_sent := by rfl)
    (partialEq : row'.send_cold.ep_partial = row.send_cold.ep_partial := by rfl)
    (limitedEq : (row.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0 →
      (row'.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0 := by intro h; exact h)
    (rxtEq : row'.send_cold.rxt = row.send_cold.rxt := by rr_keep)
    (fsaEq : row'.send_cold.first_syn_ack = row.send_cold.first_syn_ack := by rr_keep)
    (earlyEq : row'.early = row.early := by rr_keep)
    (advisedKept : (row'.send.una.val < row'.send.max.val ∨ row'.retrans.first_handoff = .Deferred) →
      row'.retrans.r1_advised = true → row'.settings.reports = .On →
      row.retrans.r1_advised = true ∧ row.settings.reports = .On := by rr_adv)
    (iwRow : TcpLayerTopRowIwCount.IwCount row inc' → TcpLayerTopRowIwCount.IwCount row' inc' := by iw_row)
    (ltRow : TcpLayerTopRowIwCount.LtCredit row inc' → TcpLayerTopRowIwCount.LtCredit row' inc' := by lt_row)
    (ackSource : row.state = .SynReceived → row'.ack_owed = true → row.ack_owed = true :=
      by intro _ flag; exact flag)
    (flag : inc.own.any Ev.isRebuilt = inc'.own.any Ev.isRebuilt := by cookie_flag)
    (may : TcpLayerTopRowRecovery.MaySendUna row' → TcpLayerTopRowRecovery.MaySendUna row := by may_keep) :
    RowRecords deviceMtu lwE row' inc' := by
  have hproto : inc'.proto = inc.proto := by
    change proj (entries inc'.log) = proj (entries inc.log)
    rw [log]
    exact TcpLayerTopDataUserHelpers.proj_snoc_dataUser _ he
  have quiet : ∀ x ∈ [e], TcpLayerTopRowRecovery.Quiet x := by
    intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact quiet_of_dataUser he
  refine rowRecords_of_append
    (timerStart := fun o => o.of_append agreed log
      (TcpLayerTopRowRecovery.noSample_of_all fun x member => by
        rw [List.mem_singleton.mp member]
        rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl)
      (fun f => ⟨state ▸ f.1, fun t => f.2 (state.trans t)⟩) (by rw [send]) (by rw [send])
      (by rw [retrans]) (by rw [retrans]) retransmit (by rw [rtt])
      (.of_quiet fun _ _ member => TcpLayerTopRowRecovery.not_received (quiet _ member) _ _ rfl)
      fun x member => by
        rw [List.mem_singleton.mp member]
        rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> nofun)
    (holdStart := fun o => o.of_append agreed log (·.quiet fun _ _ member =>
        TcpLayerTopRowRecovery.not_received (quiet _ member) _ _ rfl)
      (fun x member => by
        rw [List.mem_singleton.mp member]
        rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl)
      (TcpLayerTopRowRecovery.noSample_of_all fun x member => by
        rw [List.mem_singleton.mp member]
        rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl)
      (fun f => ⟨state ▸ f.1, fun t => f.2 (state.trans t)⟩) ⟨by rw [ecn], by rw [ecn]⟩
      (by rw [send]; exact fun idle => ⟨idle, fun _ => retransmit⟩)
      (by rw [retrans, rtt]; exact fun _ put => ⟨put, rfl⟩))
    (chosen := chosen) (ackSource := ackSource) (may := may) (iwRow := iwRow) (ltRow := ltRow) (advisedKept := advisedKept) (cursor := cursor) (rxtEq := rxtEq) (fsaEq := fsaEq) (earlyEq := earlyEq) (resendEq := resendEq) (creditEq := creditEq) (budgetEq := budgetEq) (sentEq := sentEq) (partialEq := partialEq) (limitedEq := limitedEq) h state send congestion retrans sendCold agreedRow ends ka probes
    (by rw [ecn]) clock challenge (synSent h.2.1.syn_sent) (by rw [retrans]) answered
    (by unfold TcpLayerTopDataGeneralGoProcAlive.effProbeSent; rw [hproto, agreed])
    (fun old => TcpLayerTopRowReads.crossingTaken_of_same old state
      sendCold.crossing
      (by rw [hproto]) (by rw [hproto]; exact id))
    (fun old => TcpLayerTopRowReads.crossingAwaited_of_same old state
      sendCold.crossing
      (by rw [hproto]) (by rw [hproto]; exact id))
    (fun old => TcpLayerTopRowRecovery.karnUnsampled_snoc (flag := flag) old (fun four => state ▸ four)
      (by rw [agreedRow]) karn (by rw [send]) (by rw [send]) agreed log (not_sent_of_dataUser he))
    (fun old => TcpLayerTopRowRecovery.rtoEst_of_same old (fun four => state ▸ four) rtt
      (by rw [agreed, log,
        (TcpLayerTopDataUserHelpers.retrans_rto_snoc_dataUser tcpEndpointConfig.rto inc.agreed
          (entries inc.log) he).2.2.2.1]))
    lastSend (by rw [sacked]) agreed log quiet
    (fun x hx => by
      rw [List.mem_singleton] at hx
      subst hx
      exact not_path_of_dataUser he)
    (fun hm => by rw [hproto]; exact hm) recvNext recvEdge recvIrs fromTw recvFin ackTimer ackOwed
    lastAck offer tsBytes tsBytesAt closingNoText retransmit (by rw [ecn]) (by rw [ecn]) isn
    (by rw [rtt]) earlyFin (fun _ _ _ x hx => by
      rw [List.mem_singleton] at hx
      subst hx
      rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial)
    opened persist

/-! ## Clock and local idle setting updates -/

abbrev rowWithIdleSettings {B E : Type} (row : conn.Conn B E) (now : U64)
    (interval : U64 := row.settings.keep_alive_intvl_ms)
    (probes : U8 := row.settings.keep_alive_probes)
    (idle : U64 := row.timers.idle) (wake : U64 := row.timers.wake)
    (keepAlive : U64 := row.keep_alive_at) (userTimeout : U64 := row.user_timeout_at) :
    conn.Conn B E :=
  { row with
    now := now,
    settings := { row.settings with keep_alive_intvl_ms := interval, keep_alive_probes := probes },
    incarnation := { row.incarnation with
      timers := { row.timers with idle := idle, wake := wake },
      keep_alive_at := keepAlive, user_timeout_at := userTimeout } }

/-- A local SET changes only keep-alive retry options and idle scheduling. -/
theorem local_setting_shape {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row next : conn.Conn B E} {setting : fictionet_interface_streams.tcp.TcpSetting}
    (applied : conn.Conn.apply_setting bR bM eR eM row setting = ok next)
    (localSetting : tcpSettingAsk setting = .setLocal) :
    next = rowWithIdleSettings row next.now next.settings.keep_alive_intvl_ms
      next.settings.keep_alive_probes next.timers.idle next.timers.wake next.keep_alive_at next.user_timeout_at := by
  cases setting <;> try solve | simp [tcpSettingAsk] at localSetting
  case R1Ms =>
    rw [conn.Conn.apply_setting_eq] at applied
    rw [(TcpLayerScoreboard.ok_inj applied).symm]
  case KeepAliveIntvlMs ms =>
    rw [conn.Conn.apply_setting_eq] at applied
    dsimp only at applied
    rw [TcpEffect.set_keep_alive_intvl_eq] at applied
    dsimp only at applied
    split at applied <;> rw [(TcpLayerScoreboard.ok_inj applied).symm]
  case KeepAliveProbes =>
    rw [conn.Conn.apply_setting_eq] at applied
    dsimp only at applied
    rw [TcpEffect.set_keep_alive_probes_eq] at applied
    rw [(TcpLayerScoreboard.ok_inj applied).symm]
  case KeepAliveMs ms =>
    by_cases off : ms.val = U64.max <;> simp [tcpSettingAsk, off] at localSetting
  case HopLimit limit =>
    cases limit with
    | Default => simp [tcpSettingAsk] at localSetting
    | Set value =>
      have zero : value = 0#u8 := by
        by_contra notZero
        have nonzero : value.val ≠ 0 := fun h => notZero (UScalar.eq_of_val_eq h)
        simp [tcpSettingAsk, nonzero] at localSetting
      unfold conn.Conn.apply_setting conn.Conn.set_hop_limit at applied
      simp only [zero, ↓reduceIte, bind_ok] at applied
      rw [(TcpLayerScoreboard.ok_inj applied).symm]

/-- A monotone clock and local idle settings preserve the row's records against the same log. -/
theorem rowRecords_of_bump {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row : conn.Conn Bf Rn} {inc : Inc Msg} (x : U64)
    (hx : row.now.val ≤ x.val) (h : RowRecords deviceMtu lwE row inc)
    (interval : U64 := row.settings.keep_alive_intvl_ms)
    (probes : U8 := row.settings.keep_alive_probes)
    (idle : U64 := row.timers.idle) (wake : U64 := row.timers.wake)
    (keepAlive : U64 := row.keep_alive_at) (userTimeout : U64 := row.user_timeout_at) :
    RowRecords deviceMtu lwE (rowWithIdleSettings row x interval probes idle wake keepAlive userTimeout) inc :=
  rowRecords_of_append (es := []) h rfl rfl rfl rfl (SendColdKept.of_eq rfl) rfl rfl rfl rfl rfl hx rfl
    (fun st => TcpLayerTopRowReads.synSent_of_same h.2.1.syn_sent id id rfl rfl rfl rfl rfl rfl rfl id
      rfl rfl hx rfl rfl rfl id rfl rfl (fun o => TcpLayerTopRowReads.ourSynIss_of_send o rfl) rfl rfl id id id (fun _ => id) st)
    rfl rfl rfl id id id id rfl rfl rfl (by simp) (by simp) (by simp) id rfl rfl rfl rfl rfl rfl id
    rfl rfl rfl rfl id rfl rfl rfl rfl rfl rfl

theorem lastRecords_of_bump {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row : conn.Conn Bf Rn} {L : List (Inc Msg)} (x : U64)
    (hx : row.now.val ≤ x.val) (h : LastRecords deviceMtu lwE row L)
    (interval : U64 := row.settings.keep_alive_intvl_ms)
    (probes : U8 := row.settings.keep_alive_probes)
    (idle : U64 := row.timers.idle) (wake : U64 := row.timers.wake)
    (keepAlive : U64 := row.keep_alive_at) (userTimeout : U64 := row.user_timeout_at) :
    LastRecords deviceMtu lwE (rowWithIdleSettings row x interval probes idle wake keepAlive userTimeout) L :=
  h.of_kept (fun _ _ r => rowRecords_of_bump x hx r interval probes idle wake keepAlive userTimeout)

/-- **The records over a step that moves only clocks** (`TcpLayerTopCloseFrame.Step`):
every row of the new host is a row of the old one with a later clock, under the same logs. -/
theorem recordsInv_of_closeStep {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    (hold : RecordsInv deviceMtu laws s cs) (hs : TcpLayerTopCloseFrame.Step mem s s') :
    RecordsInv deviceMtu laws s' cs := by
  intro i r' slot
  obtain ⟨r, slot0, hb⟩ := TcpLayerTopCloseFrame.slot_back hs slot
  obtain ⟨x, rfl, hx, -⟩ := TcpLayerTopCloseFrame.bumped_cases hb
  exact ⟨lastRecords_of_bump x hx (hold.records i r slot0),
    (hold.ends i r slot0).of_kept rfl rfl rfl rfl id rfl⟩

end

#print axioms rxs_snoc_quiet
#print axioms rowRecords_of_append_finAckOwed
#print axioms rowRecords_of_append
#print axioms rowRecords_of_snoc_dataUser
#print axioms rowRecords_of_bump
#print axioms recordsInv_of_closeStep

end TcpLayerTopRowsInvPlusSteps

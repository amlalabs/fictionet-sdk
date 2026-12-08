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

Producers of `RowRecords` and `LastRecords` for a row a step rewrites: the
saved TIME-WAIT estimator at the reopen, a step that keeps every field the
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

namespace TcpLayerTopRowsInvPlusSteps

section
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}

/-! ## The saved estimator at the reopen

A TIME-WAIT row that a new SYN reopens (RFC 9293 section 3.6.1, RFC 6191) saves
its incarnation; its record gains the new log after the TIME-WAIT log
`prev`. The saved estimator is the TIME-WAIT row's, and `prev` without its
last entry reads as the TIME-WAIT row's last log, so its `RtoEst` is the
saved clause. -/

/-- **The saved estimator and pre-reopen `TIME-WAIT` records at the reopen.** -/
theorem savedEst_of_reopen {row tw : conn.Conn Bf Rn} {L : List (Inc Msg)} {twInc : Inc Msg}
    (hrto : TcpLayerTopRowRecovery.RtoEst tw twInc) (four : HasFourTuple tw.state)
    (hsv : ∀ sv, row.reopen.saved = some sv → sv.rtt = tw.rtt)
    (hprev : ∀ pre prev inc, L = pre ++ [prev, inc] →
      prev.agreed = twInc.agreed ∧ entries prev.log.dropLast = entries twInc.log)
    (htwRec : ∀ pre prev inc, L = pre ++ [prev, inc] → ∀ sv, row.reopen.saved = some sv →
      SavedTwRecords sv prev row.now.val) :
    SavedEst row L := by
  intro _ _ sv pre prev inc hs hL
  obtain ⟨ha, he⟩ := hprev pre prev inc hL
  exact ⟨by rw [hsv sv hs, ha, he]; exact hrto four, htwRec pre prev inc hL sv hs⟩

/-- The TIME-WAIT log with one more event, without it, is the TIME-WAIT log. -/
theorem extendLast_log_dropLast (c : Inc Msg) (e : Ev Msg) :
    (TcpLayerTopRecoverable.extendLast c e).log.dropLast = c.log := by
  show (c.carried ++ (c.own ++ [e])).dropLast = c.carried ++ c.own
  rw [← List.append_assoc]; simp

/-- Every field of `SavedTwRecords` holds at `TIME-WAIT` reopen (`prev = extendLast twInc e`,
`sv = tw.incarnation`, `tw.now.val ≤ nowVal`) directly from the `TIME-WAIT` row's `RowRecords`. -/
theorem savedTwRecords_of_reopen {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {tw : conn.Conn Bf Rn} {twInc : Inc Msg} {e : Ev Msg} {nowVal : Nat}
    (old : RowRecords lwE tw twInc)
    (htw : tw.state = .TimeWait)
    (hunaMax : tw.send.una = tw.send.max)
    (hnow : tw.now.val ≤ nowVal) :
    SavedTwRecords tw.incarnation (TcpLayerTopRecoverable.extendLast twInc e) nowVal := by
  have four : HasFourTuple tw.state := by rw [htw]; trivial
  have hdrop : (TcpLayerTopRecoverable.extendLast twInc e).log.dropLast = twInc.log :=
    extendLast_log_dropLast twInc e
  have hag : (TcpLayerTopRecoverable.extendLast twInc e).agreed = twInc.agreed := rfl
  have hno_hf : tw.retrans.first_handoff = .None := old.2.1.tw_no_handoff htw
  refine
    { probes_zero := old.2.1.tw_probes_zero htw
      no_handoff := hno_hf
      deferred_none := by rw [hag, hdrop]; exact (old.1.handoff_sync four hunaMax).2 hno_hf
      ecn_off_quiet := old.2.1.ecn_off_quiet four
      ecn_may_mark := by
        rw [hdrop]
        exact old.2.1.ecn_may_mark four (by rw [htw]; exact conn.State.noConfusion)
          (TcpLayerTopRowReads.ecnMayMarkReady_of_not_synRecv (by rw [htw]; exact conn.State.noConfusion))
      challenge_window := Nat.le_trans (old.2.1.challenge_sync four).1 hnow
      challenge_count := fun rb k => by
        rw [hag, hdrop]; exact (old.2.1.challenge_sync four).2 rb k
      probe_seen := by
        change tw.retrans.probe_seen = true ↔
          ((withPrefix (proj (entries (TcpLayerTopRecoverable.extendLast twInc e).log.dropLast))).any
            fun pe => match pe.2 with
              | .sent x => isEffProbe (TcpLayerTopRecoverable.extendLast twInc e).agreed pe.1 x.seg
              | _ => false) = true
        rw [hag, hdrop]; exact (old.2.1.probe_sync four).1
      probe_answered := (old.2.1.probe_sync four).2
      newreno_sync := fun hlt => by rw [hag, hdrop]; exact old.1.newreno_sync four hlt
      limited_sync := fun hest hloss hdup => by
        rw [hag, hdrop] at hest hloss hdup ⊢
        exact old.1.limited_sync four hest hloss hdup
      rto_sync := fun hlt rp hrp => by
        rw [hag, hdrop] at hrp; exact old.1.rto_sync four hlt rp hrp
      last_send_sync := fun t0 ht0 => by
        rw [hdrop] at ht0; exact old.1.last_send_sync four t0 ht0
      syn_prefix := by rw [hag, hdrop]; exact (old.1.deferred_origin four).syn_prefix_sync
      shift_off := old.2.1.shift_off four (by rw [htw]; exact conn.State.noConfusion)
      resent :=
        have idle : tw.send.max.val ≤ tw.send.una.val := Nat.le_of_eq (congrArg UScalar.val hunaMax.symm)
        ⟨(old.1.resent_sync four).2.1, (old.1.resent_sync four).2.2.1,
          by rw [hag, hdrop]; exact old.1.resent_sync.bit_off four idle,
          old.1.resent_sync.not_timeout four idle⟩
      sack_nil := by
        rw [hag, hdrop]
        exact old.2.2.2.hist_nil_of_una_eq_max four (by rw [hunaMax])
      r1_advice := fun nx cnt pa => by
        rw [hag, hdrop] at cnt pa ⊢
        exact old.1.r1.advice four nx cnt pa (fun s => by
          have h1 := s.1; have h2 := s.2.1
          rw [← h1, hunaMax] at h2; exact Nat.lt_irrefl _ h2)
      r1_report := by rw [hag, hdrop]; exact old.1.r1.report four
      idle_probe_far := (old.1.deferred_origin four).idle_probe_far four
      fin_past_iss := old.2.1.fin_past_iss four
      fast_una_le := old.2.1.fast_una_le four
      cwnd_le_largest := old.2.1.cwnd_le_largest four
      cwnd_floor := old.2.1.cwnd_floor four
      mss_pos := old.2.1.mss_pos four
      fast_recover_lt_ru := old.2.1.fast_recover_lt_ru four
      dup_zero := by rw [hag, hdrop]; exact old.1.dup_idle four hunaMax,
      karn_unsampled := by rw [hag, hdrop]; exact old.1.karn_unsampled four,
      fast_gate := ⟨(old.1.fast_gate four).1,
        (old.1.fast_gate four).2.1 (by rw [htw]; exact conn.State.noConfusion),
        (old.1.fast_gate four).2.2.1⟩ }

/-- `savedEst_of_reopen` for the record `pre ++ [extendLast twInc e, inc']`: the
TIME-WAIT log took the reopening event `e`, then the new log `inc'` started. -/
theorem savedEst_of_reopen_extendLast {row tw : conn.Conn Bf Rn} {pre : List (Inc Msg)}
    {twInc inc' : Inc Msg} {e : Ev Msg}
    (hrto : TcpLayerTopRowRecovery.RtoEst tw twInc) (four : HasFourTuple tw.state)
    (hsv : ∀ sv, row.reopen.saved = some sv → sv.rtt = tw.rtt)
    (htwRec : ∀ sv, row.reopen.saved = some sv →
      SavedTwRecords sv (TcpLayerTopRecoverable.extendLast twInc e) row.now.val) :
    SavedEst row (pre ++ [TcpLayerTopRecoverable.extendLast twInc e, inc']) := by
  refine savedEst_of_reopen hrto four hsv (fun pre0 prev inc0 hL => ?_) (fun pre0 prev inc0 hL sv hs => ?_)
  · obtain ⟨-, h2⟩ := List.append_inj' hL rfl
    obtain rfl := (List.cons.inj h2).1
    exact ⟨rfl, by rw [extendLast_log_dropLast]⟩
  · obtain ⟨-, h2⟩ := List.append_inj' hL rfl
    obtain rfl := (List.cons.inj h2).1
    exact htwRec sv hs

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
  resent : row'.send_cold.timer_resent_end = row.send_cold.timer_resent_end
  round_until : row'.send_cold.ep_round_until = row.send_cold.ep_round_until
  round_last : row'.send_cold.ep_last_seq = row.send_cold.ep_last_seq

theorem SendColdKept.of_eq {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    (h : row'.send_cold = row.send_cold) : SendColdKept row row' :=
  ⟨by rw [h], by rw [h], by rw [h], by rw [h], by rw [h], by rw [h], by rw [h], by rw [h]⟩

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
theorem synAckHead_append_quiet (a : Agreed) (tr es : List (Entry Msg))
    (quiet : ∀ e ∈ es, TcpLayerTopRowRecovery.Quiet e)
    (h : TcpLayerTopRowSynUnacked.SynAckHeadLog a (proj tr)) :
    TcpLayerTopRowSynUnacked.SynAckHeadLog a (proj (tr ++ es)) := by
  have hp : proj (tr ++ es) = proj tr ++ proj es := by
    unfold proj; rw [List.filterMap_append]
  rw [hp]
  refine TcpLayerTopRowSynUnacked.head_append_noRx _ _ ?_ h
  intro ev hev
  unfold proj at hev
  obtain ⟨e, he, hee⟩ := List.mem_filterMap.1 hev
  rcases (quiet e he).1 with hn | ⟨t, rfl⟩
  · rw [hn] at hee; cases hee
  · cases hee; rfl

/-- Quiet entries owe no <SYN,ACK> that was not owed before them. -/
theorem synAck_mem_append_quiet (a : Agreed) (tr es : List (Entry Msg))
    (quiet : ∀ e ∈ es, TcpLayerTopRowRecovery.Quiet e)
    (h : Reply.synAck ∈ owedReplies a (proj (tr ++ es))) : Reply.synAck ∈ owedReplies a (proj tr) := by
  have hp : proj (tr ++ es) = proj tr ++ proj es := by
    unfold proj; rw [List.filterMap_append]
  rw [hp] at h
  refine TcpLayerTopRowSynUnacked.mem_append_noRx _ _ ?_ h
  intro ev hev
  unfold proj at hev
  obtain ⟨e, he, hee⟩ := List.mem_filterMap.1 hev
  rcases (quiet e he).1 with hn | ⟨t, rfl⟩
  · rw [hn] at hee; cases hee
  · cases hee; rfl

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
    {es : List (Entry Msg)} (h : RowRecords lwE row inc)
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
    (effProbes : TcpLayerTopRowReads.effProbeAny inc'.agreed inc'.proto =
      TcpLayerTopRowReads.effProbeAny inc.agreed inc.proto)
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
    (synRecvIsn : row'.state = .SynReceived → row'.isn = row.isn := by intro _; rfl)
    (unheld : TcpLayerTopRowReads.SynRecvUnheld row → TcpLayerTopRowReads.SynRecvUnheld row' := by
      exact fun o => TcpLayerTopRowReads.synRecvUnheld_of_same o rfl rfl)
    (synTimers : TcpLayerTopRowReads.SynTimersQuiet row → TcpLayerTopRowReads.SynTimersQuiet row' := by
      exact fun o => TcpLayerTopRowReads.synTimersQuiet_of_same o rfl rfl rfl rfl)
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
    (ltRow : TcpLayerTopRowIwCount.LtCredit row inc' → TcpLayerTopRowIwCount.LtCredit row' inc' := by lt_row) :
    RowRecords lwE row' inc' := by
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
  · exact recovery.append_quiet (iwRow := iwRow) (ltRow := ltRow) (advisedKept := advisedKept) (fun four => state ▸ four) (by rw [send]) (by rw [send])
      (by rw [send]) (by rw [send]) (by rw [congestion]) sendCold.limited
      (by rw [retrans]) (by rw [retrans])
      (by rw [retrans]) agreed log quiet (fun st => state ▸ st) (by rw [congestion])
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
  · refine TcpLayerTopRowReads.RowReads.frame reads ([.timersAck, .recvUnack, .recvColdUrgent, .opened, .ackOwed, .sendBuffer, .timersRetransmit, .rtt, .sendColdLoss, .recvColdInvalidAck] ++ TcpLayerTopRowReads.unreadParts)
      (by parts_by [state, send, congestion, retrans, sendCold.crossing, agreedRow, ka, probes, answered, recvNext, recvEdge, recvIrs, fromTw, lastAck, offer, tsBytes, tsBytesAt, earlyFin, recvFin, earlyEq])
      ([.isn, .activeTsOffer, .ecnHold, .reducedUntil, .persist, .resend, .timerResentEnd])
      (by xparts_by [retrans, challenge, ece, creditEq, fsaEq])
      ([.challenge, .ecnMark, .probes])
      (fun o ho => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl
        · exact TcpLayerTopRowReads.RObs.challenge_of_append agreed es log
        · exact mono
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
        (fun hm => by
          rw [agreed] at hm
          change Reply.synAck ∈ owedReplies inc.agreed (proj (entries inc'.log)) at hm
          rw [log] at hm
          exact synAck_mem_append_quiet inc.agreed _ es quiet hm)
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
          sendCold.prev_loss earlyFin (by rw [send]) (by rw [send]) (synRecvIsn st) st
    case rto_armed =>
      exact rtoArmed reads.rto_armed
    case iss_guard =>
      exact issGuard reads.iss_guard
    case syn_recv_lost =>
      have old := reads.syn_recv_lost
      exact TcpLayerTopRowReads.synRecvLost_of_log old state (by rw [congestion])
          (by rw [congestion]) (by rw [send]) (by rw [send]) (by rw [send])
          (by unfold ourSyns; rw [htx]) hrx
    case fw1_syn_cong =>
      have old := reads.fw1_syn_cong
      exact TcpLayerTopRowReads.fw1SynCong_of_kept old state congestion (by rw [agreedRow])
          sendCold.prev_loss (by rw [send]) (by rw [send]) (by rw [send])
          (by unfold ourSyns; rw [htx]) hrx
  · exact path.of_append (TcpLayerTopRowPath.RowPathCong.same_state state) (by rw [ends])
      sendCold.path (by rw [congestion]) (by rw [agreedRow]) log noPath
  · exact sack.of_quiet (fun four => state ▸ four) agreed log quiet send board resendEq
      (by rw [congestion]) rxtEq (by rw [congestion])

theorem rowRecords_of_append {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {es : List (Entry Msg)} (h : RowRecords lwE row inc)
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
    (effProbes : TcpLayerTopRowReads.effProbeAny inc'.agreed inc'.proto =
      TcpLayerTopRowReads.effProbeAny inc.agreed inc.proto)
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
    (persist : row'.timers.persist = row.timers.persist := by rfl)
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
    (ltRow : TcpLayerTopRowIwCount.LtCredit row inc' → TcpLayerTopRowIwCount.LtCredit row' inc' := by lt_row) :
    RowRecords lwE row' inc' :=
  rowRecords_of_append_finAckOwed (iwRow := iwRow) (ltRow := ltRow) (advisedKept := advisedKept) (rxtEq := rxtEq) (fsaEq := fsaEq) (earlyEq := earlyEq) (resendEq := resendEq)
    (creditEq := creditEq) (budgetEq := budgetEq) (sentEq := sentEq) (partialEq := partialEq)
    (limitedEq := limitedEq)
    (unheld := fun o => TcpLayerTopRowReads.synRecvUnheld_of_same o state hold)
    (synTimers := fun o => TcpLayerTopRowReads.synTimersQuiet_of_same o state ackTimer persist probes) h state send congestion retrans sendCold agreedRow ends ka
    probes ece clock challenge synSent probeSeen answered effProbes crossing awaited karnUnsampled
    rtoEst lastSend board agreed log quiet noPath mono recvNext recvEdge recvIrs fromTw
    (fun old => TcpLayerTopRowReads.finAckOwed_of_same old state recvFin ackTimer ackOwed)
    lastAck offer tsBytes tsBytesAt closingNoText
    (fun old => old.append_quiet state send retransmit hold (by rw [retrans]) (by rw [retrans])
      agreed log quiet)
    (fun old => old.of_same (fun four => state ▸ four) (by rw [send]) (by rw [send])
      (by rw [retrans]) (by rw [retrans]) retransmit)
    (fun old => TcpLayerTopRowReads.synAckAck_of_step old state
      (fun hm => by
        rw [agreed] at hm
        change Reply.synAck ∈ owedReplies inc.agreed (proj (entries inc'.log)) at hm
        rw [log] at hm
        exact synAck_mem_append_quiet inc.agreed _ es quiet hm)
      (by rw [send]) (by rw [send]) ackOwed (by rw [send]))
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
    (fun _ => isn) cursor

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
    {e : Entry Msg} (h : RowRecords lwE row inc) (he : TcpLayerTopDataRfc.IsDataUserEntry e)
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
    (persist : row'.timers.persist = row.timers.persist := by rfl)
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
    (ltRow : TcpLayerTopRowIwCount.LtCredit row inc' → TcpLayerTopRowIwCount.LtCredit row' inc' := by lt_row) :
    RowRecords lwE row' inc' := by
  have hproto : inc'.proto = inc.proto := by
    change proj (entries inc'.log) = proj (entries inc.log)
    rw [log]
    exact TcpLayerTopDataUserHelpers.proj_snoc_dataUser _ he
  have quiet : ∀ x ∈ [e], TcpLayerTopRowRecovery.Quiet x := by
    intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact quiet_of_dataUser he
  refine rowRecords_of_append (iwRow := iwRow) (ltRow := ltRow) (advisedKept := advisedKept) (cursor := cursor) (rxtEq := rxtEq) (fsaEq := fsaEq) (earlyEq := earlyEq) (resendEq := resendEq) (creditEq := creditEq) (budgetEq := budgetEq) (sentEq := sentEq) (partialEq := partialEq) (limitedEq := limitedEq) h state send congestion retrans sendCold agreedRow ends ka probes
    (by rw [ecn]) clock challenge (synSent h.2.1.syn_sent) (by rw [retrans]) answered
    (by unfold TcpLayerTopRowReads.effProbeAny; rw [hproto, agreed])
    (fun old => TcpLayerTopRowReads.crossingTaken_of_same old state
      sendCold.crossing
      (by rw [hproto]) (by rw [hproto]; exact id))
    (fun old => TcpLayerTopRowReads.crossingAwaited_of_same old state
      sendCold.crossing
      (by rw [hproto]) (by rw [hproto]; exact id))
    (fun old => TcpLayerTopRowRecovery.karnUnsampled_snoc old (fun four => state ▸ four)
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
    (hx : row.now.val ≤ x.val) (h : RowRecords lwE row inc)
    (interval : U64 := row.settings.keep_alive_intvl_ms)
    (probes : U8 := row.settings.keep_alive_probes)
    (idle : U64 := row.timers.idle) (wake : U64 := row.timers.wake)
    (keepAlive : U64 := row.keep_alive_at) (userTimeout : U64 := row.user_timeout_at) :
    RowRecords lwE (rowWithIdleSettings row x interval probes idle wake keepAlive userTimeout) inc :=
  rowRecords_of_append (es := []) h rfl rfl rfl rfl (SendColdKept.of_eq rfl) rfl rfl rfl rfl rfl hx rfl
    (fun st => TcpLayerTopRowReads.synSent_of_same h.2.1.syn_sent id id rfl rfl rfl rfl rfl rfl rfl id
      rfl rfl hx rfl rfl rfl id rfl rfl (fun o => TcpLayerTopRowReads.ourSynIss_of_send o rfl) rfl rfl id id id (fun _ => id) st)
    rfl rfl rfl id id id id rfl rfl rfl (by simp) (by simp) (by simp) id rfl rfl rfl rfl rfl rfl id
    rfl rfl rfl rfl id rfl rfl rfl rfl rfl rfl

theorem lastRecords_of_bump {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row : conn.Conn Bf Rn} {L : List (Inc Msg)} (x : U64)
    (hx : row.now.val ≤ x.val) (h : LastRecords lwE row L)
    (interval : U64 := row.settings.keep_alive_intvl_ms)
    (probes : U8 := row.settings.keep_alive_probes)
    (idle : U64 := row.timers.idle) (wake : U64 := row.timers.wake)
    (keepAlive : U64 := row.keep_alive_at) (userTimeout : U64 := row.user_timeout_at) :
    LastRecords lwE (rowWithIdleSettings row x interval probes idle wake keepAlive userTimeout) L :=
  h.of_kept (ReopenKept.of_same rfl rfl hx)
    (fun _ _ r => rowRecords_of_bump x hx r interval probes idle wake keepAlive userTimeout)

/-- **The records over a step that moves only clocks** (`TcpLayerTopCloseFrame.Step`):
every row of the new host is a row of the old one with a later clock, under the same logs. -/
theorem recordsInv_of_closeStep {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    (hold : RecordsInv laws s cs) (hs : TcpLayerTopCloseFrame.Step mem s s') :
    RecordsInv laws s' cs := by
  intro i r' slot
  obtain ⟨r, slot0, hb⟩ := TcpLayerTopCloseFrame.slot_back hs slot
  obtain ⟨x, rfl, hx, -⟩ := TcpLayerTopCloseFrame.bumped_cases hb
  exact lastRecords_of_bump x hx (hold i r slot0)

end

#print axioms rxs_snoc_quiet
#print axioms rowRecords_of_append_finAckOwed
#print axioms rowRecords_of_append
#print axioms rowRecords_of_snoc_dataUser
#print axioms savedEst_of_reopen
#print axioms savedEst_of_reopen_extendLast
#print axioms rowRecords_of_bump
#print axioms recordsInv_of_closeStep

end TcpLayerTopRowsInvPlusSteps

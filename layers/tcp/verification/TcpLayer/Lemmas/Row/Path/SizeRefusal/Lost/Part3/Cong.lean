import TcpLayer.Lemmas.Row.Path.SizeRefusal.Cong

/-! # The row's congestion facts across the record after a lost segment

A size refusal taken as a lost segment logs, after IP's refusal and the
reduction, the segment as `.sent tx more` and then the congestion record
`.congestion t c` when a congestion state is in force. The record carries
the row's own congestion values, and the row does not change between the
two log entries. These lemmas carry the row's congestion facts from the
log ending in the `.sent` to the log with the record:

* `sent_record_loss_episode`, `sent_record_counters`: the loss episode and
  the loss, ACK and timeout counters read as before (the `.sent` is the
  record's last trigger, so the record starts no fast recovery);
* `sent_record_congestion_history`: the congestion history
  (`rowCongestionHistory`), for a record that does not raise cwnd;
* `sent_record_cong_sync`: the row's `cong_sync` clause.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRecoverable

set_option autoImplicit false

namespace TcpLayerSizeRefusal

/-- A congestion record leaves the loss episode as it was. -/
theorem sent_record_loss_episode {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (current : CongestionVars) :
    lossEpisode a (tr ++ [.congestion t current]) = lossEpisode a tr := by
  unfold lossEpisode
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
  rfl

/-- A congestion record right after a `.sent` leaves the duplicate ACK count,
fast recovery and the timeout recovery point as they were: its last trigger
is the `.sent`, which starts no fast recovery. -/
theorem sent_record_counters {M : Type} (a : Agreed) (pre : List (Entry M)) (tx : Tx)
    (more : SendMore) (t : Nat) (current : CongestionVars) :
    let sent := pre ++ [.sent tx more]
    dupAcks a (sent ++ [.congestion t current]) = dupAcks a sent ∧
      inRecovery a (sent ++ [.congestion t current]) = inRecovery a sent ∧
      rtoRecoveryPoint a (sent ++ [.congestion t current]) = rtoRecoveryPoint a sent := by
  intro sent
  have notFast : fastRetransmitRecord a sent = false := by
    have trigger := lastTrigger_of_getLast
      (tr := sent) (e := .sent tx more) (by simp [sent]) rfl
    unfold fastRetransmitRecord
    rw [trigger]
  refine ⟨?_, ?_, ?_⟩
  · unfold dupAcks
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
    rfl
  · rw [TcpLayerTopCloseArriveOpenFinRfc.inRecovery_snoc_congestion, notFast, Bool.or_false]
  · unfold rtoRecoveryPoint
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
    rfl

/-- A congestion record that does not raise cwnd over the record in force
keeps the row's congestion history, the row unchanged. -/
theorem sent_record_congestion_history {B E : Type}
    {row : conn.Conn B E} {mid next : Inc Msg} {t : Nat}
    {previous current : CongestionVars}
    (history : rowCongestionHistory row mid)
    (log : entries next.log = entries mid.log ++ [.congestion t current])
    (agreement : next.agreed = mid.agreed)
    (prior : congestionNow (entries mid.log) = some previous)
    (window : current.cwnd ≤ previous.cwnd) :
    rowCongestionHistory row next := by
  obtain ⟨oldLoss, avoidance, repair⟩ := history
  let suffix : List (Entry Msg) := [.congestion t current]
  let trace := entries mid.log
  have whole : entries next.log = trace ++ suffix := log
  have beforeRecord : (trace ++ suffix).take trace.length = trace := List.take_left' rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold rowPreviousLoss
    rw [agreement, log, sent_record_loss_episode]
    exact oldLoss
  · unfold rowAvoidanceHistory at avoidance ⊢
    simp only [agreement, log]
    intro i tx more _ sent stream y lower upper occupied hstay
    have oldIndex : i < trace.length := by
      by_contra outside
      change ¬ i < (entries mid.log).length at outside
      rw [List.getElem?_append_right (by omega)] at sent
      have mem := List.mem_of_getElem? sent
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      cases mem
    rw [List.getElem?_append_left oldIndex] at sent
    rw [List.take_append_of_le_length (Nat.le_of_lt oldIndex)] at stream
    have bound := avoidance i tx more oldIndex sent stream y lower upper occupied
      (stay_of_prefix (by simp) hstay)
    dsimp only at bound ⊢
    constructor <;> intro h
    all_goals
      first
      | refine Eq.trans ?_ (bound.1 h)
      | refine Nat.le_trans ?_ ((bound.2 h).trans
          (TcpLayerTopTimersTickRtoRmiLog.maxSmssInRange_append_ge trace suffix i))
        apply Nat.le_of_eq
      simp only [List.length_append]
      apply repairHist_sum_append
      · intro k before
        rw [List.getElem?_append_left before, List.take_append_of_le_length (Nat.le_of_lt before)]
      · intro k lower upper
        change trace.length ≤ k at lower
        change k < trace.length + suffix.length at upper
        have short : suffix.length = 1 := rfl
        have atRecord : k = trace.length := by omega
        rw [List.getElem?_append_right lower, atRecord, Nat.sub_self, beforeRecord, prior]
        change (if _ then current.cwnd - previous.cwnd else 0) = 0
        rw [Nat.sub_eq_zero_of_le window, ite_self]
  · have noRepair (j : Nat) (x : Rx) (m : RecvMore) (found : suffix[j]? = some (.received x m)) :
        repairs mid.agreed ((trace ++ suffix).take (trace.length + j)) x = false := by
      have mem := List.mem_of_getElem? found
      simp only [suffix, List.mem_cons, List.not_mem_nil, or_false] at mem
      cases mem
    refine rowRepairHistory_append suffix repair log agreement (Nat.le_refl _) (Nat.le_refl _)
      (Or.inl rfl) (Nat.le_refl _) (Nat.le_refl _) id noRepair ?_
    intro j time cv pc found priorRecord
    cases j with
    | zero =>
      simp only [suffix, List.getElem?_cons_zero, Option.some.injEq, Entry.congestion.injEq] at found
      obtain ⟨_, rfl⟩ := found
      rw [Nat.add_zero, beforeRecord, prior] at priorRecord
      obtain rfl := Option.some.inj priorRecord
      exact window
    | succ j => simp [suffix] at found

/-- The row's `cong_sync` clause carries over a congestion record of the
row's own values appended right after a `.sent`, the row unchanged. -/
theorem sent_record_cong_sync {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn B E} {mid next : Inc Msg}
    {pre : List (Entry Msg)} {tx : Tx} {more : SendMore} {t : Nat} {current : CongestionVars}
    (before : TcpLayerTopFrame.Fld.holds lwB lwE l nm row mid .cong_sync)
    (midLog : entries mid.log = pre ++ [.sent tx more])
    (log : entries next.log = entries mid.log ++ [.congestion t current])
    (agreement : next.agreed = mid.agreed)
    (record : current.cwnd = row.congestion.cwnd.val ∧
      current.ssthresh = row.congestion.ssthresh.val ∧ current.smss = row.congestion.mss.val) :
    TcpLayerTopFrame.Fld.holds lwB lwE l' nm row next .cong_sync := by
  change HasFourTuple row.state → established next.agreed next.proto = true → _
  intro four connected
  have protocol : next.proto = mid.proto := by
    change proj (entries next.log) = proj (entries mid.log)
    rw [log, TcpLayerTopDataRfc.proj_append]
    exact List.append_nil _
  have midConnected : established mid.agreed mid.proto = true := by
    rw [agreement, protocol] at connected
    exact connected
  obtain ⟨⟨previous, prior, previousWindow, _, _⟩, fits, limit, dupLarge, dupSmall,
    recovery, recoveryEpisode, episode, rtoPoint, ackWindow, ackValue, history⟩ :=
    before four midConnected
  have noSent : ∀ e ∈ ([.congestion t current] : List (Entry Msg)), ∀ tx more, e ≠ .sent tx more := by
    intro e mem tx more found
    subst e
    simp at mem
  have counters := sent_record_counters mid.agreed pre tx more t current
  rw [← midLog] at counters
  have loss := sent_record_loss_episode mid.agreed (entries mid.log) t current
  have currentRead : congestionNow (entries next.log) = some current := by
    rw [log]
    exact TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_congestion _ _ _
  refine ⟨⟨current, currentRead, record⟩, fits, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    sent_record_congestion_history history log agreement prior
      (by rw [record.1, previousWindow])⟩
  · rw [agreement]
    exact limit
  · simpa only [agreement, log, counters.1] using dupLarge
  · simpa only [agreement, log, counters.1] using dupSmall
  · simpa only [agreement, log, counters.2.1, loss] using recovery
  · simpa only [agreement, log, counters.2.1, loss] using recoveryEpisode
  · intro ep found
    rw [agreement, log, loss] at found
    obtain ⟨recover, flight, una, maximum, budget, last, count⟩ := episode ep found
    rw [agreement, log]
    exact ⟨recover, flight, una, maximum, budget, round_part_append (es := [.congestion t current])
      noSent last count (Nat.le_refl _) rfl rfl (Nat.le_refl _)⟩
  · simpa only [agreement, log, counters.2.2] using rtoPoint
  · simpa only [protocol] using ackWindow
  · simpa only [protocol] using ackValue

end TcpLayerSizeRefusal

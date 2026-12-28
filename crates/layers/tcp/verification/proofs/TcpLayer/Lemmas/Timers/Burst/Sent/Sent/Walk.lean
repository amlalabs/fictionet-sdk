import TcpLayer.Lemmas.NoHangs.Unsent.SentSilent
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt

/-! # A send makes progress on the burst measure

`SentSilent` and `SentCursor` say what a send does to the parts `rowBurst` counts: no part
rises, and what the segment was planned for (`PlanFacts.progress`) is no longer owed. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst TcpLayerTopTimersBurstRows
open TcpLayerNoHangs (SentSilent StartsPastUna sent_silent)

set_option autoImplicit false

namespace TcpLayerTopTimersBurstSent

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {c c1 : conn.Conn B E} {built : output.Built} {now : U64}

/-- The row either consumes an ordinary burst component or commits a path repair. -/
inductive SentRowProgress (now : U64) (before after : conn.Conn B E)
    (plan : output.Plan) : Prop where
  | ordinary (progress : rowBurstLt now before after)
  | pathRepair (otherWork : rowBurstLe now before after) (repair : PlanPathRetryProgress before plan)

/-- The weight of an owed probe in `rowSendProgress`. -/
private abbrev probeOwed (row : conn.Conn B E) : Nat :=
  match row.incarnation.retrans.probe_owed with | .Owed => 4 | .No => 0

/-- The weight of an owed keep-alive in `rowSendProgress`. -/
private abbrev keepAliveWork (row : conn.Conn B E) : Nat :=
  match row.incarnation.keep_alive_owed with | .Owed => 2 | .No => 0

/-- The weight of an owed acknowledgment in `rowSendProgress`. -/
private abbrev ackWork (row : conn.Conn B E) : Nat :=
  if row.incarnation.ack_owed = true then 1 else 0

/-- What a send owes no more of, and the timers due no more often: the count falls by what falls of the probes. -/
private structure SentWork (now : U64) (c c1 : conn.Conn B E) : Prop where
  syn : synUnsentBit c1 ≤ synUnsentBit c
  probe : probeOwed c1 ≤ probeOwed c
  keepAlive : keepAliveWork c1 ≤ keepAliveWork c
  ack : ackWork c1 ≤ ackWork c
  ticking : c1.incarnation.probe_answered = c.incarnation.probe_answered →
    tickingCount now c1 + probeWork now c ≤ tickingCount now c + probeWork now c1

private theorem sent_work (sil : SentSilent now c c1 built.plan)
    (iss_max : c.incarnation.send.iss.val ≤ c.incarnation.send.max.val)
    (max : c.incarnation.send.max.val ≤ c1.incarnation.send.max.val)
    (sent : c.incarnation.send.una.val < c.incarnation.send.next.val →
      c1.incarnation.send.una.val < c1.incarnation.send.next.val) : SentWork now c c1 where
  syn := synUnsentBit_le_sent c c1 sil.isn sil.iss iss_max max sil.state
  probe := by
    unfold probeOwed
    rcases sil.probe_owed with same | cleared
    · rw [same]
    · rw [cleared]; exact Nat.zero_le _
  keepAlive := by
    unfold keepAliveWork
    rcases sil.ka with same | ⟨_, cleared⟩
    · rw [same]
    · rw [cleared]; exact Nat.zero_le _
  ack := by
    unfold ackWork
    by_cases flag : (built.plan.flags &&& arrive.ACK) = 0#u8
    · rw [(sil.ack_off flag).1]
    · rw [(sil.ack_on flag).1]; exact Nat.zero_le _
  ticking := fun answered => by
    have ackTimer : timerReached c1.incarnation.timers.ack now ≤
        timerReached c.incarnation.timers.ack now := by
      by_cases flag : (built.plan.flags &&& arrive.ACK) = 0#u8
      · rw [(sil.ack_off flag).2]
      · rw [(sil.ack_on flag).2, timerReached_far]; exact Nat.zero_le _
    have live := liveCount_sent (i := timerReached c.incarnation.timers.idle now)
      (i' := timerReached c1.incarnation.timers.idle now) (k := 0) (b := 1) (b' := 1) sil.state sent sil.retransmit
      ((sil.idle answered).imp_left fun idle => ⟨idle, Nat.add_le_add_right idle 1⟩)
      ((timerReached_le _ _).trans (Nat.le_add_left _ _))
    have retransmit := sil.retransmit
    unfold tickingCount
    rw [sil.cold, sil.time_wait, sil.tw_at_far]
    split
    · rename_i marked
      have := (sil.idle answered).resolve_right fun again => marked again.2.1
      omega
    · rcases sil.state with same | ⟨_, after⟩ | ⟨_, after⟩ | ⟨_, after⟩
      · rw [same]; omega
      all_goals rw [after]; dsimp only; omega

/-- A send that keeps SND.NXT and the resend rank adds no send work. -/
private theorem send_work_le (work : SentWork now c c1)
    (next : c1.incarnation.send.next.val = c.incarnation.send.next.val)
    (rank : resendRank c1 ≤ resendRank c) : rowSendProgress c1 ≤ rowSendProgress c := by
  have syn := Nat.mul_le_mul_right ((seq.LIMIT.val + 1) * (8 * (seq.LIMIT.val + 4))) work.syn
  have probe := work.probe
  have keepAlive := work.keepAlive
  have ack := work.ack
  change synUnsentBit c1 * _ + (_ - min c1.incarnation.send.next.val _) * _ + resendRank c1 * 8 +
    probeOwed c1 + keepAliveWork c1 + ackWork c1 ≤ synUnsentBit c * _ +
    (_ - min c.incarnation.send.next.val _) * _ + resendRank c * 8 + probeOwed c +
    keepAliveWork c + ackWork c
  rw [next]
  omega

/-- It spends some when one part falls. -/
private theorem send_work_lt (work : SentWork now c c1)
    (next : c1.incarnation.send.next.val = c.incarnation.send.next.val)
    (rank : resendRank c1 ≤ resendRank c)
    (less : resendRank c1 < resendRank c ∨ probeOwed c1 < probeOwed c ∨
      keepAliveWork c1 < keepAliveWork c ∨ ackWork c1 < ackWork c) :
    rowSendProgress c1 < rowSendProgress c := by
  have syn := Nat.mul_le_mul_right ((seq.LIMIT.val + 1) * (8 * (seq.LIMIT.val + 4))) work.syn
  have probe := work.probe
  have keepAlive := work.keepAlive
  have ack := work.ack
  have probeAt : probeOwed c ≤ 4 := by unfold probeOwed; split <;> decide
  have keepAliveAt : keepAliveWork c ≤ 2 := by unfold keepAliveWork; split <;> decide
  have ackAt : ackWork c ≤ 1 := by unfold ackWork; split <;> decide
  change synUnsentBit c1 * _ + (_ - min c1.incarnation.send.next.val _) * _ + resendRank c1 * 8 +
    probeOwed c1 + keepAliveWork c1 + ackWork c1 < synUnsentBit c * _ +
    (_ - min c.incarnation.send.next.val _) * _ + resendRank c * 8 + probeOwed c +
    keepAliveWork c + ackWork c
  rw [next]
  omega

/-- The probe answer and the TIME-WAIT mark stay, or one clears. -/
private theorem sent_answers (sil : SentSilent now c c1 built.plan) :
    probeAnsBit c1 < probeAnsBit c ∨
      (probeAnsBit c1 = probeAnsBit c ∧
        c1.incarnation.probe_answered = c.incarnation.probe_answered) := by
  unfold probeAnsBit
  rcases sil.from_tw with mark | ⟨mark, cleared⟩
  · rw [mark]
    rcases sil.probe with same | ⟨yes, no⟩
    · exact .inr ⟨by rw [same], same⟩
    · left; rw [yes, no]; dsimp only; omega
  · left
    rw [mark, cleared]
    cases c.incarnation.probe_answered <;> cases c1.incarnation.probe_answered <;> simp

/-- The segment took sequence numbers past SND.NXT, or it was planned for something the row
owes and owes it no more, or it repairs the path, or it was the probe that was due. -/
private theorem sent_send_work (sil : SentSilent now c c1 built.plan)
    {endSeq : U64} (cursor : SentCursor c built.plan c1 endSeq) (work : SentWork now c c1)
    (max_lt : c.incarnation.send.max.val < seq.LIMIT.val)
    (next_max : c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (state : HasFourTuple c.incarnation.state) (clock : c.now.val ≤ now.val)
    (deadlines : IdleDeadlineOk c)
    (facts : PlanFacts c built.plan) :
    rowSendProgress c1 < rowSendProgress c ∨
      (rowSendProgress c1 ≤ rowSendProgress c ∧ PlanPathRetryProgress c built.plan) ∨
      probeWork now c1 < probeWork now c := by
  have next_lt := next_max.trans_lt max_lt
  have next_ge : c.incarnation.send.next.val ≤ c1.incarnation.send.next.val := by
    rw [cursor.next_val]
    split
    · exact Nat.le_refl _
    · exact Nat.le_max_right _ _
  by_cases further : c.incarnation.send.next.val < c1.incarnation.send.next.val
  · exact .inl (rowSendProgress_lt_of_next_lt c c1 work.syn (by omega))
  have next : c1.incarnation.send.next.val = c.incarnation.send.next.val := by omega
  rcases sil.resend with ⟨kept, highRxt, owed, flags, _⟩ | ⟨resendNo, resendFirst, resendLost, _⟩
  · have rank : resendRank c1 = resendRank c := by unfold resendRank; rw [kept, highRxt]
    have cleared := (sil.ack_on (by rw [flags, arrive.ACK_eq]; decide)).1
    exact .inl (send_work_lt work next rank.le (.inr (.inr (.inr (by
      unfold ackWork; rw [cleared, owed]; decide)))))
  have noText (text : built.plan.text = 0#u64) : resendRank c1 ≤ resendRank c := by
    unfold resendRank
    cases before : c.incarnation.resend with
    | No => rw [resendNo before]
    | First => rw [resendFirst before]; exact Nat.zero_le _
    | Lost =>
      rcases resendLost before with no | ⟨_, some, _⟩
      · rw [no]; exact Nat.zero_le _
      · exact absurd text some
  rcases facts.progress with ⟨past, _⟩ | first | ⟨lost, highRxt, inMax⟩ |
    ⟨ask, before, text, fin, flags, flat, live⟩ | ⟨owed, flag, text⟩ | repair
  · exfalso
    have used : endSeq ≠ built.plan.seq := fun same => by
      have value := cursor.end_val
      rw [same] at value
      omega
    have value := cursor.next_val
    rw [ite_eq_right used, cursor.end_val] at value
    omega
  · have rank : resendRank c1 < resendRank c := by
      unfold resendRank; rw [resendFirst first, first]; exact Nat.zero_lt_one
    exact .inl (send_work_lt work next rank.le (.inl rank))
  · have rank : resendRank c1 < resendRank c := by
      unfold resendRank
      rcases resendLost lost with no | ⟨still, _, moved, _⟩
      · rw [no, lost]; dsimp only; omega
      · rw [still, lost, moved highRxt]; dsimp only; omega
    exact .inl (send_work_lt work next rank.le (.inl rank))
  · have below : built.plan.seq.val < c.incarnation.send.una.val := by
      have := congrArg UScalar.val flat
      omega
    simp only [TcpEffect.askDue, Bool.and_eq_true] at ask
    cases probing : TcpEffect.probing c with
    | false =>
      have owed : c.incarnation.keep_alive_owed = .Owed := by
        cases marked : c.incarnation.keep_alive_owed <;> simp_all
      have cleared := sil.ka_clear (deadlines.2.2.2.1 live owed) below text fin probing
      exact .inl (send_work_lt work next (noText text) (.inr (.inr (.inl (by
        unfold keepAliveWork; rw [cleared, owed]; decide)))))
    | true =>
      obtain ⟨cleared, done⟩ := sil.probe_clear probing below
      cases owed : c.incarnation.retrans.probe_owed with
      | Owed =>
        exact .inl (send_work_lt work next (noText text) (.inr (.inl (by
          unfold probeOwed; rw [cleared, owed]; decide))))
      | No =>
        simp only [probing, owed, ↓reduceIte, Bool.false_or, decide_eq_true_eq] at ask
        exact .inr (.inr (done.trans_lt (ackRuns_lt_probeWork state probing owed ⟨ask.1.1.trans clock, ask.1.2⟩)))
  · have cleared := (sil.ack_on flag).1
    exact .inl (send_work_lt work next (noText text) (.inr (.inr (.inr (by
      unfold ackWork; rw [cleared, owed]; decide)))))
  · refine .inr (.inl ⟨?_, repair⟩)
    have rank : resendRank c1 = resendRank c := by
      unfold resendRank; rw [resendNo repair.noResend, repair.noResend]
    exact send_work_le work next rank.le

/-- A send consumes an ordinary burst component (`rowBurstLt`), or commits a path repair
with no ordinary component grown (`SentRowProgress.pathRepair`). -/
theorem sent_row_progress
    (max_lt : c.incarnation.send.max.val < seq.LIMIT.val)
    (iss_una : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (next_max : c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (una_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (rto : 1000 ≤ c.incarnation.rtt.rto.val)
    (cap : ∀ cap, (RttProofs.config c.incarnation.rtt_config).maximum = some cap →
      c.incarnation.rtt.rto.val ≤ cap)
    (timeout : c.incarnation.state ≠ .TimeWait →
      c.settings.user_timeout_ms = seq.FAR ∨ 1 ≤ c.settings.user_timeout_ms.val)
    (state : HasFourTuple c.incarnation.state) (clock : c.now.val ≤ now.val)
    (deadlines : IdleDeadlineOk c)
    (clocks : QuietClocks c)
    (facts : PlanFacts c built.plan)
    (starts : StartsPastUna c built.plan)
    (acked : built.plan.seq.val < c.incarnation.send.una.val →
      c.incarnation.send.iss.val < c.incarnation.send.una.val)
    (no_fin : c.incarnation.state = .SynReceived → c.incarnation.send.fin = .None →
      (built.plan.flags &&& arrive.FIN) = 0#u8)
    (h : output.Conn.sent iR iM eR eM c built now = ok c1) :
    SentRowProgress now c c1 built.plan := by
  have sil := sent_silent h iss_una una_max rto cap timeout deadlines clocks facts.seq_le_max starts acked no_fin
  obtain ⟨endSeq, cursor⟩ := sent_cursor iR iM eR eM now c c1 built h
  have work := sent_work sil (iss_una.trans una_max)
    (by rw [cursor.max_val]; exact Nat.le_max_right _ _) fun went => by
      rw [cursor.una, cursor.next_val]
      split
      · exact went
      · exact went.trans_le (Nat.le_max_right _ _)
  rcases sent_answers sil with less | ⟨answers, answered⟩
  · exact .ordinary (.inl less)
  have timers := work.ticking answered
  have probes := sil.probe_work
  rcases Nat.lt_or_eq_of_le (show tickingCount now c1 ≤ tickingCount now c by omega) with less | ticking
  · exact .ordinary (.inr ⟨answers, .inl less⟩)
  have reset : resetBit c1 = resetBit c := by unfold resetBit; rw [sil.reset]
  rcases sent_send_work sil cursor work max_lt next_max state clock deadlines facts with less | ⟨le, repair⟩ | less
  · exact .ordinary (.inr ⟨answers, .inr ⟨ticking, .inr ⟨reset, less⟩⟩⟩)
  · exact .pathRepair (.inr ⟨answers, .inr ⟨ticking, .inr ⟨reset, le⟩⟩⟩) repair
  · omega

end TcpLayerTopTimersBurstSent

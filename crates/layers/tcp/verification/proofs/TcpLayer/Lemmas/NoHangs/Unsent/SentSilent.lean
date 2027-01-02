import TcpLayer.Effect.Output.UnsentSpec
import TcpLayer.Lemmas.NoHangs.Unsent.SentAsk
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Probing
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.StepClocks
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk.Prefix

/-! # What one `Conn::sent` does to the row parts the burst measures read

`sent_silent`: from a run of `output.Conn.sent` on a row `c` at `now`
(`crates/layers/tcp/src/output.rs`, `Conn::sent`), the row `c1` it leaves owes
again only if `c` owed; an ACK sent clears the ACK owed and its timer; the
reopen mark and the probe answer only clear; the retransmission and
(with the probe answer kept) idle timers reached at `now` and the work of the
probes do not rise; the TIME-WAIT timer, the state's step, the deferral bit,
the reset, the ISN and ISS are kept; what there is to ask the peer does not
rise, and is gone when the segment asks it; the resend obligation and HighRxt
move as `SendResendFrame` says. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst TcpLayerTopTimersBurstRows TcpLayerTopTimersBurstSent

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What one `Conn::sent` of `plan` at `now` does to the parts of the row
the burst measures read, besides the send positions (`SentCursor`) and the flight. -/
structure SentSilent (now : U64) (c c1 : conn.Conn B E) (plan : output.Plan) : Prop where
  owes : c1.owes = true → c.owes = true
  ack_on : (plan.flags &&& arrive.ACK) ≠ 0#u8 →
    c1.incarnation.ack_owed = false ∧ c1.incarnation.timers.ack = seq.FAR
  ack_off : (plan.flags &&& arrive.ACK) = 0#u8 →
    c1.incarnation.ack_owed = c.incarnation.ack_owed ∧
      c1.incarnation.timers.ack = c.incarnation.timers.ack
  from_tw : c1.reopen.from_tw = c.reopen.from_tw ∨
    (c.reopen.from_tw = true ∧ c1.reopen.from_tw = false)
  probe : c1.incarnation.probe_answered = c.incarnation.probe_answered ∨
    (c.incarnation.probe_answered = .Yes ∧ c1.incarnation.probe_answered = .No)
  idle : c1.incarnation.probe_answered = c.incarnation.probe_answered →
    timerReached c1.incarnation.timers.idle now ≤ timerReached c.incarnation.timers.idle now ∨
      ResentHalfOpen c c1
  retransmit : timerReached c1.incarnation.timers.retransmit now ≤
    timerReached c.incarnation.timers.retransmit now
  probe_work : probeWork now c1 ≤ probeWork now c
  time_wait : c1.incarnation.timers.time_wait = c.incarnation.timers.time_wait
  tw_at_far : c1.incarnation.tw_at_far = c.incarnation.tw_at_far
  state : c1.incarnation.state = c.incarnation.state ∨
    (c.incarnation.state = .SynReceived ∧ c1.incarnation.state = .FinWait1) ∨
    (c.incarnation.state = .Established ∧ c1.incarnation.state = .FinWait1) ∨
    (c.incarnation.state = .CloseWait ∧ c1.incarnation.state = .LastAck)
  cold : (c1.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
    (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val)
  reset : c1.reset = c.reset
  isn : c1.incarnation.isn = c.incarnation.isn
  iss : c1.incarnation.send.iss = c.incarnation.send.iss
  ka : c1.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∨
    (c.incarnation.keep_alive_owed = .Owed ∧ c1.incarnation.keep_alive_owed = .No)
  /-- The keep-alive goes. A row that probes a closed window sends the probe in its place. -/
  ka_clear : c.incarnation.idle = .On → plan.seq.val < c.incarnation.send.una.val →
    plan.text = 0#u64 → (plan.flags &&& arrive.FIN) = 0#u8 →
    TcpEffect.probing c = false → c1.incarnation.keep_alive_owed = .No
  /-- No probe comes to be owed. -/
  probe_owed : c.incarnation.retrans.probe_owed = .No → c1.incarnation.retrans.probe_owed = .No
  /-- The probe of a closed window goes. -/
  probe_clear : TcpEffect.probing c = true → plan.seq.val < c.incarnation.send.una.val →
    c1.incarnation.retrans.probe_owed = .No ∧ probeWork now c1 ≤ ackRuns c
  ask : askBit now.val c1 ≤ askBit now.val c
  /-- The segment asks the peer: it is the keep-alive, or the probe of a closed window. -/
  ask_clear : (TcpEffect.probing c = false → c.incarnation.idle = .On) →
    plan.seq.val < c.incarnation.send.una.val → plan.text = 0#u64 →
    (plan.flags &&& arrive.FIN) = 0#u8 → askBit now.val c1 = 0
  resend : SendResendFrame c c1 plan
  send_buffer : c1.send_buffer = c.send_buffer

variable {iR iM eR eM}

/-- A segment that takes sequence space starts at SND.UNA or later. -/
abbrev StartsPastUna (c : conn.Conn B E) (plan : output.Plan) : Prop :=
  (0 < plan.text.val ∨ (plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) →
    c.incarnation.send.una.val ≤ plan.seq.val

/-- The idle timer over deadlines that are past `now`, off, or no sooner than before. -/
private theorem idle_due {ka ut ka' ut' : Nat} {old new now : U64}
    (oldKa : old.val ≤ ka) (oldUt : old.val ≤ ut) (value : new.val = min ka' ut')
    (kaLater : now.val < ka' ∨ ka' = seq.FAR.val ∨ ka ≤ ka')
    (utLater : now.val < ut' ∨ ut' = seq.FAR.val ∨ ut ≤ ut') :
    timerReached new now ≤ timerReached old now := by
  unfold timerReached
  split
  · rename_i reached
    rw [ite_eq_left (by omega)]
  · exact Nat.zero_le _

/-- The tail of `sent` only clears `owes`. -/
private theorem tail_owes {row sent : conn.Conn B E} {plan : output.Plan} {now : U64}
    {idle changed : Bool} (run : TcpEffect.SentTailRun iR iM eR eM row plan now idle changed sent)
    (owed : sent.owes = true) : row.owes = true := by
  cases run with
  | @mk unsent _ self8 self9 _ arm settle _ =>
    have final : self9.owes = true := by
      unfold TcpEffect.sentFinalRow at owed
      split at owed
      · cases owed
      · exact owed
    have settled : self9.owes = self8.owes := by cases settle <;> rfl
    have idled : self8.owes = (TcpEffect.sentPersist row plan unsent now changed).1.owes := by
      cases arm with
      | off _ => rfl
      | on _ ran =>
        obtain rfl := Library.ok_inj ((TcpEffect.arm_idle_eq iR iM eR eM _).symm.trans ran)
        rfl
    have persisted : (TcpEffect.sentPersist row plan unsent now changed).1.owes = row.owes := by
      rcases TcpEffect.sentPersist_cases row plan unsent now changed with
        ⟨same, _⟩ | ⟨same, _⟩ | ⟨_, same, _⟩ <;> rw [same] <;> rfl
    exact persisted.symm.trans (idled.symm.trans (settled.symm.trans final))

/-- The persist step of `sent` writes only timers and the retry limits. -/
private theorem persist_frame {row armed : conn.Conn B E} {plan : output.Plan} {now : U64}
    (probes : ProbesAfter now row plan armed) : armed = { row with
      incarnation.timers := { row.incarnation.timers with
        retransmit := armed.incarnation.timers.retransmit, persist := armed.incarnation.timers.persist }
      incarnation.retrans := armed.incarnation.retrans } := by
  cases probes with
  | ended | timed => rfl
  | went =>
    have timers : TcpEffect.sentProbeTimers row = { row.incarnation.timers with
        retransmit := (TcpEffect.sentProbeTimers row).retransmit } := by
      unfold TcpEffect.sentProbeTimers
      split <;> rfl
    unfold TcpEffect.sentProbeRow
    rw [timers]

theorem sent_silent {c c1 : conn.Conn B E} {built : output.Built} {now : U64}
    (h : output.Conn.sent iR iM eR eM c built now = ok c1)
    (iss_una : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (una_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (rto : 1000 ≤ c.incarnation.rtt.rto.val)
    (cap : ∀ cap, (RttProofs.config c.incarnation.rtt_config).maximum = some cap →
      c.incarnation.rtt.rto.val ≤ cap)
    (timeout : c.incarnation.state ≠ .TimeWait →
      c.settings.user_timeout_ms = seq.FAR ∨ 1 ≤ c.settings.user_timeout_ms.val)
    (deadlines : IdleDeadlineOk c)
    (clocks : QuietClocks c)
    (seq_le_max : built.plan.seq.val ≤ c.incarnation.send.max.val)
    (starts : StartsPastUna c built.plan)
    (acked : built.plan.seq.val < c.incarnation.send.una.val →
      c.incarnation.send.iss.val < c.incarnation.send.una.val)
    (no_fin : c.incarnation.state = .SynReceived → c.incarnation.send.fin = .None →
      (built.plan.flags &&& arrive.FIN) = 0#u8) :
    SentSilent now c c1 built.plan := by
  have passive := sent_halfOpen_retrans iR iM eR eM c c1 built now h no_fin
  have silent := fun empty => sent_probing h empty seq_le_max
  apply sent_walk_prefix iR iM eR eM now c c1 built h
  intro self1 self2 self3 self4 self5 self6 self7 idle tc1 tc2 end1 next1 max1
    shape1 shape2 shape3 shape4 shape5 _ resendFrame _ idleOn ka idled _ state reopen _ _
    end_v end_ne next_v max_v ackOn ackOff retransRun controlRun tailRun _
  have shape6 := sent_retrans_frame retransRun
  have shape7 := sent_control_frame controlRun
  have shape8 := sent_tail_frame tailRun
  have textKept := sent_retrans_cold_fields retransRun
  have controlKept := sent_control_kept controlRun
  obtain ⟨unsent, left, kept⟩ := sent_tail_kept tailRun
  obtain rfl := Library.ok_inj ((conn.Conn.unsent_eq iR iM eR eM self7).symm.trans left)
  -- What the steps before the timers leave of the row.
  have rtt5 : self5.incarnation.rtt = c.incarnation.rtt := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have timers5 : self5.incarnation.timers = { c.incarnation.timers with
      ack := self5.incarnation.timers.ack } := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have send5 : self5.incarnation.send = { c.incarnation.send with
      fin := self5.incarnation.send.fin, next := next1, max := max1 } := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have send7 : self7.incarnation.send = self5.incarnation.send := by rw [shape7, shape6]
  have config7 : self7.incarnation.rtt_config = c.incarnation.rtt_config := by
    rw [shape7, shape6, shape5, shape4, shape3, shape2, shape1]
  have buffer7 : self7.send_buffer = c.send_buffer := by
    rw [shape7, shape6, shape5, shape4, shape3, shape2, shape1]
  have send1 : c1.incarnation.send = self7.incarnation.send := by rw [shape8]
  have end_ge : built.plan.seq.val ≤ end1.val := by omega
  have pastUna := starts ∘ end_ne.mp
  have probing7 : end1 = built.plan.seq → TcpEffect.probing self7 = TcpEffect.probing c := fun same =>
    (TcpEffect.probing_frame send1 (by rw [shape8])).symm.trans (silent fun used => end_ne.mpr used same)
  have steps := sent_step_clocks (by rw [send5]) (by rw [send5]; exact max_v) timers5
    (by rw [shape5, shape4, shape3, shape2, shape1]) (by rw [shape5, shape4, shape3, shape2, shape1]) rtt5
    retransRun controlRun probing7
  have rto7 := steps.rtt ▸ rto
  have cap7 : ∀ cap, (RttProofs.config self7.incarnation.rtt_config).maximum = some cap →
      self7.incarnation.rtt.rto.val ≤ cap := by rw [steps.rtt, config7]; exact cap
  have probes := probesAfter (now := now) (plan := built.plan) rto7 cap7
    (by rw [steps.una, steps.iss]; exact acked) tc2
  have waits := fun answered => sent_wait_clock (changed := tc2) clocks steps answered una_max seq_le_max end_ge
    pastUna acked fun zero => (sentProbeMs_pos rto7 cap7).ne' (congrArg UScalar.val zero)
  generalize (TcpEffect.sentPersist self7 built.plan (TcpEffect.unsentOf self7) now tc2).1 = armed at kept probes waits
  have armedFrame := persist_frame probes
  have state8 : armed.incarnation.state = self3.incarnation.state := by
    rw [armedFrame, shape7, shape6, shape5, shape4]
  have owed7 : self7.incarnation.keep_alive_owed = self2.incarnation.keep_alive_owed := by
    rw [shape7, shape6, shape5, shape4, shape3]
  have cold8 : (armed.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    have same5 : self5.incarnation.cold_mask = c.incarnation.cold_mask := by
      rw [shape5, shape4, shape3, shape2, shape1]
    rw [armedFrame, controlKept.2.1, textKept.2.1, same5]
  have ackLater : self7.incarnation.timers.ack = seq.FAR ∨
      self7.incarnation.timers.ack = c.incarnation.timers.ack := by
    rw [shape7, shape6]
    by_cases flag : (built.plan.flags &&& arrive.ACK) = 0#u8
    · exact .inr (ackOff flag).2.1
    · exact .inl (ackOn flag).2
  refine
    { owes := fun owed => ?_
      ack_on := fun flag => ?_
      ack_off := fun flag => ?_
      from_tw := ?_
      probe := ?_
      idle := fun answered => ?_
      retransmit := ?_
      probe_work := ?_
      time_wait := by rw [shape8, shape7, shape6, shape5, shape4, shape3, shape2, shape1]
      tw_at_far := by rw [shape8, shape7, shape6, shape5, shape4, shape3, shape2, shape1]
      state := by rw [kept.frame]; exact state8 ▸ state
      cold := by rw [kept.frame]; exact cold8
      reset := by rw [shape8, shape7, shape6, shape5, shape4, shape3, shape2, shape1]
      isn := by rw [shape8, shape7, shape6, shape5, shape4, shape3, shape2, shape1]
      iss := by rw [send1]; exact steps.iss
      ka := by rw [shape8]; exact owed7 ▸ ka
      ka_clear := fun on before text fin quiet => by
        rw [shape8]; exact owed7.trans ((idled on).1.1 ⟨before, text, fin, quiet⟩).1
      probe_owed := ?_
      probe_clear := fun probing before => ?_
      ask := ?_
      ask_clear := fun on before text fin => ?_
      resend := ?_
      send_buffer := by rw [shape8, buffer7] }
  case refine_1 =>
    have owed7 := tail_owes tailRun owed
    rw [shape7, shape6, shape5, shape4, shape3, shape2, shape1] at owed7
    exact owed7
  case refine_2 =>
    rw [shape8, shape7, shape6]
    exact ackOn flag
  case refine_3 =>
    rw [shape8, shape7, shape6]
    exact ⟨(ackOff flag).1, (ackOff flag).2.1⟩
  case refine_4 =>
    have same : c1.reopen = self3.reopen := by rw [shape8, shape7, shape6, shape5, shape4]
    rw [same]
    exact reopen.imp_left fun kept => by rw [kept]
  case refine_5 =>
    have same : c1.incarnation.probe_answered = self7.incarnation.probe_answered := by rw [shape8]
    have same5 : self5.incarnation.probe_answered = c.incarnation.probe_answered := by
      rw [shape5, shape4, shape3, shape2, shape1]
    rw [same, ← same5]
    rcases controlKept.2.2.1 with later | ⟨yes, none⟩ <;> rcases textKept.2.2.1 with first | ⟨was, off⟩
    · exact .inl (later.trans first)
    · exact .inr ⟨was, later.trans off⟩
    · exact .inr ⟨first.symm.trans yes, none⟩
    · exact .inr ⟨was, none⟩
  case refine_7 =>
    have deadline7 : timerReached self7.incarnation.timers.retransmit now ≤
        timerReached c.incarnation.timers.retransmit now := by
      have step := (sent_retrans_deadline (by rw [rtt5]; exact rto) retransRun).1
      rw [timers5] at step
      rw [shape7]
      exact step
    rcases sent_tail_retransmit tailRun with same | ⟨_, _, _, _, _, stopped⟩
    · rw [same]; exact deadline7
    · rw [stopped, timerReached_far]; exact Nat.zero_le _
  case refine_8 =>
    have same : probeWork now c1 = probeWork now armed := by rw [kept.frame]; rfl
    refine same.trans_le (probes.work_le steps end_ge pastUna (fun four => ?_) ackLater)
    rw [state8] at four
    rcases state with same | ⟨was, _⟩ | ⟨was, _⟩ | ⟨was, _⟩
    · exact same ▸ four
    all_goals rw [was]; trivial
  case refine_9 =>
    have same : c1.incarnation.retrans = armed.incarnation.retrans := by rw [kept.frame]
    rw [same]
    cases probes with
    | ended | went => exact fun _ => rfl
    | timed => exact fun none_ => TcpEffect.probeNext_no.mpr (steps.owed.trans none_)
  case refine_10 =>
    have same : c1.incarnation.retrans = armed.incarnation.retrans := by rw [kept.frame]
    have work : probeWork now c1 = probeWork now armed := by rw [kept.frame]; rfl
    have empty : end1 = built.plan.seq := not_not.mp fun used => absurd (pastUna used) (Nat.not_le.mpr before)
    rw [same, work]
    exact (probes.clear ((probing7 empty).trans probing) (steps.una ▸ before)).imp_right (·.trans (ackRuns_le ackLater))
  case refine_11 =>
    have same : askBit now.val c1 = askBit now.val armed := by rw [kept.frame]; rfl
    exact same.trans_le (sent_ask_le probes steps seq_le_max end_ge pastUna (owed7 ▸ ka.imp_right And.right))
  case refine_12 =>
    have same : askBit now.val c1 = askBit now.val armed := by rw [kept.frame]; rfl
    have empty : end1 = built.plan.seq := not_not.mp fun used => absurd (pastUna used) (Nat.not_le.mpr before)
    refine same.trans (sent_ask_clear probes (steps.una ▸ before) fun quiet => ?_)
    have quietBefore := (probing7 empty).symm.trans quiet
    exact owed7.trans ((idled (on quietBefore)).1.1 ⟨before, text, fin, quietBefore⟩).1
  case refine_13 =>
    have same : c1.incarnation.resend = self1.incarnation.resend := by
      rw [shape8, shape7, shape6, shape5, shape4, shape3, shape2]
    have sameRxt : c1.incarnation.send_cold.rxt = self1.incarnation.send_cold.rxt := by
      have cold1 : c1.incarnation.send_cold = self7.incarnation.send_cold := by rw [shape8]
      rw [cold1, controlKept.1, textKept.1, shape5, shape4, shape3, shape2]
    unfold SendResendFrame at resendFrame ⊢
    rw [same, sameRxt]
    exact resendFrame
  case refine_6 =>
    cases idle with
    | false =>
      refine .inl (le_of_eq (congrArg (timerReached · now) ((kept.idle_off rfl).1.trans ?_)))
      rw [armedFrame, shape7, shape6, shape5, shape4, shape3, shape2, shape1]
    | true =>
      have on := idleOn.mp rfl
      have send8 : armed.incarnation.send = self7.incarnation.send := by rw [armedFrame]
      have retries8 : armed.incarnation.retrans = c1.incarnation.retrans := by rw [kept.frame]
      have answered7 : self7.incarnation.probe_answered = c.incarnation.probe_answered := by
        rw [← answered, shape8]
      have reads : SentIdleReads now c armed :=
        { settings := by rw [armedFrame, shape7, shape6, shape5, shape4, shape3, shape2, shape1]
          iss := by rw [send8, steps.iss]
          una := by rw [send8, steps.una]
          window := by rw [send8, steps.window]
          max := by rw [send8, steps.highest]; exact le_max_right _ _
          rtt := by rw [armedFrame]; exact steps.rtt
          heard := by rw [armedFrame, shape7, shape6, shape5, shape4, shape3, shape2, shape1]
          timeoutFrom := by rw [armedFrame, shape7, shape6, shape5, shape4, shape3, shape2, shape1]
          state := state8 ▸ state
          half := by
            have same : TcpEffect.halfOpenPassive c1 = TcpEffect.halfOpenPassive armed := by
              rw [kept.frame]; rfl
            exact same.symm.trans passive.1
          retries := by rw [retries8]; exact passive.2
          retransmit := ?_
          probing := fun flat probing => ?_
          waits := waits answered7
          keepAlive := ?_ }
      · obtain ⟨value, _, _⟩ := kept.idle_on rfl
        have sender : HasFourTuple armed.incarnation.state →
            armed.incarnation.send.iss.val ≤ armed.incarnation.send.una.val := fun _ => by
          rw [reads.iss, reads.una]; exact iss_una
        rcases reads.user_timeout_later una_max timeout with later | ⟨syn, back, left⟩
        · refine .inl (idle_due (deadlines.1.trans_le (Nat.min_le_left _ _) |>.trans deadlines.2.1)
            (deadlines.1.trans_le (Nat.min_le_right _ _) |>.trans deadlines.2.2.1) ?_
            (reads.keep_alive_later una_max) later)
          rw [value]
          unfold TcpEffect.idleAt
          rw [TcpEffect.lesser_val, TcpLayerTopTimersTickRow.keepAliveAt_val_eq,
            TcpLayerTopTimersTickRow.userTimeoutAt_val_eq armed sender]
        · obtain ⟨before, clear⟩ := TcpEffect.resendLeft_eq_false_iff.mp back
          refine .inr ⟨syn, clear, before, ?_⟩
          rw [kept.frame]
          by_contra again
          exact Bool.noConfusion ((TcpEffect.resendLeft_false (Nat.not_lt.mp again) (cold8.trans clear)).symm.trans left)
      · have step := (sent_retrans_deadline (by rw [rtt5]; exact rto) retransRun).2.1
        rw [timers5, rtt5] at step
        have deadline7 : self7.incarnation.timers.retransmit = c.incarnation.timers.retransmit ∨
            now.val < self7.incarnation.timers.retransmit.val ∨
            self7.incarnation.timers.retransmit = seq.FAR := by
          have same : self7.incarnation.timers.retransmit = self6.incarnation.timers.retransmit := by
            rw [shape7]
          rw [same]
          refine step.imp_right fun value => ?_
          have far := seq.FAR_val_max
          have large : 1000 ≤ seq.FAR.val := by rw [seq.FAR_val]; decide
          by_cases later : now.val < self6.incarnation.timers.retransmit.val
          · exact .inl later
          · exact .inr (UScalar.eq_of_val_eq (by omega))
        cases probes with
        | ended | timed => exact deadline7
        | went =>
          change (TcpEffect.sentProbeTimers self7).retransmit = _ ∨
            _ < (TcpEffect.sentProbeTimers self7).retransmit.val ∨
            (TcpEffect.sentProbeTimers self7).retransmit = _
          unfold TcpEffect.sentProbeTimers
          split
          · exact .inr (.inr rfl)
          · exact deadline7
      · have empty : end1 = built.plan.seq := by
          by_contra used
          have := pastUna used
          have : end1.val ≠ built.plan.seq.val := fun same => used (UScalar.eq_of_val_eq same)
          have := congrArg UScalar.val flat
          have := steps.highest
          rw [send8, steps.una] at *
          omega
        have still := (probing7 empty).trans probing
        cases probes with
        | ended quiet => exact absurd (still.symm.trans quiet) (by decide)
        | went | timed => exact still
      · have owed8 : armed.incarnation.keep_alive_owed = self2.incarnation.keep_alive_owed := by
          rw [armedFrame]; exact owed7
        have from8 : armed.incarnation.keep_alive_from = self2.incarnation.keep_alive_from := by
          rw [armedFrame, shape7, shape6, shape5, shape4, shape3]
        have count8 : armed.incarnation.probes_unanswered = self2.incarnation.probes_unanswered := by
          rw [armedFrame, shape7, shape6, shape5, shape4, shape3]
        have last8 : armed.incarnation.last_keep_alive = self2.incarnation.last_keep_alive := by
          rw [armedFrame, shape7, shape6, shape5, shape4, shape3]
        rw [owed8, from8, count8, last8]
        by_cases asks : built.plan.seq.val < c.incarnation.send.una.val ∧ built.plan.text = 0#u64 ∧
            (built.plan.flags &&& arrive.FIN) = 0#u8 ∧ TcpEffect.probing c = false
        · exact .inl ((idled on).1.1 asks).2
        · exact .inr ((idled on).1.2 asks)

end TcpLayerNoHangs

import TcpLayer.Effect.Alive.ArmIdle
import TcpLayer.Effect.Alive.IdleSent
import TcpLayer.Effect.Arrive.Offered
import TcpLayer.Effect.Arrive.OfferedSyn
import TcpLayer.Effect.Output.Resent
import TcpLayer.Effect.Output.Sent
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.NextSent
import TcpLayer.Lemmas.Timers.Waits

/-! # A segment that uses no sequence space

An acknowledgment, a keep-alive or a window probe (`EmptySent`). A probe sets the time of the next one. When something
else goes while something waits with nothing in flight, a probe that is owed goes next, a persist timer that runs is
kept, and one that stands still starts. When nothing waits the probes are over. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect

set_option autoImplicit false

namespace TcpLayerTopTimersWaits

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- What the end of `sent` reads of a row is the same in the other. -/
private structure Same (a b : conn.Conn B E) : Prop where
  send : b.incarnation.send = a.incarnation.send
  buffer : b.send_buffer = a.send_buffer
  retrans : b.incarnation.retrans = a.incarnation.retrans
  persist : b.incarnation.timers.persist = a.incarnation.timers.persist
  retransmit : b.incarnation.timers.retransmit = a.incarnation.timers.retransmit
  hold : b.incarnation.ecn.timer_hold = a.incarnation.ecn.timer_hold
  rtt : b.incarnation.rtt = a.incarnation.rtt
  config : b.incarnation.rtt_config = a.incarnation.rtt_config
  counted : b.incarnation.send_cold.ts_bytes_at = a.incarnation.send_cold.ts_bytes_at

private theorem Same.trans {a b c : conn.Conn B E} (first : Same a b) (second : Same b c) : Same a c :=
  ⟨second.send.trans first.send, second.buffer.trans first.buffer, second.retrans.trans first.retrans,
    second.persist.trans first.persist, second.retransmit.trans first.retransmit, second.hold.trans first.hold, second.rtt.trans first.rtt, second.config.trans first.config,
    second.counted.trans first.counted⟩

/-- Something waits, and nothing is in flight. -/
def WaitsFlat (row : conn.Conn B E) : Prop :=
  Waits row ∧ row.incarnation.send.max = row.incarnation.send.una

/-- The segment at `at_` goes before SND.UNA into a closed window. -/
def IntoClosed (row : conn.Conn B E) (at_ : U64) : Prop :=
  row.incarnation.send.window = 0#u64 ∧ at_ < row.incarnation.send.una

/-- The timers of the wait after a segment at `at_` that uses no sequence space. -/
inductive EmptySent (row out : conn.Conn B E) (at_ now : U64) : Prop
  | probe (waits : WaitsFlat row) (closed : IntoClosed row at_)
      (retrans : out.incarnation.retrans = (sentProbeRow row now).incarnation.retrans)
      (persist : out.incarnation.timers.persist = core.num.U64.saturating_add now (sentProbeMs row))
      (retransmit : out.incarnation.timers.retransmit = (sentProbeTimers row).retransmit)
  | kept (waits : WaitsFlat row) (other : ¬ IntoClosed row at_)
      (retrans : out.incarnation.retrans = (probeNext row).incarnation.retrans)
      (persist : out.incarnation.timers.persist = row.incarnation.timers.persist ∨
        row.incarnation.timers.persist = seq.FAR ∧
          out.incarnation.timers.persist = core.num.U64.saturating_add now (persistMsOf row (rtoMs row)))
      (retransmit : out.incarnation.timers.retransmit = row.incarnation.timers.retransmit)
  | over (rests : ¬ WaitsFlat row) (persist : out.incarnation.timers.persist = seq.FAR)
      (retrans : out.incarnation.retrans = (probesEnded row).incarnation.retrans)
      (retransmit : out.incarnation.timers.retransmit = row.incarnation.timers.retransmit)

/-- No such segment starts the wait again. -/
theorem EmptySent.origins {row out : conn.Conn B E} {at_ now : U64} (sent : EmptySent row out at_ now) :
    out.incarnation.retrans.una_since = row.incarnation.retrans.una_since ∧
      out.incarnation.retrans.retry_since = row.incarnation.retrans.retry_since ∧
      (out.incarnation.retrans.first_handoff = .Deferred → row.incarnation.retrans.first_handoff = .Deferred) := by
  cases sent with
  | probe _ _ retrans =>
    rw [retrans]
    refine ⟨rfl, rfl, fun put => ?_⟩
    simp only [sentProbeRow] at put
    split at put
    · cases put
    · exact put
  | kept _ _ retrans => rw [retrans]; exact ⟨rfl, rfl, id⟩
  | over _ _ retrans => rw [retrans]; exact ⟨rfl, rfl, id⟩

private theorem EmptySent.of_same {row mid out : conn.Conn B E} {at_ now : U64} (sent : EmptySent mid out at_ now)
    (same : Same row mid) : EmptySent row out at_ now := by
  have flat : WaitsFlat mid ↔ WaitsFlat row := by unfold WaitsFlat Waits finUnsent; rw [same.send, same.buffer]
  have closed : IntoClosed mid at_ ↔ IntoClosed row at_ := by unfold IntoClosed; rw [same.send]
  have rto : rtoMs mid = rtoMs row := by unfold rtoMs; rw [same.rtt]
  have ms : sentProbeMs mid = sentProbeMs row := by unfold sentProbeMs; rw [rto, same.retrans, same.config]
  cases sent with
  | probe waits into retrans persist retransmit =>
    refine .probe (flat.mp waits) (closed.mp into) (retrans.trans ?_) (ms ▸ persist) (retransmit.trans ?_)
    · simp only [sentProbeRow, ms, same.retrans]
    · unfold sentProbeTimers
      rw [same.retrans, same.hold]
      split
      · rfl
      · exact same.retransmit
  | kept waits other retrans persist retransmit =>
    refine .kept (flat.mp waits) (other ∘ closed.mpr) (by simpa only [probeNext, same.retrans] using retrans) ?_
      (retransmit.trans same.retransmit)
    have delay : persistMsOf mid (rtoMs mid) = persistMsOf row (rtoMs row) := by unfold persistMsOf; rw [rto, same.send]
    rwa [same.persist, delay] at persist
  | over rests persist retrans retransmit =>
    refine .over (rests ∘ flat.mpr) persist ?_ (retransmit.trans same.retransmit)
    simpa only [probesEnded, same.retrans] using retrans

/-- The last steps of `sent`, after the persist timer, keep what the wait reads. -/
private theorem settled_same {row armed settled : conn.Conn B E} {idle changed : Bool} (more : Bool)
    (arm : SentIdleArmRun iR iM eR eM row idle armed) (settle : SentSettleRun armed changed settled) :
    Same row (sentFinalRow settled more) := by
  have first : Same row armed := by
    cases arm with
    | off _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | on _ run =>
      rw [arm_idle_eq] at run
      obtain rfl := Library.ok_inj run
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have second : Same armed settled := by
    cases settle with
    | unchanged _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | settle _ run =>
      rw [settle_eq] at run
      exact ⟨rfl, rfl, rfl, (congrArg conn.Timers.persist (Library.ok_inj run)).symm,
        (congrArg conn.Timers.retransmit (Library.ok_inj run)).symm, rfl, rfl, rfl, rfl⟩
  refine (first.trans second).trans ?_
  unfold sentFinalRow
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem tail_empty {row out : conn.Conn B E} {plan : output.Plan} {now : U64} {idle changed : Bool}
    (run : SentTailRun iR iM eR eM row plan now idle changed out) :
    EmptySent row out plan.seq now ∧ out.incarnation.send = row.incarnation.send ∧ out.send_buffer = row.send_buffer ∧
      out.incarnation.send_cold.ts_bytes_at = row.incarnation.send_cold.ts_bytes_at := by
  obtain @⟨unsent, more, _, _, unsent_ok, arm, settle, _⟩ := run
  have waits := waitsWith_iff (row := row) (unsent_val row)
  obtain rfl := Library.ok_inj ((conn.Conn.unsent_eq iR iM eR eM row).symm.trans unsent_ok)
  have last := settled_same more arm settle
  refine ⟨?_, last.send.trans ?_, last.buffer.trans ?_, last.counted.trans ?_⟩
  · have retrans := last.retrans
    have persist := last.persist
    have retransmit := last.retransmit
    unfold sentPersist at retrans persist retransmit
    split at retrans
    · next rests =>
      rw [ite_eq_left rests] at persist retransmit
      have rests : ¬ WaitsFlat row := fun both => by
        rw [show waitsWith row _ = true from waits.mpr both.1, both.2] at rests
        simp at rests
      exact .over rests persist retrans retransmit
    · next flat =>
      rw [ite_eq_right flat] at persist retransmit
      simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, not_or, Bool.not_eq_false, not_not] at flat
      have flat : WaitsFlat row := ⟨waits.mp flat.1, flat.2⟩
      split at retrans
      · next into =>
        rw [ite_eq_left into] at persist retransmit
        simp only [Bool.and_eq_true, decide_eq_true_eq] at into
        exact .probe flat into retrans persist retransmit
      · next other =>
        rw [ite_eq_right other] at persist retransmit
        simp only [Bool.and_eq_true, decide_eq_true_eq] at other
        split at retrans
        · next off =>
          rw [ite_eq_left off] at persist retransmit
          exact .kept flat other retrans (.inr ⟨off, persist⟩) retransmit
        · next on =>
          rw [ite_eq_right on] at persist retransmit
          exact .kept flat other retrans (.inl persist) retransmit
  all_goals
    unfold sentPersist
    split <;> (try split) <;> (try split) <;> rfl

/-- A segment without text, SYN and FIN: what it does to the timers of the wait. It leaves the send variables, the send
buffer and the octets counted as they were. -/
theorem sent_empty {row out : conn.Conn B E} {built : output.Built} {now : U64}
    (run : output.Conn.sent iR iM eR eM row built now = ok out) (text : built.plan.text = 0#u64)
    (flags : built.plan.flags &&& (arrive.SYN ||| arrive.FIN) = 0#u8)
    (within : built.plan.seq.val ≤ row.incarnation.send.max.val) :
    EmptySent row out built.plan.seq now ∧ out.incarnation.send = row.incarnation.send ∧ out.send_buffer = row.send_buffer ∧
      out.incarnation.send_cold.ts_bytes_at = row.incarnation.send_cold.ts_bytes_at := by
  have no_text : ¬ built.plan.text > 0#u64 := by rw [text]; decide
  obtain @⟨f0, f1, self1, self2, self3, self4, moved, self5, self6, self7, _, dataEnd, endSeq, _, _, _,
    _, resend, idled, ends, karn, _, skip, ack, retrans, cold, tail⟩ := (sent_effect iR iM eR eM row built now out).mp run
  have s1 : Same row self1 := by
    cases resend with
    | no_resend | waits => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | resent_text _ some_ _ => exact absurd some_ no_text
    | resent_empty _ _ _ resent => cases (resent_effect iR iM eR eM _ _ _ _ _).mp resent <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have s2 : Same self1 self2 := by
    cases idled with
    | off _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | on _ sent =>
      rw [idle_sent_eq] at sent
      obtain rfl := Library.ok_inj sent
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨rfl, rfl, rfl⟩ : self3 = self2 ∧ endSeq = built.plan.seq := by
    cases ends with
    | plain _ added => exact ⟨rfl, UScalar.eq_of_val_eq (by have := Library.add_val added; rw [text] at this; simpa using this)⟩
    | syn_only some_ | with_fin some_ => exact absurd flags some_
  obtain rfl : self4 = self3 := by
    cases karn with
    | skip _ => rfl
    | karn advances _ => exact absurd rfl advances
  obtain ⟨_, rfl, next⟩ := TcpLayerTopTimersBurstSent.sent_skip_next skip
  obtain rfl := next.stays rfl
  have max : sentMaxSeq self4 built.plan.seq = self4.incarnation.send.max :=
    ite_eq_right (Nat.not_lt.mpr (within.trans_eq (congrArg (·.max.val) (s1.trans s2).send).symm))
  have s5 : Same self4 self5 := by
    cases ack with
    | no_ack _ => exact ⟨by simp only [max], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | ack_syn _ _ offered =>
      cases (offered_syn_effect iR iM eR eM _ _ _).mp offered
      exact ⟨by simp only [max], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | ack _ _ offered =>
      cases (offered_effect iR iM eR eM _ _ _).mp offered
      exact ⟨by simp only [max], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain rfl : self6 = self5 := by
    cases retrans with
    | skip _ => rfl
    | empty needs _ _ => simp [sentNeedsRetrans, text] at needs
    | text_hot some_ | text_cold some_ => exact absurd some_ no_text
  obtain rfl : self7 = self6 := by
    cases cold with
    | skip _ => rfl
    | cold some_ _ _ _ => exact absurd flags some_
  have before := (s1.trans s2).trans s5
  obtain ⟨sent, send, buffer, counted⟩ := tail_empty tail
  exact ⟨sent.of_same before, send.trans before.send, buffer.trans before.buffer, counted.trans before.counted⟩

end TcpLayerTopTimersWaits

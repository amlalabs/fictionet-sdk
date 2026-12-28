import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Inv.TopInv.RowDefs.TimerStart
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.Timeouts
import TcpLayer.Lemmas.Row.Recovery.Retx

/-! # The retransmission timer of a row runs from an entry of its log

The timer of a row with a segment that waits runs from the last time that segment was sent or put off,
the last ACK of new data, the last timeout, or the ECN-Echo that holds new data. Of a segment that was
put off the same holds of the time its stall began: the timer runs from there when a hold ends.
After a timeout that counts, the timer runs for no less than the whole timeout. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTimerStart

set_option autoImplicit false

namespace TcpLayerTopRowRecovery

variable {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}

/-- `deadline` is no later than the timeout after an entry of the log that is `P` of what was before it. -/
abbrev TimerFrom (inc : Inc Msg) (P : List (Entry Msg) → Entry Msg → Prop) (deadline : Nat) : Prop :=
  StartedBy tcpEndpointConfig.rto inc.agreed (entries inc.log) P (deadline : Rat)

/-- The entry starts the timer of the first segment of the row. -/
abbrev startsUna (row : conn.Conn Bf Rn) (inc : Inc Msg) (before : List (Entry Msg)) (e : Entry Msg) : Prop :=
  startsTimer inc.agreed before (UInt32.ofNat row.send.una.val) e

/-- The row has a retransmission timer: it is connected, and not in TIME-WAIT. -/
abbrev Timed (row : conn.Conn Bf Rn) : Prop := HasFourTuple row.state ∧ row.state ≠ .TimeWait

/-- With timeouts of the first segment counted, the last one came after their backoffs from the start of the stall
(RFC 9293 3.8.3 (a)), and the timer runs a whole timeout after it: "start the retransmission timer, such that it
expires after RTO seconds" (RFC 6298 5.6). -/
def RunsWhole (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  let count := retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val)
  0 < count → backoff count ≤ row.rtt.rto.val ∧
    ∃ t, .timerExpired t ∈ entries inc.log ∧ row.retrans.retry_since.val + backoffs count ≤ t + 1000 ∧
      (row.timers.retransmit ≠ seq.FAR → t + row.rtt.rto.val ≤ row.timers.retransmit.val)

/-- The log goes on without a timeout, and the timer still runs whole. -/
theorem RunsWhole.append {es : List (Entry Msg)} (h : RunsWhole row inc)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ es)
    (noExpiry : ∀ e ∈ es, ∀ t, e ≠ .timerExpired t)
    (una : row'.send.una = row.send.una) (rto : row'.rtt.rto = row.rtt.rto)
    (since : 0 < retransmissionTimeouts inc'.agreed (entries inc'.log) (UInt32.ofNat row'.send.una.val) →
      row'.retrans.retry_since = row.retrans.retry_since)
    (later : row'.timers.retransmit ≠ seq.FAR → ∀ t, .timerExpired t ∈ entries inc.log →
      (row.timers.retransmit ≠ seq.FAR → t + row.rtt.rto.val ≤ row.timers.retransmit.val) →
        t + row.rtt.rto.val ≤ row'.timers.retransmit.val) : RunsWhole row' inc' := by
  intro counted
  have fewer := retransmissionTimeouts_append_le inc.agreed (entries inc.log) es
    (UInt32.ofNat row.send.una.val) noExpiry
  have same := since counted
  simp only [agreed, log, una] at counted ⊢
  obtain ⟨doubled, t, member, took, whole⟩ := h (counted.trans_le fewer)
  rw [rto, same]
  exact ⟨(backoff_mono fewer).trans doubled, t, List.mem_append_left _ member,
    (Nat.add_le_add_left (backoffs_mono fewer) _).trans took, fun running => later running t member whole⟩

/-- A timer set at `now` runs a whole timeout after all that came before. -/
theorem runs_after {now t rto : Nat} {deadline : U64} (past : t ≤ now) (running : deadline ≠ seq.FAR)
    (set_ : deadline.val = min (now + rto) seq.FAR.val) : t + rto ≤ deadline.val := by
  have unsaturated : deadline.val ≠ seq.FAR.val := running ∘ UScalar.eq_of_val_eq
  omega

structure TimerStart (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop where
  waits : Timed row → (row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred) →
    TimerFrom inc (startsUna row inc) row.timers.retransmit.val
  stall : Timed row → row.retrans.first_handoff = .Deferred →
    TimerFrom inc (startsUna row inc) (row.retrans.retry_since.val + row.rtt.rto.val)
  whole : Timed row → (row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred) →
    RunsWhole row inc

theorem TimerStart.of_not_four (not : ¬ HasFourTuple row.state) : TimerStart row inc :=
  ⟨fun f => absurd f.1 not, fun f => absurd f.1 not, fun f => absurd f.1 not⟩

/-- Nothing waits. -/
theorem TimerStart.of_idle (idle : row.send.max.val ≤ row.send.una.val)
    (none_ : row.retrans.first_handoff = .None) : TimerStart row inc :=
  have quiet : ¬ (row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred) := fun waits =>
    waits.elim (Nat.not_lt.mpr idle) fun d => nomatch none_.symm.trans d
  ⟨fun _ waits => absurd waits quiet, fun _ d => (nomatch none_.symm.trans d), fun _ waits => absurd waits quiet⟩

/-- The row keeps what the record reads, and the log goes on without a timeout, without a sample next and without
an ACK of new data. -/
theorem TimerStart.of_append {es : List (Entry Msg)} (h : TimerStart row inc)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ es)
    (noSample : ∀ x ∈ es.takeWhile Entry.isReaction, x.isRtt = false)
    (four : Timed row' → Timed row)
    (una : row'.send.una = row.send.una) (smax : row'.send.max = row.send.max)
    (handoff : row'.retrans.first_handoff = row.retrans.first_handoff)
    (since : row'.retrans.retry_since = row.retrans.retry_since)
    (retransmit : row'.timers.retransmit = row.timers.retransmit)
    (rto : row'.rtt.rto = row.rtt.rto)
    (noNew : NoneNew inc.agreed (entries inc.log) es := by exact .of_quiet (by simp))
    (noExpiry : ∀ e ∈ es, ∀ t, e ≠ .timerExpired t := by simp) : TimerStart row' inc' := by
  refine ⟨?_, ?_, fun f waits => ?_⟩
  · intro f waits
    rw [una, smax, handoff] at waits
    have old := StartedBy.append (h.waits (four f) waits) (le_refl _) noSample noNew
    unfold TimerFrom startsUna
    rw [agreed, log, retransmit, una]
    exact old
  · intro f deferred
    rw [handoff] at deferred
    have old := StartedBy.append (h.stall (four f) deferred) (le_refl _) noSample noNew
    unfold TimerFrom startsUna
    rw [agreed, log, since, rto, una]
    exact old
  · rw [una, smax, handoff] at waits
    exact (h.whole (four f) waits).append agreed log noExpiry una rto (fun _ => since) fun running _ _ whole => by
      rw [retransmit] at running ⊢
      exact whole running

theorem TimerStart.of_same (h : TimerStart row inc)
    (four : Timed row' → Timed row)
    (una : row'.send.una = row.send.una) (smax : row'.send.max = row.send.max)
    (handoff : row'.retrans.first_handoff = row.retrans.first_handoff)
    (since : row'.retrans.retry_since = row.retrans.retry_since)
    (retransmit : row'.timers.retransmit = row.timers.retransmit)
    (rto : row'.rtt.rto = row.rtt.rto) : TimerStart row' inc :=
  h.of_append rfl (List.append_nil _).symm (fun _ member => nomatch member) four una smax handoff since
    retransmit rto

/-- The log goes on without a timeout, without a sample next and without an ACK of new data. -/
theorem TimerStart.log_append {es : List (Entry Msg)} (h : TimerStart row inc)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ es)
    (noSample : ∀ x ∈ es.takeWhile Entry.isReaction, x.isRtt = false)
    (noNew : NoneNew inc.agreed (entries inc.log) es := by exact .of_quiet (by simp))
    (noExpiry : ∀ e ∈ es, ∀ t, e ≠ .timerExpired t := by simp) : TimerStart row inc' :=
  h.of_append agreed log noSample id rfl rfl rfl rfl rfl rfl noNew noExpiry

theorem noSample_of_all {es : List (Entry Msg)} (all : ∀ x ∈ es, x.isRtt = false) :
    ∀ x ∈ es.takeWhile Entry.isReaction, x.isRtt = false :=
  fun x member => all x ((List.takeWhile_prefix _).subset member)

/-- A deadline set at `now` for the timeout of the row, by the first entry of a step at that time. -/
theorem TimerFrom.set {P : List (Entry Msg) → Entry Msg → Prop} {before es : List (Entry Msg)} {e : Entry Msg}
    {now : Nat} {deadline : Nat} (log : entries inc.log = before ++ e :: es) (is_ : P before e) (at_ : now ≤ e.time)
    (quiet : rtoAfter tcpEndpointConfig.rto inc.agreed (before ++ e :: es) =
      rtoAfter tcpEndpointConfig.rto inc.agreed (before ++ e :: es.takeWhile Entry.isReaction))
    (noSamples : ∀ x ∈ es.dropWhile Entry.isReaction, x.isRtt = false)
    (runs : (∃ x m, e = .received x m) ∨ ∀ x m, .received x m ∉ es)
    (rto : (row.rtt.rto.val : Rat) ≤
      TcpLayerRtoWhole.wholeRto tcpEndpointConfig.rto inc.agreed (entries inc.log))
    (bound : deadline ≤ now + row.rtt.rto.val) : TimerFrom inc P deadline := by
  unfold TimerFrom
  rw [log] at rto ⊢
  refine StartedBy.set is_ quiet noSamples runs ?_
  have timely : (deadline : Rat) ≤ (now : Rat) + (row.rtt.rto.val : Rat) := by exact_mod_cast bound
  have late : (now : Rat) ≤ (e.time : Rat) := by exact_mod_cast at_
  linarith

/-- The first segment is put off at the time of an entry: its stall begins, and without a hold its timer. Under a
hold the timer is one of the old log. -/
theorem TimerStart.starts {e : Entry Msg}
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ [e])
    (is_ : startsUna row' inc (entries inc.log) e) (noSample : e.isRtt = false)
    (rto : (row'.rtt.rto.val : Rat) ≤
      TcpLayerRtoWhole.wholeRto tcpEndpointConfig.rto inc'.agreed (entries inc'.log))
    (held : row.ecn.timer_hold = true → TimerFrom inc (startsUna row' inc) row'.timers.retransmit.val)
    (free : row.ecn.timer_hold = false → row'.timers.retransmit.val ≤ e.time + row'.rtt.rto.val)
    (since : row'.retrans.retry_since.val ≤ e.time)
    (quiet : ∀ x m, e ≠ .received x m)
    (uncounted : retransmissionTimeouts inc'.agreed (entries inc'.log) (UInt32.ofNat row'.send.una.val) = 0) :
    TimerStart row' inc' := by
  have sets {deadline : Nat} (bound : deadline ≤ e.time + row'.rtt.rto.val) :
      TimerFrom inc' (startsUna row' inc') deadline :=
    TimerFrom.set (row := row') log (by unfold startsUna; rw [agreed]; exact is_) (le_refl _) rfl
      (fun _ member => nomatch member) (.inr fun _ _ member => nomatch member) rto bound
  refine ⟨fun _ _ => ?_, fun _ _ => sets (Nat.add_le_add_right since _),
    fun _ _ counted => absurd uncounted counted.ne'⟩
  cases on : row.ecn.timer_hold with
  | false => exact sets (free on)
  | true =>
    have old := StartedBy.append (es := [e]) (held on) (le_refl _)
      (noSample_of_all fun x member => by rw [List.mem_singleton.mp member]; exact noSample)
      (.of_quiet fun x m member => quiet x m (List.mem_singleton.mp member).symm)
    unfold TimerFrom startsUna
    rw [agreed, log]
    exact old

/-- The hold ends while a segment is put off: its timer runs from the start of its stall. -/
theorem TimerStart.released {es : List (Entry Msg)} (h : TimerStart row inc)
    (log : entries inc'.log = entries inc.log ++ es) (agreed : inc'.agreed = inc.agreed)
    (noSample : ∀ x ∈ es.takeWhile Entry.isReaction, x.isRtt = false)
    (noNew : NoneNew inc.agreed (entries inc.log) es)
    (four : Timed row' → Timed row)
    (una : row'.send.una = row.send.una) (since : row'.retrans.retry_since = row.retrans.retry_since)
    (rto : row'.rtt.rto = row.rtt.rto) (deferred : row.retrans.first_handoff = .Deferred)
    (until_ : row'.timers.retransmit.val ≤ row.retrans.retry_since.val + row.rtt.rto.val)
    (noExpiry : ∀ e ∈ es, ∀ t, e ≠ .timerExpired t) (over : row.timers.retransmit ≠ seq.FAR)
    (later : row.timers.retransmit.val ≤ row'.timers.retransmit.val) : TimerStart row' inc' := by
  have stalls (f : Timed row') {deadline : Nat}
      (bound : deadline ≤ row.retrans.retry_since.val + row.rtt.rto.val) :
      TimerFrom inc' (startsUna row' inc') deadline := by
    have old := StartedBy.append (h.stall (four f) deferred) (Nat.cast_le.mpr bound) noSample noNew
    unfold TimerFrom startsUna
    rw [agreed, log, una]
    exact old
  exact ⟨fun f _ => stalls f until_,
    fun f _ => stalls f (by rw [since, rto]),
    fun f _ => (h.whole (four f) (.inr deferred)).append agreed log noExpiry una rto (fun _ => since)
      fun _ _ _ whole => (whole over).trans later⟩

/-- A deadline that saturates is no later than the exact one. -/
theorem saturated_le (now rto : U64) : (core.num.U64.saturating_add now rto).val ≤ now.val + rto.val := by
  rw [core.num.U64.saturating_add_val_eq]
  exact Nat.min_le_right _ _

/-- One timeout of the row after `now`, as the code sets it, is no later than the exact one. -/
theorem deadline_le (now : U64) (row : conn.Conn Bf Rn) :
    (core.num.U64.saturating_add now (TcpEffect.rtoMs row)).val ≤ now.val + row.rtt.rto.val := by
  refine (saturated_le now _).trans (Nat.add_le_add_left ?_ _)
  rw [TcpEffect.rtoMs_val]
  exact Nat.min_le_left _ _

/-- The deadline the code sets is one timeout of the row after `now`, unless it saturates. -/
theorem deadline_eq (now : U64) (row : conn.Conn Bf Rn) :
    (core.num.U64.saturating_add now (TcpEffect.rtoMs row)).val = min (now.val + row.rtt.rto.val) seq.FAR.val := by
  rw [core.num.U64.saturating_add_val_eq, TcpEffect.rtoMs_val, seq.FAR_val_max]
  change _ = min (now.val + row.incarnation.rtt.rto.val) _
  scalar_tac

/-- A timer that runs out within one timeout of the row runs out by the deadline the code sets. -/
theorem le_deadline {timer now : U64} (soon : timer.val ≤ now.val + row.rtt.rto.val) :
    timer.val ≤ (core.num.U64.saturating_add now (TcpEffect.rtoMs row)).val := by
  rw [core.num.U64.saturating_add_val_eq, TcpEffect.rtoMs_val, seq.FAR_val_max]
  change _ ≤ now.val + row.incarnation.rtt.rto.val at soon
  scalar_tac

/-- The timer's start kept by a step whose new row is written as the old one with other fields
changed, or with equations in context, and whose log goes on without a sample next. -/
macro "timer_keep" : tactic =>
  `(tactic| first
    | exact id
    | (intro old
       refine TcpLayerTopRowRecovery.TimerStart.of_append (es := ?es) old ?agreed ?log ?noSample ?four ?una ?smax ?handoff ?since
         ?retransmit ?rto ?noNew ?noExpiry
       case log => first | exact (List.append_nil _).symm | assumption
       case agreed => first | rfl | assumption
       case noSample => first | (intro _ member; nomatch member) | (exact fun _ member => by simp at member) |
         (simp [List.takeWhile, Entry.isReaction, Entry.isRtt]; done)
       case noNew => exact .of_quiet (by simp)
       case noExpiry => simp
       case four => first | exact id | (intro f; simpa only [*] using f)
       all_goals first | rr_keep | (simp only [*]; done)))

end TcpLayerTopRowRecovery

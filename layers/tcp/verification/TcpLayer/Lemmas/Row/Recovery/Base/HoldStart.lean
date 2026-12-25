import TcpLayer.Inv.TopInv.RowDefs.EcnHoldStart
import TcpLayer.Lemmas.Row.Recovery.Base.TimerStart

/-! # The hold of a row starts at an ECN-Echo of its log

While new data is held (RFC 3168 section 6.1.2) the log has the echo that started the hold, and
`hold_end` is at most one timeout after it. With nothing in flight the timer runs out at `hold_end`.
An echo can come while a segment is put off below and nothing is in flight: the timer of that segment
runs out at most one timeout after an entry of the log, so not after the hold. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerEcnEcho

set_option autoImplicit false

namespace TcpLayerTopRowRecovery

variable {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}

/-- The timer runs out at most one timeout of the row after an entry of the log. -/
abbrev TimerSoon (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  ∃ e ∈ entries inc.log, row.timers.retransmit.val ≤ e.time + row.rtt.rto.val

structure HoldStart (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop where
  counted : Timed row → EchoesCounted inc.agreed (entries inc.log)
  held : Timed row → row.ecn.timer_hold = true →
    EchoHoldsUntil tcpEndpointConfig.rto inc.agreed (entries inc.log) row.ecn.hold_end.val
  timer : Timed row → row.ecn.timer_hold = true → row.send.una = row.send.max →
    row.timers.retransmit = row.ecn.hold_end
  soon : Timed row → row.ecn.timer_hold = false → row.send.una = row.send.max →
    row.retrans.first_handoff = .Deferred → TimerSoon row inc

theorem HoldStart.of_not_timed (not : ¬ Timed row) : HoldStart row inc :=
  ⟨fun f => absurd f not, fun f => absurd f not, fun f => absurd f not, fun f => absurd f not⟩

/-- The echo started the hold, for whatever goes first next. -/
theorem HoldStart.standing (h : HoldStart row inc) (timed : Timed row)
    (on : row.ecn.timer_hold = true) (y : UInt32) :
    TimerFrom inc (TcpLayerTimerStart.startsTimer inc.agreed · y ·) row.ecn.hold_end.val := by
  obtain ⟨i, x, m, at_, echo, bound, -⟩ := h.held timed on
  exact ⟨i, _, at_, Or.inr (Or.inl echo), bound⟩

/-- With nothing in flight under a hold the echo started the timer. -/
theorem HoldStart.idle (h : HoldStart row inc) (timed : Timed row) (on : row.ecn.timer_hold = true)
    (idle : row.send.una = row.send.max) (y : UInt32) :
    TimerFrom inc (TcpLayerTimerStart.startsTimer inc.agreed · y ·) row.timers.retransmit.val := by
  rw [h.timer timed on idle]
  exact h.standing timed on y

/-- No hold stands: a new connection, or the timer ran out. -/
theorem HoldStart.of_free (counted : Timed row → EchoesCounted inc.agreed (entries inc.log))
    (free : row.ecn.timer_hold = false)
    (soon : row.retrans.first_handoff = .Deferred → TimerSoon row inc) : HoldStart row inc :=
  ⟨counted, fun _ held => (nomatch free.symm.trans held), fun _ held => (nomatch free.symm.trans held),
    fun _ _ _ => soon⟩

/-- The row keeps its hold, and the log goes on without a timeout and without a sample next. The timer
may move while something is in flight. -/
theorem HoldStart.of_append {es : List (Entry Msg)} (h : HoldStart row inc)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ es)
    (counted : EchoesCounted inc.agreed (entries inc.log) →
      EchoesCounted inc.agreed (entries inc.log ++ es))
    (noExpiry : ∀ e ∈ es, e.ecnHoldExpiry? = none)
    (noSample : ∀ e ∈ es.takeWhile Entry.isReaction, e.isRtt = false)
    (four : Timed row' → Timed row)
    (hold : row'.ecn.timer_hold = row.ecn.timer_hold ∧ row'.ecn.hold_end = row.ecn.hold_end)
    (timer : row'.send.una = row'.send.max →
      row.send.una = row.send.max ∧ row'.timers.retransmit = row.timers.retransmit)
    (deferred : row.ecn.timer_hold = false → row'.retrans.first_handoff = .Deferred →
      row.retrans.first_handoff = .Deferred ∧ row'.rtt.rto = row.rtt.rto) :
    HoldStart row' inc' := by
  refine ⟨fun f => ?_, fun f held => ?_, fun f held idle => ?_, fun f free idle put => ?_⟩
  · rw [agreed, log]
    exact counted (h.counted (four f))
  · rw [hold.1] at held
    rw [agreed, log, hold.2]
    exact (h.held (four f) held).append noExpiry noSample
  · rw [hold.1] at held
    rw [(timer idle).2, hold.2]
    exact h.timer (four f) held (timer idle).1
  · rw [hold.1] at free
    obtain ⟨was, rto⟩ := deferred free put
    obtain ⟨e, member, bound⟩ := h.soon (four f) free (timer idle).1 was
    exact ⟨e, by rw [log]; exact List.mem_append_left _ member, by rw [(timer idle).2, rto]; exact bound⟩

theorem HoldStart.of_same (h : HoldStart row inc) (four : Timed row' → Timed row)
    (una : row'.send.una = row.send.una) (smax : row'.send.max = row.send.max)
    (handoff : row'.retrans.first_handoff = row.retrans.first_handoff)
    (retransmit : row'.timers.retransmit = row.timers.retransmit)
    (hold : row'.ecn.timer_hold = row.ecn.timer_hold ∧ row'.ecn.hold_end = row.ecn.hold_end)
    (rto : row'.rtt.rto = row.rtt.rto) :
    HoldStart row' inc :=
  h.of_append rfl (List.append_nil _).symm (by rw [List.append_nil]; exact id)
    (fun _ member => nomatch member) (fun _ member => nomatch member) four hold
    (fun idle => ⟨by rw [← una, ← smax]; exact idle, retransmit⟩) fun _ put => ⟨handoff ▸ put, rto⟩

/-- The log goes on without an arrival, a timeout or a sample next. -/
theorem HoldStart.log_append {es : List (Entry Msg)} (h : HoldStart row inc)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ es)
    (noArrival : ∀ y m, .received y m ∉ es) (noExpiry : ∀ e ∈ es, e.ecnHoldExpiry? = none)
    (noSample : ∀ e ∈ es.takeWhile Entry.isReaction, e.isRtt = false) : HoldStart row inc' :=
  h.of_append agreed log (·.quiet noArrival) noExpiry noSample id ⟨rfl, rfl⟩
    (fun idle => ⟨idle, rfl⟩) fun _ put => ⟨put, rfl⟩

/-- The arrival is no echo at one segment. -/
theorem HoldStart.arrival {x : Rx} {m : RecvMore} {es : List (Entry Msg)} (h : HoldStart row inc)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .received x m :: es)
    (noEcho : ¬ EchoAtOne inc.agreed (entries inc.log) x)
    (noArrival : ∀ y m, .received y m ∉ es) (noExpiry : ∀ e ∈ es, e.ecnHoldExpiry? = none) :
    HoldStart row inc' :=
  h.of_append agreed log (·.arrival noArrival fun echo => absurd echo noEcho)
    (List.forall_mem_cons.mpr ⟨rfl, noExpiry⟩) (by simp [List.takeWhile, Entry.isReaction]) id
    ⟨rfl, rfl⟩ (fun idle => ⟨idle, rfl⟩) fun _ put => ⟨put, rfl⟩

/-- The hold ends: a timer ran out. -/
theorem HoldStart.release {es : List (Entry Msg)} (h : HoldStart row inc)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ es)
    (noArrival : ∀ y m, .received y m ∉ es) (four : Timed row' → Timed row)
    (free : row'.ecn.timer_hold = false)
    (soon : row'.retrans.first_handoff = .Deferred → TimerSoon row' inc') : HoldStart row' inc' :=
  .of_free (fun f => by rw [agreed, log]; exact (h.counted (four f)).quiet noArrival) free soon

/-- The echo that is the arrival of this step starts the hold for the timeout of the row. -/
theorem HoldStart.start {x : Rx} {m : RecvMore} {es : List (Entry Msg)} (h : HoldStart row inc)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .received x m :: es)
    (echo : EchoAtOne inc.agreed (entries inc.log) x)
    (cut : CountedAt inc.agreed (entries inc.log ++ .received x m :: es)
      (sentNew inc.agreed (entries inc.log)))
    (noArrival : ∀ y m, .received y m ∉ es) (noExpiry : ∀ e ∈ es, e.ecnHoldExpiry? = none)
    (quiet : rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log ++ .received x m :: es) =
      rtoAfter tcpEndpointConfig.rto inc.agreed
        (entries inc.log ++ .received x m :: es.takeWhile Entry.isReaction))
    (noSamples : ∀ e ∈ es.dropWhile Entry.isReaction, e.isRtt = false)
    (rto : (row'.rtt.rto.val : Rat) ≤
      TcpLayerRtoWhole.wholeRto tcpEndpointConfig.rto inc'.agreed (entries inc'.log))
    (four : Timed row' → Timed row) (on : row'.ecn.timer_hold = true) (ends : row'.ecn.hold_end.val ≤ x.t + row'.rtt.rto.val)
    (timer : row'.send.una = row'.send.max → row'.timers.retransmit = row'.ecn.hold_end) :
    HoldStart row' inc' := by
  rw [agreed, log] at rto
  refine ⟨fun f => ?_, fun f _ => ?_, fun _ _ => timer, fun _ free => nomatch free.symm.trans on⟩ <;>
    rw [agreed, log]
  · exact (h.counted (four f)).arrival noArrival fun _ => cut
  · refine .start ((h.counted (four f)).first echo) quiet noSamples noExpiry ?_
    have timely : (row'.ecn.hold_end.val : Rat) ≤ (x.t : Rat) + (row'.rtt.rto.val : Rat) := by
      exact_mod_cast ends
    linarith

/-- The hold's start kept by a step whose new row is written as the old one with other fields
changed, or with equations in context, and whose log goes on without an arrival, a timeout or a
sample next. -/
macro "hold_keep" : tactic =>
  `(tactic| first
    | exact id
    | (intro old
       refine TcpLayerTopRowRecovery.HoldStart.of_append (es := ?es) old ?agreed ?log ?counted ?noExpiry
         ?noSample ?four ?hold ?timer ?deferred
       case log => first | exact (List.append_nil _).symm | assumption
       case agreed => first | rfl | assumption
       case counted => first | (rw [List.append_nil]; exact id) | exact (·.quiet (by simp))
       case noExpiry => simp [Entry.ecnHoldExpiry?]
       case noSample => simp [List.takeWhile, Entry.isReaction, Entry.isRtt]
       case four => first | exact id | (intro f; simpa only [TcpLayerTopRowRecovery.Timed, *] using f)
       case hold => first | exact ⟨rfl, rfl⟩ | (constructor <;> first | rr_keep | (simp only [*]; done))
       case timer => first | exact fun idle => ⟨idle, rfl⟩ | (intro idle; simp_all)
       case deferred => first | exact fun _ put => ⟨put, rfl⟩ | (intro _ put; simp_all)))

end TcpLayerTopRowRecovery

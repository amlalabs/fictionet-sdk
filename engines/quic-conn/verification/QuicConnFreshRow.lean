import QuicConnLossyWitness

/-!
# Settled rows (RFC 9002 Appendix A.7 and A.10; Decision 13)

`FreshRow` is a packet still tracked as sent: neither acknowledged by an
earlier ACK frame nor declared lost. `NewlyAcked` and `RttSample` read only
such rows, as Appendix A.7 reads only `sent_packets` and Appendix A.10 removes
a lost packet from it.

`settle s` frees every settled row (acknowledged or lost). The theorems below
show which parts of the relation do not tell `s` and `settle s` apart: the ACK
frame's recovery (`AckRecovery`), the PTO timer (`PtoAt`, `PtoDue`), the loss
timer (`LossPending`), the row limit (`SentHeld`), the flight total
(`FlightBytes`), and every duty other than `.verdict` (`due_settle`). The
verdict duty is due on a lost row the peer acknowledges late
(`late_ack_verdict_due`), so it reads a lost row; the readers that remain are
listed on the board (Decision 13, fork A, iteration 3).

`lateAckRun` is `lossyRun` up to the loss of Initial 0, then a server Initial
whose ACK frame covers Initial 0 alone: the ACK newly acknowledges nothing, so
the PTO backoff, the timer and the RTT estimate are unchanged.
-/

namespace QuicConnSpec

/-- RFC 9002 Appendix A.7 and A.10: a row still tracked as sent. -/
def Unsettled (r : Sent) : Bool := !r.acknowledged && !r.lost

/-- The machine with every settled row (acknowledged or lost) freed. -/
def settle (s : Machine) : Machine :=
  { s with sent := fun sp n => (s.sent sp n).filter Unsettled }

variable {s : Machine} {sp : Space} {ranges : List (Nat × Nat)}

theorem settle_some {n : Nat} {r : Sent} :
    (settle s).sent sp n = some r ↔
      s.sent sp n = some r ∧ r.acknowledged = false ∧ r.lost = false := by
  show (s.sent sp n).filter Unsettled = some r ↔ _
  cases s.sent sp n with
  | none => simp [Option.filter]
  | some x =>
    cases a : x.acknowledged <;> cases l : x.lost <;>
      simp [Option.filter, Unsettled, a, l] <;> intro e <;> subst e <;> simp_all

theorem fresh_settle {n : Nat} {r : Sent} :
    FreshRow (settle s) sp ranges n r ↔ FreshRow s sp ranges n r :=
  ⟨fun ⟨c, h, a, l, p⟩ => ⟨c, (settle_some.mp h).1, a, l, p⟩,
   fun ⟨c, h, a, l, p⟩ => ⟨c, settle_some.mpr ⟨h, a, l⟩, a, l, p⟩⟩

theorem newly_settle : NewlyAcked (settle s) sp ranges ↔ NewlyAcked s sp ranges :=
  ⟨fun ⟨n, r, f⟩ => ⟨n, r, fresh_settle.mp f⟩, fun ⟨n, r, f⟩ => ⟨n, r, fresh_settle.mpr f⟩⟩

theorem sample_settle {x : Nat} : RttSample (settle s) sp ranges x ↔ RttSample s sp ranges x :=
  ⟨fun ⟨lo, la, rest, rec, e, f, ep, sm, n, el, f2, a, b⟩ =>
     ⟨lo, la, rest, rec, e, fresh_settle.mp f, ep, sm, n, el, fresh_settle.mp f2, a, b⟩,
   fun ⟨lo, la, rest, rec, e, f, ep, sm, n, el, f2, a, b⟩ =>
     ⟨lo, la, rest, rec, e, fresh_settle.mpr f, ep, sm, n, el, fresh_settle.mpr f2, a, b⟩⟩

/-- RFC 9002 section 5.1: a frame that yields a sample newly acknowledges a
packet. -/
theorem sample_newly {x : Nat} (h : RttSample s sp ranges x) : NewlyAcked s sp ranges :=
  let ⟨_, largest, _, record, _, fresh, _⟩ := h
  ⟨largest, record, fresh⟩

/-- RFC 9002 Appendix A.7: an ACK frame's effect on the estimator, the
backoff and the timer reads no settled row. -/
theorem recovery_settle {delay count armed : Nat} {rtt : Rtt} :
    AckRecovery (settle s) sp ranges delay rtt count armed ↔
      AckRecovery s sp ranges delay rtt count armed := by
  constructor
  · rintro ⟨est, timer⟩
    refine ⟨?_, ?_⟩
    · rcases est with ⟨x, smp, upd⟩ | ⟨none_, same⟩
      · exact .inl ⟨x, sample_settle.mp smp, upd⟩
      · exact .inr ⟨fun ⟨x, smp⟩ => none_ ⟨x, sample_settle.mpr smp⟩, same⟩
    · rcases timer with ⟨nw, a, c⟩ | ⟨nn, a, c⟩
      · exact .inl ⟨newly_settle.mp nw, a, c⟩
      · exact .inr ⟨fun nw => nn (newly_settle.mpr nw), a, c⟩
  · rintro ⟨est, timer⟩
    refine ⟨?_, ?_⟩
    · rcases est with ⟨x, smp, upd⟩ | ⟨none_, same⟩
      · exact .inl ⟨x, sample_settle.mpr smp, upd⟩
      · exact .inr ⟨fun ⟨x, smp⟩ => none_ ⟨x, sample_settle.mp smp⟩, same⟩
    · rcases timer with ⟨nw, a, c⟩ | ⟨nn, a, c⟩
      · exact .inl ⟨newly_settle.mpr nw, a, c⟩
      · exact .inr ⟨fun nw => nn (newly_settle.mp nw), a, c⟩

theorem held_settle {k : Space × Nat} : SentHeld (settle s) k ↔ SentHeld s k :=
  ⟨fun ⟨r, h, a, l⟩ => ⟨r, (settle_some.mp h).1, a, l⟩,
   fun ⟨r, h, a, l⟩ => ⟨r, settle_some.mpr ⟨h, a, l⟩, a, l⟩⟩

/-- `Step.send`'s and `Step.probe`'s row limit counts no settled row. -/
theorem room_settle {n : Nat} : AtMost (SentHeld (settle s)) n ↔ AtMost (SentHeld s) n := by
  have e : SentHeld (settle s) = SentHeld s := funext fun _ => propext held_settle
  rw [e]

theorem row_bytes_settle (n : Nat) :
    (((settle s).sent sp n).map (CurrentBytes (settle s))).getD 0 =
      ((s.sent sp n).map (CurrentBytes s)).getD 0 := by
  show (((s.sent sp n).filter Unsettled).map (CurrentBytes s)).getD 0 = _
  cases s.sent sp n with
  | none => rfl
  | some r =>
    cases a : r.acknowledged <;> cases l : r.lost <;>
      simp [Option.filter, Unsettled, CurrentBytes, OutstandingBytes, a, l]

/-- RFC 9002 sections 2 and 7: the flight total counts no settled row. -/
theorem flight_settle : FlightBytes (settle s) = FlightBytes s := by
  unfold FlightBytes SpaceFlight
  simp only [row_bytes_settle]
  rfl

theorem eliciting_settle : ElicitingIn (settle s) sp ↔ ElicitingIn s sp :=
  ⟨fun ⟨n, r, h, a, l, e⟩ => ⟨n, r, (settle_some.mp h).1, a, l, e⟩,
   fun ⟨n, r, h, a, l, e⟩ => ⟨n, r, settle_some.mpr ⟨h, a, l⟩, a, l, e⟩⟩

theorem pto_eligible_settle : PtoEligible (settle s) sp ↔ PtoEligible s sp :=
  ⟨fun ⟨d, e, a⟩ => ⟨d, eliciting_settle.mp e, a⟩, fun ⟨d, e, a⟩ => ⟨d, eliciting_settle.mpr e, a⟩⟩

theorem loss_pending_settle : LossPending (settle s) ↔ LossPending s :=
  ⟨fun ⟨sp, n, r, l, d, h, a, lo, f, p, lt, pa⟩ =>
     ⟨sp, n, r, l, d, (settle_some.mp h).1, a, lo, f, p, lt, pa⟩,
   fun ⟨sp, n, r, l, d, h, a, lo, f, p, lt, pa⟩ =>
     ⟨sp, n, r, l, d, settle_some.mpr ⟨h, a, lo⟩, a, lo, f, p, lt, pa⟩⟩

theorem pto_at_settle {d : Nat} : PtoAt (settle s) sp d ↔ PtoAt s sp d := by
  constructor
  · rintro ⟨lv, am, lp, ⟨el, rest⟩ | ⟨pv, all, e, dd⟩⟩
    · exact ⟨lv, am, fun x => lp (loss_pending_settle.mpr x), .inl ⟨pto_eligible_settle.mp el, rest⟩⟩
    · exact ⟨lv, am, fun x => lp (loss_pending_settle.mpr x),
        .inr ⟨pv, fun o x => all o (pto_eligible_settle.mpr x), e, dd⟩⟩
  · rintro ⟨lv, am, lp, ⟨el, rest⟩ | ⟨pv, all, e, dd⟩⟩
    · exact ⟨lv, am, fun x => lp (loss_pending_settle.mp x), .inl ⟨pto_eligible_settle.mpr el, rest⟩⟩
    · exact ⟨lv, am, fun x => lp (loss_pending_settle.mp x),
        .inr ⟨pv, fun o x => all o (pto_eligible_settle.mp x), e, dd⟩⟩

/-- RFC 9002 section 6.2.1: the PTO falls due without reading a settled row. -/
theorem pto_due_settle : PtoDue (settle s) sp ↔ PtoDue s sp :=
  ⟨fun ⟨d, a, le, m⟩ => ⟨d, pto_at_settle.mp a, le, fun o d' x => m o d' (pto_at_settle.mpr x)⟩,
   fun ⟨d, a, le, m⟩ => ⟨d, pto_at_settle.mpr a, le, fun o d' x => m o d' (pto_at_settle.mp x)⟩⟩

theorem in_flight_byte_settle {offset : Nat} :
    InFlightByte (settle s) sp offset ↔ InFlightByte s sp offset :=
  ⟨fun ⟨n, r, h, a, l, c⟩ => ⟨n, r, (settle_some.mp h).1, a, l, c⟩,
   fun ⟨n, r, h, a, l, c⟩ => ⟨n, r, settle_some.mpr ⟨h, a, l⟩, a, l, c⟩⟩

theorem eliciting_above_settle : ElicitingAbove (settle s) sp ↔ ElicitingAbove s sp :=
  ⟨fun ⟨n, r, h, a, l, e, all⟩ => ⟨n, r, (settle_some.mp h).1, a, l, e, all⟩,
   fun ⟨n, r, h, a, l, e, all⟩ => ⟨n, r, settle_some.mpr ⟨h, a, l⟩, a, l, e, all⟩⟩

/-- Decision 13: no duty other than `.verdict` reads a settled row. -/
theorem due_settle (d : Duty) (other : ∀ sp n, d ≠ .verdict sp n) :
    Due (settle s) d ↔ Due s d := by
  cases d with
  | verdict sp n => exact absurd rfl (other sp n)
  | pto sp => exact pto_due_settle
  | loss sp n =>
    exact ⟨fun ⟨lv, r, h, la⟩ => ⟨lv, r, (settle_some.mp h).1, la⟩,
      fun ⟨lv, r, h, la⟩ => ⟨lv, r, settle_some.mpr ⟨h, la.1, la.2.1⟩, la⟩⟩
  | crypto sp offset =>
    exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, fun x => e (in_flight_byte_settle.mpr x)⟩,
      fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, fun x => e (in_flight_byte_settle.mp x)⟩⟩
  | elicit sp =>
    exact ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, fun x => e (eliciting_above_settle.mpr x), f, g⟩,
      fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, fun x => e (eliciting_above_settle.mp x), f, g⟩⟩
  | _ => exact Iff.rfl

/-- The verdict duty with settled rows freed: due only on an unsettled row. -/
theorem verdict_settle {n : Nat} :
    Due (settle s) (.verdict sp n) ↔
      Due s (.verdict sp n) ∧ ∀ r, s.sent sp n = some r → r.lost = false := by
  constructor
  · rintro ⟨lv, r, h, p, a⟩
    obtain ⟨h, -, l⟩ := settle_some.mp h
    exact ⟨⟨lv, r, h, p, a⟩, fun r' h' => by rw [h] at h'; cases h'; exact l⟩
  · rintro ⟨⟨lv, r, h, p, a⟩, unlost⟩
    exact ⟨lv, r, settle_some.mpr ⟨h, a, unlost r h⟩, p, a⟩

/-- Decision 13, the form that holds: an ACK frame's recovery, the PTO, the
loss timer, the flight total, the row limit and every duty but `.verdict`
read no settled row, so an engine that frees settled rows meets them as one
that keeps them. The readers that remain are on the board. -/
theorem settled_rows_unread :
    (∀ delay rtt count armed, AckRecovery (settle s) sp ranges delay rtt count armed ↔
      AckRecovery s sp ranges delay rtt count armed) ∧
    (PtoDue (settle s) sp ↔ PtoDue s sp) ∧ (LossPending (settle s) ↔ LossPending s) ∧
    FlightBytes (settle s) = FlightBytes s ∧
    (∀ n, AtMost (SentHeld (settle s)) n ↔ AtMost (SentHeld s) n) ∧
    (∀ d, (∀ sp n, d ≠ .verdict sp n) → (Due (settle s) d ↔ Due s d)) :=
  ⟨fun _ _ _ _ => recovery_settle, pto_due_settle, loss_pending_settle, flight_settle,
    fun _ => room_settle, due_settle⟩

end QuicConnSpec

/-! ## The late ACK of a lost row -/

namespace QuicConnSpec.LateAckWitness

open QuicSpec
open QuicConnSpec
open QuicConnSpec.TrackedWitness
open QuicConnSpec.TimedWitness
open QuicConnSpec.SilentWitness
open QuicConnSpec.LossyWitness

set_option linter.unusedSimpArgs false

/-- An ACK of Initial 0 alone. -/
def ackZero : Frame := .ack 0 0 0 [] none

/-- The server's Initial 1, at 1041 ms, with the ACK of Initial 0: its real
size, a long header with the two connection IDs, no token, a one-byte packet
number, the five-byte ACK frame and the 16-byte tag. -/
def qc : Packet :=
  { DutiesWitness.q1 with
    number := 1, truncated := 1, frames := [ackZero],
    bytes := PacketBytes .initial own retryPeer [] 1 (FrameBytes ackZero),
    datagramBytes := PacketBytes .initial own retryPeer [] 1 (FrameBytes ackZero),
    controlledReceiveTime := 1041 }

/-- The peer's acknowledgments after the ACK frame. -/
noncomputable def table0 : Space → Nat → Bool :=
  setAt l12.peerAcked .initial (fun n => l12.peerAcked .initial n ||
    (([(0, 0)] : List (Nat × Nat)).any (fun range => decide (range.1 ≤ n ∧ n ≤ range.2)) &&
      decide (n < l12.next .initial)))

/-- The state after the ACK frame: the estimate, the backoff and the timer
are kept. -/
noncomputable def l12f : Machine :=
  { l12 with peerAcked := table0, updateAcknowledgedAt := updateAckTime l12 .initial [(0, 0)],
             rtt := l12.rtt, ptoCount := l12.ptoCount, timerSet := l12.timerSet }

noncomputable def l13a : Machine := received l12 qc l12f

noncomputable def recoveryOut : List Effect :=
  [.recoveryAck .initial [(0, 0)] (0 * 2^((l12.parameters.map (·.ackDelayExponent)).getD 3) / 1000) none]

/-- `losimp` with the late ACK's packet and states. -/
macro "lasimp" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| ((try simp only [qc, ackZero, table0, l12f, l13a, recoveryOut] $[$loc]?) <;>
    losimp $[$loc]?))

/-- RFC 9002 Appendix A.7 and A.10: Initial 0 is lost, so the ACK of it alone
newly acknowledges nothing. -/
theorem zero_not_newly : ¬ NewlyAcked l12 .initial [(0, 0)] := by
  rintro ⟨n, r, cov, h, -, l, -⟩
  obtain ⟨lo, hi, mem, a, b⟩ := cov
  simp only [List.mem_singleton, Prod.mk.injEq] at mem
  obtain ⟨rfl, rfl⟩ := mem
  have : n = 0 := by omega
  subst this
  lasimp at h
  subst h
  simp at l

theorem zero_no_sample : ¬ ∃ x, RttSample l12 .initial [(0, 0)] x :=
  fun ⟨_, smp⟩ => zero_not_newly (sample_newly smp)

theorem ack_zero_frame : FrameStep l12 qc ackZero recoveryOut l12f := by
  refine FrameStep.ack (ranges := [(0, 0)]) (rtt := l12.rtt) (count := l12.ptoCount)
    (armed := l12.timerSet) (by lasimp) (by lasimp) (fun n cov => by lasimp at cov ⊢; omega)
    ⟨.inr ⟨zero_no_sample, rfl⟩, .inr ⟨zero_not_newly, rfl, rfl⟩⟩

/-- The receive step's output. -/
noncomputable def lateOut : List Effect :=
  authenticationEffect l12 ++ (recoveryOut ++ []) ++
    (if false && l12f.validated qc.source && decide (qc.source.host ≠ l12f.lastValidated.host)
      then [.recoveryReset] else []) ++
    (if l12.role = .server ∧ qc.space = .handshake ∧ l12.discarded .initial = false
      then [.recoveryDiscard .initial] else [])

theorem late_recv : Step l12 (.packet qc) lateOut l13a := by
  have frames : Frames (applyGeneration l12 qc) qc qc.frames (.ok (recoveryOut ++ []) l12f) := by
    have gen : applyGeneration l12 qc = l12 := by lasimp
    rw [gen]
    exact .cons (by lasimp) ack_zero_frame .nil
  exact .receive (validates := false) (migrate := false) (by lasimp)
    (by lasimp; exact ⟨0, by simp [ActiveLocal, LocalCid, setAt]; rfl⟩) rfl (by lasimp)
    rfl (by lasimp) (by lasimp) (by lasimp) (by lasimp) (by lasimp)
    (by lasimp) rfl (by intro full; lasimp at full) frames (fun h => by cases h)
    (by lasimp)

/-- `lossyRun` to the loss of Initial 0 (step 12), then the late ACK. -/
noncomputable def lateAckRun : Trace where
  steps := 14
  state n := if n ≤ 13 then lossyRun.state n else l13a
  event n := if n ≤ 12 then lossyRun.event n else .packet qc
  output n := if n ≤ 12 then lossyRun.output n else lateOut
  start := lossyRun.start
  valid n lt := by
    by_cases h : n ≤ 12
    · have v := lossyRun.valid n (by show n < 18; omega)
      simp only [h, show n ≤ 13 by omega, show n + 1 ≤ 13 by omega, ↓reduceIte]
      exact v
    · have e : n = 13 := by omega
      subst e
      exact late_recv

/-- RFC 9002 Appendix A.7 and A.10: the late ACK of the lost Initial 0 leaves
the backoff, the timer and the RTT estimate as they were. -/
theorem late_ack_keeps_timer :
    lateAckRun.event 13 = .packet qc ∧ (lateAckRun.state 13).sent .initial 0 = some { rec0 with lost := true } ∧
    (lateAckRun.state 14).ptoCount = (lateAckRun.state 13).ptoCount ∧
    (lateAckRun.state 14).timerSet = (lateAckRun.state 13).timerSet ∧
    (lateAckRun.state 14).rtt = (lateAckRun.state 13).rtt := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · show l12.sent .initial 0 = _
    lasimp
  · show l13a.ptoCount = l12.ptoCount
    lasimp
  · show l13a.timerSet = l12.timerSet
    lasimp
  · show l13a.rtt = l12.rtt
    lasimp

/-- After the late ACK, the verdict duty is due on the lost row: `Due .verdict`
reads a lost row (Decision 13; posted on the board). -/
theorem late_ack_verdict_due :
    Due (lateAckRun.state 14) (.verdict .initial 0) ∧
      ¬ Due (settle (lateAckRun.state 14)) (.verdict .initial 0) := by
  have due : Due l13a (.verdict .initial 0) := by
    refine ⟨by lasimp, { rec0 with lost := true }, by lasimp, by lasimp, by lasimp⟩
  refine ⟨due, fun h => ?_⟩
  obtain ⟨-, lost⟩ := verdict_settle.mp h
  have := lost { rec0 with lost := true } (by show l13a.sent .initial 0 = _; lasimp)
  simp at this

#print axioms settled_rows_unread
#print axioms due_settle
#print axioms recovery_settle
#print axioms flight_settle
#print axioms late_ack_keeps_timer
#print axioms late_ack_verdict_due

end QuicConnSpec.LateAckWitness

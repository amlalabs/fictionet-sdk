import TcpLayer.Lemmas.Emit.Sent.SentClocks

/-! # `Conn::sent` on the stall clock, the R1 mark and the zero-window probe clock

Facts of `output.Conn.sent` alone, with no row invariant and no log:
`sent_stall_cases` (the stall clock `retry_since`, its count, and the wire clock `una_since`),
`sent_advised_cases` (the R1 reported mark), `sent_probe_cases` (the clock of a segment sent again) and
`sent_since_cases`. The first probe of a closed window starts the count, the mark and the clock again;
with a segment waiting after the send no such probe went, so the kept halves ask for that, and that nothing
was put off between two probes (`apart`). The row emit
proofs on both sides of the emit assembly use them (`TcpLayerTopEmitRetransSync` before it,
`TcpLayerTopRowEmitRecords*` after it). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopEmitSentClocks
open TcpLayerTopTimersTickRow (SegmentWaits)

set_option autoImplicit false

namespace TcpLayerTopRowEmitRecords

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- **`Conn::sent` on the clock of a segment sent again and the answered mark**: the clock is started
only where none runs, and a send never sets the mark. -/
theorem sent_probe_cases (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent)
    (apart : old.incarnation.retrans.probe_ms ≠ 0#u64 → old.incarnation.retrans.first_handoff = .None) (waits : SegmentWaits sent) :
    (sent.incarnation.retrans.probe_since = old.incarnation.retrans.probe_since ∨
      TcpEffect.NoResendClock old ∧ sent.incarnation.retrans.probe_since = now) ∧
    (sent.incarnation.probe_answered = .Yes → old.incarnation.probe_answered = .Yes) := by
  obtain ⟨end1, mid, clocks⟩ := sent_clocks run
  refine ⟨?_, clocks.answered⟩
  rcases clocks.tail with same | ⟨atUna, _, _, probed⟩
  · rw [same]; exact clocks.probe_since
  · exact absurd waits (clocks.probe_rests apart atUna probed)

/-- **`Conn::sent` on the R1 reported mark**: a send that starts a stall from nothing
outstanding with no deferred first handoff and the timer stopped or held clears it; a send with
data outstanding before it, or with a deferred first handoff, keeps it while a segment waits. -/
theorem sent_advised_cases (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent)
    (apart : old.incarnation.retrans.probe_ms ≠ 0#u64 → old.incarnation.retrans.first_handoff = .None) :
    ((old.incarnation.retrans.first_handoff = .None ∧
        (old.incarnation.timers.retransmit = seq.FAR ∨
          old.incarnation.ecn.timer_hold = true) ∧
        old.incarnation.send.max = old.incarnation.send.una ∧
        (0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)) →
      sent.incarnation.retrans.r1_advised = false) ∧
    (SegmentWaits sent → (old.incarnation.send.max ≠ old.incarnation.send.una ∨
        old.incarnation.retrans.first_handoff = .Deferred) →
      sent.incarnation.retrans.r1_advised = old.incarnation.retrans.r1_advised) := by
  obtain ⟨end1, mid, clocks⟩ := sent_clocks run
  have mark := congrArg (·.2.2) clocks.retry
  refine ⟨fun ⟨first, timer, idle, occupies⟩ => ?_, fun waits running => ?_⟩
  · rw [ite_eq_left ⟨⟨clocks.end_ne.mpr occupies, .inr idle⟩, first, timer, idle⟩] at mark
    exact (clocks.count_kept apart).elim (·.2.trans mark) (·.2.2)
  · rw [ite_eq_right] at mark
    · exact ((clocks.count_kept apart).resolve_right (·.1 waits)).2.trans mark
    · rintro ⟨_, first, _, idle⟩
      exact running.elim (· idle) fun put => nomatch first.symm.trans put

/-- **`Conn::sent` on the stall clock and its count**. A send that occupies
sequence space with nothing outstanding before it, no deferred first handoff, and the
retransmission timer stopped (`seq.FAR`) or the ECN hold on restarts the stall at `now` with no
expiries counted; a send with data outstanding before it, or with a deferred first handoff,
keeps the stall clock, and the count while a segment waits. -/
theorem sent_stall_cases (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent)
    (apart : old.incarnation.retrans.probe_ms ≠ 0#u64 → old.incarnation.retrans.first_handoff = .None) :
    ((old.incarnation.retrans.first_handoff = .None ∧
        (old.incarnation.timers.retransmit = seq.FAR ∨
          old.incarnation.ecn.timer_hold = true) ∧
        old.incarnation.send.max = old.incarnation.send.una ∧
        (0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)) →
      sent.incarnation.retrans.retry_since = now ∧
        sent.incarnation.retrans.retransmissions = 0#u8 ∧
        (old.incarnation.send.max.val < built.plan.seq.val + built.plan.text.val +
          (if ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8 then 1 else 0) +
          (if ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8 then 1 else 0) →
          sent.incarnation.retrans.una_since = now)) ∧
    ((old.incarnation.send.max ≠ old.incarnation.send.una ∨
        old.incarnation.retrans.first_handoff = .Deferred) →
      sent.incarnation.retrans.retry_since = old.incarnation.retrans.retry_since ∧
        (SegmentWaits sent →
          sent.incarnation.retrans.retransmissions = old.incarnation.retrans.retransmissions)) := by
  obtain ⟨end1, mid, clocks⟩ := sent_clocks run
  have since := clocks.starts_kept.1.trans (congrArg (·.1) clocks.retry)
  have count := congrArg (·.2.1) clocks.retry
  constructor
  · rintro ⟨first, timer, idle, occupies⟩
    have arms : TcpEffect.SentArms old old built.plan end1 := ⟨clocks.end_ne.mpr occupies, .inr idle⟩
    rw [ite_eq_left ⟨arms, first, timer, idle⟩] at since count
    refine ⟨since, (clocks.count_kept apart).elim (·.1.trans count) (·.2.1), fun grows => ?_⟩
    rw [← clocks.end_val] at grows
    exact clocks.starts_kept.2.trans (clocks.una_since.trans (ite_eq_left ⟨arms, idle, grows⟩))
  · intro running
    rw [ite_eq_right] at since count
    · exact ⟨since, fun waits => ((clocks.count_kept apart).resolve_right (·.1 waits)).1.trans count⟩
    all_goals
      rintro ⟨_, first, _, idle⟩
      exact running.elim (· idle) fun put => nomatch first.symm.trans put

/-- The ordinary retry origin is preserved outside a fresh retry arm. -/
theorem sent_since_cases (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent)
    (apart : old.incarnation.retrans.probe_ms ≠ 0#u64 → old.incarnation.retrans.first_handoff = .None) :
    sent.incarnation.retrans.retry_since = old.incarnation.retrans.retry_since ∨
      (old.incarnation.retrans.first_handoff = .None ∧
        (old.incarnation.timers.retransmit = seq.FAR ∨
          old.incarnation.send.max = old.incarnation.send.una)) := by
  obtain ⟨_, keep⟩ := sent_stall_cases iR iM eR eM now old sent built run apart
  by_cases hm : old.incarnation.send.max = old.incarnation.send.una
  · cases hfh : old.incarnation.retrans.first_handoff
    · exact Or.inr ⟨rfl, Or.inr hm⟩
    · exact Or.inl (keep (Or.inr hfh)).1
  · exact Or.inl (keep (Or.inl hm)).1

end TcpLayerTopRowEmitRecords

import TcpLayer.Effect.Output.PlanAsk
import TcpLayer.Inv.TopInv.RowDefs.WindowProbeSync
import TcpLayer.Inv.TopInv.RowDefs.WindowWaits
import TcpLayer.Lemmas.Late.RtoCap

/-! # The timers of a probe that R2 stops

R2 stops a probe that the row owes, or that the layer below put off (`ProbeStopped`). The timer that ran out for the
probe runs again (`ProbesTimed.stopped_again`): the persist timer once a probe went, and the retransmission timer before
(RFC 9293 sections 3.8.3 (c) and 3.8.6.1). The pull that finds the probe stopped clears what the row owes, and stops a
persist timer that has run out; what waits then keeps its clause (`WindowWaits.stopped`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopInv

variable {Bf Rn M : Type} {row : conn.Conn Bf Rn} {a : Agreed} {log : List (Entry M)} {clock persist wake : U64}

/-- A timer that starts again for one timeout runs out within the longest timeout. -/
theorem AgainBy.le_clock {again : U64} {clock : Nat} (by_ : AgainBy a log again)
    (by_clock : ∀ e ∈ log, e.time ≤ clock) : again.val ≤ clock + 60000 := by
  obtain ⟨n, t, -, timeout, ends⟩ := by_
  have came : t ≤ clock := timeout.expired.elim (by_clock _ <| List.mem_of_getElem? ·) (by_clock _ <| List.mem_of_getElem? ·)
  have cap := (TcpLayerRtoWhole.wholeRto_le_cap (p := tcpEndpointConfig.rto) (cap := 60000) rfl (by decide)
    (by decide) a (log.take (n + 1))).2
  exact_mod_cast ends.trans (add_le_add (Nat.cast_le.mpr came) cap)

/-- The timer of a stopped probe ran out before, and does so again within the timeout after that. -/
theorem ProbesTimed.stopped_again (timed : ProbesTimed row a log) (asks : Asks row) (stall : ProbeStall row a log)
    (stopped : ProbeStopped row clock) (probing : TcpEffect.probing row = true) :
    (row.retrans.probe_ms ≠ 0#u64 ∧ AgainBy a log row.timers.persist) ∨
      (CountsPutOff row ∧ AgainBy a log row.timers.retransmit) := by
  obtain ⟨owed, -, started, -, -, enough⟩ := stopped
  obtain ⟨closed, -, acked, -⟩ := TcpEffect.probing_iff.mp probing
  have synced : row.incarnation.send.una ≠ row.incarnation.send.iss := fun same => acked.ne (congrArg UScalar.val same).symm
  have begun : row.retrans.probe_since ≠ seq.FAR := by simpa [synced, closed] using started
  by_cases unprobed : row.retrans.probe_ms = 0#u64
  · have put : row.retrans.first_handoff = .Deferred := by
      cases put : row.retrans.first_handoff with
      | Deferred => rfl
      | None =>
        have none_ := stall.first.symm.trans (stall.unprobed put unprobed)
        rw [ite_eq_right begun] at none_
        cases none_
    have counts : CountsPutOff row := ⟨put, begun, Nat.zero_lt_of_lt enough⟩
    exact .inr ⟨counts, (timed.put_off counts).2⟩
  · exact .inl ⟨unprobed, timed.again unprobed
      (owed.resolve_right fun put => nomatch (asks.handoff unprobed).symm.trans put)⟩

/-- A probe that is due goes after the window closed. -/
theorem ProbesTimed.closed_before (timed : ProbesTimed row a log) (probing : TcpEffect.probing row = true)
    (due : TcpEffect.askDue row = true) (some_ : 0 < (TcpEffect.rtoMs row).val) :
    row.retrans.una_since.val < row.now.val := by
  by_cases unprobed : row.retrans.probe_ms = 0#u64
  · have first := timed.first unprobed
    cases went : probesSince a log with
    | cons last earlier => exact (first.restarted last (by rw [went]; rfl)).2.2
    | nil =>
      rw [went] at first
      rcases first.over with over | unowed | ⟨none_, -⟩
      · change _ ≤ 2 * (row.now.val - row.retrans.una_since.val) at over
        omega
      · unfold TcpEffect.askDue at due
        rw [ite_eq_left probing, show row.incarnation.retrans.probe_owed = .No from unowed] at due
        simp only [Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at due
        have come := due.1
        rw [TcpEffect.probeAt_of_unprobed unprobed, Library.u64_saturating_add_val, seq.FAR_val_max] at come
        change min _ (row.retrans.una_since.val + _) ≤ _ ∧ min _ (row.retrans.una_since.val + _) < _ at come
        omega
      · exact absurd rfl none_
  · obtain ⟨_, _, -, waits⟩ := timed.next unprobed
    exact waits.later

/-- A pull that finds the probe stopped keeps the clause: a persist timer that it stops had run out for the first probe. -/
theorem ProbesTimed.stopped (timed : ProbesTimed row a log) (stopped : ProbeStopped row row.now)
    (timer : persist = row.timers.persist ∨ (persist = seq.FAR ∧ row.retrans.probe_ms = 0#u64)) :
    ProbesTimed { row with owes := false, incarnation.timers := { row.timers with persist := persist, wake := wake } } a log := by
  have due (at_ : Nat) : ClosedDue
      { row with owes := false, incarnation.timers := { row.timers with persist := persist, wake := wake } } at_ :=
    .inr (.inr (.inr ⟨stopped.1, stopped.2.frame rfl rfl rfl rfl⟩))
  rcases timer with rfl | ⟨rfl, unprobed⟩
  · exact
      { first := fun ms => { timed.first ms with due := due _ }
        next := fun ms =>
          have ⟨last, earlier, went, waits⟩ := timed.next ms
          ⟨last, earlier, went, { waits with due := due _ }⟩
        again := timed.again
        put_off := timed.put_off }
  · exact
      { first := fun ms => { timed.first ms with due := due _, timer := fun _ => .inr (.inl rfl) }
        next := absurd unprobed
        again := absurd unprobed
        put_off := timed.put_off }

/-- A pull that finds the probe stopped keeps the clause on what waits for the window. -/
theorem WindowWaits.stopped (kept : WindowWaits row a log) (shut : Shut a log) (stopped : ProbeStopped row row.now)
    (timer : persist = row.timers.persist ∨ (persist = seq.FAR ∧ row.retrans.probe_ms = 0#u64))
    (opened : row.state ≠ .SynSent) :
    WindowWaits { row with owes := false, incarnation.timers := { row.timers with persist := persist, wake := wake } } a log where
  since := kept.since
  counted := kept.counted
  closed open_ waits := (kept.closed open_ waits).stopped stopped timer
  asked := kept.asked
  calm open_ rested none_ :=
    have calm := kept.calm open_ rested none_
    ⟨timer.elim (·.trans calm.persist) (·.1), calm.owed, calm.ms, calm.uncounted⟩
  text _ _ _ stood _ := Bool.noConfusion (shut.1.symm.trans stood.now.2.2)
  retried := kept.retried
  put_off _ waits := Bool.noConfusion (shut.1.symm.trans waits.2.2)
  timed _ rested := Bool.noConfusion (shut.1.symm.trans rested.2)
  opening opens := absurd opens opened

end TcpLayerTopInv

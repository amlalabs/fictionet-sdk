import StackProofs.Top.Accept.WakesForDeadlines

/-! # `WakesFor.later` of the whole-stack statement: after a poll that left nothing, the wake is in a later millisecond

`WakesFor.later` (as the text was corrected for the clock's last millisecond): when the last poll settled at
`polled`, the wake is
asked in that millisecond, and that is not the last millisecond of the clock, the answer is in a
later one.

NOT A PROVED CLAUSE. The two theorems here give the field `later` as the text types it, for
`poll_at` and `poll_delay` from a state that stands, from one fact that is not proved:
`ProgramOf.settled` (in the map): while the ledger says the last poll settled, the wake the stack
selects is past the stack's clock. It is not proved kept over any call, and it is false of the code
after a poll that stops with an IP message it could send still queued. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {last wake : U64} {asked : time.Instant} {due : Option time.Instant} {delay : Option time.Duration}

/-- An answer read from a wake past the stack's clock, asked in the clock's millisecond and not in
the last one of the clock, is in a later millisecond. -/
theorem later_of_wake (read : PublicWakeAnswer last asked wake due delay)
    (past : last.val < wake.val)
    (room : msOf (readMicros last asked) < msOf (2 ^ 63 - 1))
    (same : msOf (readMicros last asked) = last.val) :
    ∀ at_, due.map (·.micros.val) = some at_ → msOf (readMicros last asked) < msOf at_ := by
  intro at_ is
  have big : (9223372036854775 : Nat) ≤ U64.max - 1 := by scalar_tac
  cases read with
  | never _ => cases is
  | @dueNow a _ notMax due at_eq _ =>
    unfold instantMicros at due
    rw [max_instant_micros_val] at due
    unfold msOf at same room
    omega
  | @future a _ notMax later at_eq _ =>
    have answer : a.micros.val = at_ := Option.some.inj is
    unfold instantMicros at at_eq
    rw [max_instant_micros_val] at at_eq
    unfold msOf at same room ⊢
    omega

variable {p : PublicProfile} {before : p.State}

/-- The field `later` for `poll_at`, from `ProgramOf.settled`. -/
theorem wakeAt_later {o : Offsets} {s : Settings} {n : Nat} {g : Program} {r : Records}
    (stands : StandsAt o s n before g r)
    {asked : time.Instant} {due : Option time.Instant} {next : p.Iface}
    (ran : iface.InterfaceOf.poll_at p.link.mem p.ip.mem p.tcp p.udp before.ifaceState asked before.sockets = ok (due, next))
    {step : Step} (shown : StepOf (PublicCall.pollAt (p := p) (before := before) asked due next ran) step) :
    ∀ polled, g.settledAt = some polled → msOf polled = msOf (countsFrom step.now asked.micros.val) →
      msOf (countsFrom step.now asked.micros.val) < msOf (2 ^ 63 - 1) →
      ∀ at_, due.map (·.micros.val) = some at_ → msOf (countsFrom step.now asked.micros.val) < msOf at_ := by
  obtain ⟨m, reached, -, program, table⟩ := stands
  obtain ⟨wake, selected, reads, -⟩ := reached.wake_in_time table
  obtain ⟨due', _, atRun, -, read⟩ := (reads asked).reads
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans atRun)
  intro polled set same room
  obtain ⟨rfl, past⟩ := program.settled polled set
  have clock : step.now = before.ifaceState.now.micros.val := shown.clock_after
  have ms := last_now_eq_msOf reached.lower.maxTime reached.lower.timeRead
  rw [clock, countsFrom_eq_readMicros asked reached.lower.maxTime reached.lower.timeRead] at same room ⊢
  exact later_of_wake read (past wake selected) room (same.symm.trans ms.symm)

/-- The field `later` for `poll_delay`, from `ProgramOf.settled`. -/
theorem wakeIn_later {o : Offsets} {s : Settings} {n : Nat} {g : Program} {r : Records}
    (stands : StandsAt o s n before g r)
    {asked : time.Instant} {wait : Option time.Duration} {next : p.Iface}
    (ran : iface.InterfaceOf.poll_delay p.link.mem p.ip.mem p.tcp p.udp before.ifaceState asked before.sockets = ok (wait, next))
    {step : Step} (shown : StepOf (PublicCall.pollDelay (p := p) (before := before) asked wait next ran) step) :
    ∀ polled, g.settledAt = some polled → msOf polled = msOf (countsFrom step.now asked.micros.val) →
      msOf (countsFrom step.now asked.micros.val) < msOf (2 ^ 63 - 1) →
      ∀ at_, (wait.map fun d => countsFrom step.now asked.micros.val + (d.micros.val : Int)) = some at_ →
        msOf (countsFrom step.now asked.micros.val) < msOf at_ := by
  obtain ⟨m, reached, -, program, table⟩ := stands
  obtain ⟨wake, selected, reads, -⟩ := reached.wake_in_time table
  obtain ⟨due, wait', -, delayRun, read⟩ := (reads asked).reads
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans delayRun)
  intro polled set same room
  obtain ⟨rfl, past⟩ := program.settled polled set
  have clock : step.now = before.ifaceState.now.micros.val := shown.clock_after
  have ms := last_now_eq_msOf reached.lower.maxTime reached.lower.timeRead
  rw [clock, countsFrom_eq_readMicros asked reached.lower.maxTime reached.lower.timeRead] at same room ⊢
  rw [delay_from read]
  exact later_of_wake read (past wake selected) room (same.symm.trans ms.symm)

end StackAcceptJoin

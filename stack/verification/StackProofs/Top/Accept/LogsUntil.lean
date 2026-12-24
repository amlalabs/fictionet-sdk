import StackProofs.Acceptance.NotAlone

/-! # No event on record is later than the clock

`LogsUntil o s g r`: no event of Link's and of IP's record is later than the clock the program knows, no
event of TCP's record is later than the time TCP has (`g.tcpNow`), and that time is not later than the clock.
It holds of the first ledger and the empty records (`start`), and every call keeps it (`step`), by what
`CallShows` asks of the call.

Nothing here is a clause of the whole-stack statement, and nothing here reads the native code. -/

open Aeneas Aeneas.Std
open Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept

/-- Of rules, a log and what a call adds to it on the clock: nothing is later than `now` after it. -/
theorem OnClock.latest_le {E B U W D : Type} {rules : Rfc E B U W D} {log more : List E} {t now : Nat}
    (onClock : OnClock rules log more t) (before : rules.latest log ≤ now) (le : t ≤ now) :
    rules.latest (log ++ more) ≤ now := by
  rw [latest_append]
  have last := latest_le_at onClock.at
  omega

structure LogsUntil (o : Offsets) (s : Settings) (g : Program) (r : Records) : Prop where
  link : (linkRules s).latest r.linkLog ≤ msOf g.now
  ip : (ipRules s).latest r.ipLog ≤ msOf g.now
  tcp : (tcpRules o s).latest r.tcpLog ≤ g.tcpNow
  tcpNow : g.tcpNow ≤ msOf g.now

/-- The first ledger and the empty records. -/
theorem LogsUntil.start (o : Offsets) (s : Settings) :
    LogsUntil o s { limit := s.receiveLimit, now := s.started } {} :=
  ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

/-- Every call keeps it. -/
theorem LogsUntil.step {o : Offsets} {s : Settings} {g : Program} {r more : Records} {step : Step} {tcpNow : Nat}
    (before : LogsUntil o s g r) (shown : CallShows o s g r more step tcpNow) (told : Program) :
    LogsUntil o s (told.after o s step (r.and more) more tcpNow) (r.and more) := by
  have now := msOf_mono shown.clock.after
  have clock : tcpNow = if polls step.call then msOf step.now else g.tcpNow := shown.tcpClock
  have later := before.tcpNow
  have bounds : g.tcpNow ≤ tcpNow ∧ tcpNow ≤ msOf step.now := by rw [clock]; split <;> omega
  exact
    { link := shown.link.1.latest_le (before.link.trans now) (Nat.le_refl _)
      ip := shown.ip.1.latest_le (before.ip.trans now) (Nat.le_refl _)
      tcp := shown.tcp.latest_le (before.tcp.trans bounds.1) clock.ge
      tcpNow := bounds.2 }

#print axioms LogsUntil.start
#print axioms LogsUntil.step

end StackAccept

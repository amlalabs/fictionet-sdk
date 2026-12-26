import StackProofs.Acceptance.Tells

/-! # The dials of a ledger after a call

A call leaves the dials that it does not end, and a `connect` adds one (`Tells.dials`), for which no answer is known
(`Tells.answered`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

/-- **A dial after a call** is one the ledger had, or the one the call made: then it has the time of the call, the
record has its active OPEN, and no frame came or went since. No call tells of a frame. -/
theorem Tells.dials {o : Offsets} {s : Settings} {r more : Records} {g told : Program} {step : Step}
    (tells : Tells o s r more g told step) : told.got = g.got ∧ told.sent = g.sent ∧
      told.under = g.under ∧ ∀ d ∈ told.dials, d ∈ g.dials ∨
      (d.got = g.got.length ∧ d.sent = g.sent.length ∧ d.now = step.now ∧ ∃ row,
        .opened (.OpenActive row d.source d.port d.remote.address d.remote.port) d.nm ∈ userCalls more.tcpEvents) := by
  obtain ⟨tt, tu, ti⟩ := tells
  generalize step.call = call at tt tu ti
  cases call <;> try exact (ti rfl) ▸ ⟨rfl, rfl, rfl, fun _ => .inl⟩
  case tcpAccept listener answer kept =>
    rcases answer with (_ | _) | _ <;> grind [TellsTcp, NextRow, Relisted, OpensOnce, Program.opened]
  case tcpClose h answer => cases answer <;> grind [TellsTcp, Program.ending]
  all_goals
    rename_i answer
    rcases answer with answer | answer
    all_goals
      simp only [TellsTcp, TellsUdp] at tt tu
      grind [Program.opened, Program.withoutTcp, Program.withoutUdp, Program.ending, OpensOnce]

/-- No call tells of the setter. -/
theorem Tells.moved {o : Offsets} {s : Settings} {r more : Records} {g told : Program} {step : Step}
    (tells : Tells o s r more g told step) : told.moved = g.moved := by
  obtain ⟨tt, tu, ti⟩ := tells
  generalize step.call = call at tt tu ti
  cases call <;> try exact (ti rfl) ▸ rfl
  case tcpAccept listener answer kept =>
    rcases answer with (_ | _) | _ <;> grind [TellsTcp, NextRow, Relisted, OpensOnce, Program.opened]
  case tcpClose h answer => cases answer <;> grind [TellsTcp, Program.ending]
  all_goals
    rename_i answer
    rcases answer with answer | answer
    all_goals
      simp only [TellsTcp, TellsUdp] at tt tu
      grind [Program.opened, Program.withoutTcp, Program.withoutUdp, Program.ending, OpensOnce]

/-- A call that takes the answer of one handle away leaves those of the others. -/
private theorem answered_elsewhere {g told : Program} {h k : sockets.TcpHandle} {window : Nat}
    (gone : told.answered = put g.answered h none) (answered : told.answered k = some window) :
    k ≠ h ∧ g.answered k = some window := by
  rw [gone] at answered
  grind [put]

/-- **An answer that the program knows of** after a call it knew before. -/
theorem Tells.answered {o : Offsets} {s : Settings} {r more : Records} {g told : Program} {step : Step}
    (tells : Tells o s r more g told step) {d : Dial} (dialled : d ∈ told.dials) {window : Nat}
    (answered : told.answered d.handle = some window) : d ∈ g.dials ∧ g.answered d.handle = some window := by
  obtain ⟨tt, tu, ti⟩ := tells
  generalize step.call = call at tt tu ti
  cases call <;> try exact (ti rfl) ▸ ⟨dialled, answered⟩
  case tcpAccept listener answer kept =>
    rcases answer with (_ | _) | _ <;>
      grind [TellsTcp, NextRow, Relisted, OpensOnce, Program.opened, → answered_elsewhere]
  case tcpClose h answer => cases answer <;> grind [TellsTcp, Program.ending]
  all_goals
    rename_i answer
    rcases answer with answer | answer
    all_goals
      simp only [TellsTcp, TellsUdp] at tt tu
      grind [Program.opened, Program.withoutTcp, Program.withoutUdp, Program.ending, OpensOnce, → answered_elsewhere]

end StackAccept

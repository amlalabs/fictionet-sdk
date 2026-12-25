import StackProofs.Acceptance.Tells

/-! # The dials of a ledger after a call

A call leaves the dials that it does not end, and a `connect` adds one (`Tells.dials`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

/-- **A dial after a call** is one the ledger had, or the one the call made: then the record has its active OPEN, and no
frame came or went since. No call tells of a frame. -/
theorem Tells.dials {o : Offsets} {s : Settings} {r more : Records} {g told : Program} {step : Step}
    (tells : Tells o s r more g told step) : told.got = g.got ∧ told.sent = g.sent ∧
      told.under = g.under ∧ ∀ d ∈ told.dials, d ∈ g.dials ∨
      (d.got = g.got.length ∧ d.sent = g.sent.length ∧ ∃ row,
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

#print axioms Tells.dials

end StackAccept

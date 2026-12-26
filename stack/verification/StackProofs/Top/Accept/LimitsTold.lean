import StackProofs.Acceptance.Tells

/-! # The time limit of a dial in the ledger after a call

A call leaves it, or gives the socket other options, or made the dial (`Tells.timeouts`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

theorem Tells.timeouts {o : Offsets} {s : Settings} {r more : Records} {g told : Program} {step : Step}
    (tells : Tells o s r more g told step) (named : ∀ d ∈ g.dials, g.nm d.handle = some d.nm) {d : Dial}
    (dialled : d ∈ told.dials) :
    (d ∈ g.dials ∧ told.timeout d.handle = g.timeout d.handle ∧ told.options d.handle = g.options d.handle) ∨
    (d ∈ g.dials ∧ (Over o s r d.nm → told.timeout d.handle = g.timeout d.handle) ∧
      (¬ Over o s r d.nm → told.timeout d.handle = (told.options d.handle).timeout)) ∨
    (told.timeout d.handle = (told.options d.handle).timeout ∧ ∃ row,
      .opened (.OpenActive row d.source d.port d.remote.address d.remote.port) d.nm ∈ userCalls more.tcpEvents) := by
  obtain ⟨tt, tu, ti⟩ := tells
  generalize step.call = call at tt tu ti
  cases call <;> try exact (ti rfl) ▸ .inl ⟨dialled, rfl, rfl⟩
  case tcpAccept listener answer kept =>
    rcases answer with (_ | _) | _ <;> grind [TellsTcp, NextRow, Relisted, OpensOnce, Program.opened, put]
  case tcpClose h answer => cases answer <;> grind [TellsTcp, Program.ending]
  case tcpOptions h asked answer =>
    cases answer with
    | Err => exact tt.2.1 ▸ .inl ⟨dialled, rfl, rfl⟩
    | Ok =>
      obtain ⟨-, rfl, -⟩ := tt
      have has := named d dialled
      by_cases same : d.handle = h
      · subst same
        refine .inr (.inl ⟨dialled, fun over => ?_, fun live => ?_⟩) <;> simp [put, has, *]
      · exact .inl ⟨dialled, by simp [put, same], by simp [put, same]⟩
  all_goals
    rename_i answer
    rcases answer with answer | answer
    all_goals
      simp only [TellsTcp, TellsUdp] at tt tu
      grind [Program.opened, Program.withoutTcp, Program.withoutUdp, Program.ending, OpensOnce, put]

#print axioms Tells.timeouts

end StackAccept

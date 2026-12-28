import StackProofs.Acceptance.Tells

/-! # The time limit of a dial in the ledger after a call

A call leaves it, or gives the socket other options, or made the dial (`Tells.timeouts`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

section Kept

variable {g : Program} {d : Dial} {h : sockets.TcpHandle}

open Classical in
/-- A dial that is still in the ledger when those of `h` went is on another socket. -/
private theorem apart (named : ∀ d ∈ g.dials, g.nm d.handle = some d.nm)
    (kept : d ∈ g.dials.filter fun d => g.nm h ≠ some d.nm) : d ∈ g.dials ∧ d.handle ≠ h := by
  obtain ⟨old, other⟩ := List.mem_filter.mp kept
  exact ⟨old, fun same => (of_decide_eq_true other) (same ▸ named d old)⟩

private theorem opened_kept (named : ∀ d ∈ g.dials, g.nm d.handle = some d.nm) {nm : _} {at_ : _}
    (kept : d ∈ (g.opened h nm at_).dials) : d ∈ g.dials ∧
      (g.opened h nm at_).timeout d.handle = g.timeout d.handle ∧ (g.opened h nm at_).options d.handle = g.options d.handle :=
  let ⟨old, other⟩ := apart (h := h) named kept
  ⟨old, by simp [Program.opened, put, other], rfl⟩

private theorem withoutTcp_kept (named : ∀ d ∈ g.dials, g.nm d.handle = some d.nm)
    (kept : d ∈ (g.withoutTcp h).dials) : d ∈ g.dials ∧
      (g.withoutTcp h).timeout d.handle = g.timeout d.handle ∧ (g.withoutTcp h).options d.handle = g.options d.handle :=
  let ⟨old, other⟩ := apart (h := h) named kept
  ⟨old, rfl, by simp [Program.withoutTcp, put, other]⟩

private theorem ending_kept (named : ∀ d ∈ g.dials, g.nm d.handle = some d.nm) {how : Option Ending}
    (kept : d ∈ (g.ending h how).dials) : d ∈ g.dials ∧
      (g.ending h how).timeout d.handle = g.timeout d.handle ∧ (g.ending h how).options d.handle = g.options d.handle :=
  ⟨(apart named kept).1, rfl, rfl⟩

end Kept

theorem Tells.timeouts {o : Offsets} {s : Settings} {r more : Records} {g told : Program} {step : Step}
    (tells : Tells o s r more g told step) (named : ∀ d ∈ g.dials, g.nm d.handle = some d.nm) {d : Dial}
    (dialled : d ∈ told.dials) :
    (d ∈ g.dials ∧ told.timeout d.handle = g.timeout d.handle ∧ told.options d.handle = g.options d.handle) ∨
    (d ∈ g.dials ∧ (Over o s r d.nm → told.timeout d.handle = g.timeout d.handle) ∧
      (¬ Over o s r d.nm → told.timeout d.handle = (told.options d.handle).timeout)) ∨
    (told.timeout d.handle = (told.options d.handle).timeout ∧ ∃ row,
      .opened (.OpenActive row d.source d.port d.remote.address d.remote.port) d.nm ∈ userCalls more.tcpEvents) := by
  have relisted {row : sockets.TcpHandle} {listener : sockets.listener.Listening}
      (made : Relisted (userCalls more.tcpEvents) g told r row listener) :
      d ∈ g.dials ∧ told.timeout d.handle = g.timeout d.handle ∧ told.options d.handle = g.options d.handle := by
    obtain ⟨_, _, -, -, rfl, -⟩ := made
    exact opened_kept named dialled
  have next {listener kept : sockets.listener.Listening}
      (next : NextRow (userCalls more.tcpEvents) g told s r listener kept) :
      d ∈ g.dials ∧ told.timeout d.handle = g.timeout d.handle ∧ told.options d.handle = g.options d.handle := by
    obtain ⟨-, -, rfl, -⟩ | ⟨_, -, -, -, _, _, -, -, rfl, -⟩ := next
    · exact ⟨dialled, rfl, rfl⟩
    · obtain ⟨old, other⟩ := apart named dialled
      exact ⟨old, by simp [Program.opened, put, other], by simp [Program.opened, put, other]⟩
  obtain ⟨tt, tu, ti⟩ := tells
  generalize step.call = call at tt tu ti
  cases call <;> try exact (ti rfl) ▸ .inl ⟨dialled, rfl, rfl⟩
  case tcpAccept listener answer kept =>
    obtain (_ | _) | _ := answer
    · obtain ⟨-, -, tt⟩ := tt
      split at tt
      · exact .inl (next tt)
      · obtain ⟨-, ⟨-, rfl, -⟩ | made⟩ := tt
        · exact .inl ⟨dialled, rfl, rfl⟩
        · exact .inl (relisted made)
    · exact .inl (next tt.2.2.2.1)
    · exact tt.2.1 ▸ .inl ⟨dialled, rfl, rfl⟩
  case tcpConnect h remote from_ answer =>
    cases answer with
    | Err => exact tt.2.1 ▸ .inl ⟨dialled, rfl, rfl⟩
    | Ok =>
      obtain ⟨-, _, _, _, _, ⟨_, _, made, -⟩, -, -, ⟨row, rfl⟩, rfl, -⟩ := tt
      rcases List.mem_append.mp dialled with old | new
      · exact .inl (opened_kept named old)
      · obtain rfl := List.mem_singleton.mp new
        exact .inr (.inr ⟨by simp [Program.opened, put], row, made ▸ by simp⟩)
  case tcpOptions h asked answer =>
    cases answer with
    | Err => exact tt.2.1 ▸ .inl ⟨dialled, rfl, rfl⟩
    | Ok =>
      obtain ⟨-, rfl, -⟩ := tt
      have has := named d dialled
      by_cases same : d.handle = h
      · subst same
        refine .inr (.inl ⟨dialled, fun over => ?_, fun live => ?_⟩) <;> simp [put, *]
      · exact .inl ⟨dialled, by simp [put, same], by simp [put, same]⟩
  all_goals
    rename_i answer
    cases answer
    all_goals
      simp only [TellsTcp, TellsUdp] at tt tu
      casesm* _ ∧ _, ∃ _, _, _ ∨ _
      all_goals
        subst told
        first
          | exact .inl ⟨dialled, rfl, rfl⟩
          | exact .inl (ending_kept named dialled)
          | exact .inl (withoutTcp_kept named dialled)
          | exact .inl (opened_kept named dialled)

#print axioms Tells.timeouts

end StackAccept

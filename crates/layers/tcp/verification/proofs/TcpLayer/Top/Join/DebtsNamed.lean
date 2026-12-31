import RfcFormTcpCalls.ResolutionAllowed
import TcpLayer.Lemmas.Frame.ToListen

/-! # Every debt of the log is that of a connection of the log

A reset still held by a row (`OwedState.aborts`) and a report still to pull (`pendingReports`) or pulled
name a connection of the log: the event that made the debt is an event of the connection. The reports of a
failed lookup are of connections that waited for it (`ResolutionTrace`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {Message : Type}

private theorem named_cons {e : CallsEv Message} {rest : List (CallsEv Message)} {nm : Nat} :
    nm ∈ names (toHostLog (e :: rest)) ↔ nm ∈ names (toHostLog [e]) ∨ nm ∈ names (toHostLog rest) := by
  rw [← List.singleton_append, toHostLog_append]
  exact TcpLayerTopFrameToListen.mem_names_append

/-! ## Resets -/

/-- Taking a reset out leaves only what was there. -/
theorem mem_of_erased {nm : Nat} {p : Nat × QueuedReply} {held : List (Nat × QueuedReply)}
    (member : p ∈ eraseFirstAbort nm held) : p ∈ held := by
  induction held with
  | nil => cases member
  | cons first rest ih =>
    unfold eraseFirstAbort at member
    split at member
    · exact List.mem_cons_of_mem _ member
    · exact (List.mem_cons.mp member).elim (· ▸ List.mem_cons_self) fun late => List.mem_cons_of_mem _ (ih late)

private theorem aborts_step {before after : OwedState} {e : CallsEv Message} (step : HostCalls.owedStep before e = some after)
    {p : Nat × QueuedReply} (member : p ∈ after.aborts) : p ∈ before.aborts ∨ p.1 ∈ names (toHostLog [e]) := by
  cases e <;> simp only [HostCalls.owedStep] at step <;> (repeat' split at step) <;> cases step <;>
    first
    | exact .inl member
    | exact .inl (mem_of_erased member)
    | (rcases List.mem_append.mp member with old | new
       · exact .inl old
       · obtain rfl := List.mem_singleton.mp new
         exact .inr (by simp [toHostLog, names]))

private theorem aborts_from {log : List (CallsEv Message)} : ∀ {before after : OwedState},
    owedFrom before log = some after → ∀ {p : Nat × QueuedReply}, p ∈ after.aborts →
      p ∈ before.aborts ∨ p.1 ∈ names (toHostLog log) := by
  induction log with
  | nil => intro _ _ run _ member; cases run; exact .inl member
  | cons e rest ih =>
    intro before after run p member
    unfold owedFrom at run
    split at run
    · rename_i mid step
      rcases ih run member with early | late
      · exact (aborts_step step early).imp id fun here => named_cons.mpr (.inl here)
      · exact .inr (named_cons.mpr (.inr late))
    · cases run

/-- A reset a row still holds is that of a connection of the log. -/
theorem abort_named {log : List (CallsEv Message)} {state : OwedState} (read : owedState log = some state)
    {nm : Nat} {entry : QueuedReply} (held : (nm, entry) ∈ state.aborts) : nm ∈ names (toHostLog log) :=
  (aborts_from read held).resolve_left nofun

/-! ## Reports -/

private theorem mem_upserted {pending : List (Nat × Report)} {nm : Nat} {r : Report} {p : Nat × Report}
    (member : p ∈ upsertReport pending nm r) : p.1 = nm ∨ p ∈ pending := by
  have walk : ∀ list, p ∈ (upsertReport.go nm r list).2 → p.1 = nm ∨ p ∈ list := by
    intro list
    induction list with
    | nil => exact nofun
    | cons first rest ih =>
      intro inside
      unfold upsertReport.go at inside
      split at inside
      · exact (List.mem_cons.mp inside).imp (congrArg Prod.fst) (List.mem_cons_of_mem _)
      · rcases List.mem_cons.mp inside with is | late
        · exact .inr (is ▸ List.mem_cons_self)
        · exact (ih late).imp id (List.mem_cons_of_mem _)
  unfold upsertReport at member
  dsimp only at member
  split at member
  · exact walk pending member
  · exact (List.mem_append.mp member).elim (walk pending) fun new => .inl (congrArg Prod.fst (List.mem_singleton.mp new))

private theorem mem_recorded {told : List Nat} : ∀ {pending : List (Nat × Report)} {p : Nat × Report},
    p ∈ recordResolutionReports pending told → p.1 ∈ told ∨ p ∈ pending := by
  induction told with
  | nil => exact .inr
  | cons nm rest ih =>
    intro pending p member
    rcases ih (pending := upsertReport pending nm (.icmp true 1 3)) member with late | early
    · exact .inl (List.mem_cons_of_mem _ late)
    · exact (mem_upserted early).imp_left fun is => List.mem_cons.mpr (.inl is)

private theorem mem_of_removed {nm : Nat} {r : Report} {p : Nat × Report} :
    ∀ {pending after : List (Nat × Report)}, removeReport nm r pending = some after → p ∈ after → p ∈ pending := by
  intro pending
  induction pending with
  | nil => exact nofun
  | cons first rest ih =>
    intro after run member
    unfold removeReport at run
    split at run
    · cases run; exact List.mem_cons_of_mem _ member
    · obtain ⟨left, found, rfl⟩ := Option.map_eq_some_iff.mp run
      exact (List.mem_cons.mp member).elim (· ▸ List.mem_cons_self) fun late => List.mem_cons_of_mem _ (ih found late)

private theorem mem_of_pulled {nm : Nat} {r : Report} :
    ∀ {pending after : List (Nat × Report)}, removeReport nm r pending = some after → (nm, r) ∈ pending := by
  intro pending
  induction pending with
  | nil => exact nofun
  | cons first rest ih =>
    intro after run
    unfold removeReport at run
    split at run
    · rename_i same
      simp only [Bool.and_eq_true, beq_iff_eq] at same
      exact List.mem_cons.mpr (.inl (Prod.ext same.1.symm same.2.symm))
    · obtain ⟨_, found, -⟩ := Option.map_eq_some_iff.mp run
      exact List.mem_cons_of_mem _ (ih found)

private theorem reports_step {before after : List (Nat × Report)} {e : CallsEv Message}
    (step : reportsStep before e = some after) {p : Nat × Report} (member : p ∈ after) :
    p ∈ before ∨ p.1 ∈ names (toHostLog [e]) ∨ ∃ token told, e = .resolution (.failed token told) ∧ p.1 ∈ told := by
  unfold reportsStep at step
  split at step
  · cases step
    exact (mem_upserted member).symm.imp id fun is => .inl (by simp [toHostLog, names, is])
  · cases step
    exact (mem_upserted member).symm.imp id fun is => .inl (by simp [toHostLog, names, is])
  · exact .inl (mem_of_removed step member)
  · cases step
    exact (mem_recorded member).symm.imp id fun told => .inr ⟨_, _, rfl, told⟩
  · cases step; exact .inl member

private theorem reports_from {log : List (CallsEv Message)} : ∀ {before after : List (Nat × Report)},
    pendingReportsFrom before log = some after → ∀ {p : Nat × Report}, (p ∈ after ∨ ∃ t, .pullReport t p.1 p.2 ∈ log) →
      p ∈ before ∨ p.1 ∈ names (toHostLog log) ∨
        ∃ token told, .resolution (.failed token told) ∈ log ∧ p.1 ∈ told := by
  induction log with
  | nil => intro _ _ run _ owed; cases run; exact .inl (owed.resolve_right nofun)
  | cons e rest ih =>
    intro before after run p owed
    unfold pendingReportsFrom at run
    split at run
    · rename_i mid step
      by_cases here : ∃ t, e = .pullReport t p.1 p.2
      · obtain ⟨_, rfl⟩ := here
        exact .inl (mem_of_pulled step)
      have owed : p ∈ after ∨ ∃ t, .pullReport t p.1 p.2 ∈ rest := owed.imp_right fun ⟨t, listed⟩ =>
        ⟨t, (List.mem_cons.mp listed).resolve_left fun is => here ⟨t, is.symm⟩⟩
      rcases ih run owed with early | late | ⟨token, told, listed, inside⟩
      · rcases reports_step step early with old | here | ⟨token, told, rfl, inside⟩
        · exact .inl old
        · exact .inr (.inl (named_cons.mpr (.inl here)))
        · exact .inr (.inr ⟨token, told, List.mem_cons_self, inside⟩)
      · exact .inr (.inl (named_cons.mpr (.inr late)))
      · exact .inr (.inr ⟨token, told, List.mem_cons_of_mem _ listed, inside⟩)
    · cases run

/-- Whoever a failed lookup reports to waited for it. -/
theorem failure_waited {history : List ResolutionEvent} {waits : Nat → Option Nat}
    (trace : ResolutionTrace history waits) {token nm : Nat} {told : List Nat}
    (failed : .failed token told ∈ history) (inside : nm ∈ told) : .waiting token (some nm) ∈ history := by
  induction trace with
  | empty => cases failed
  | snoc prior valid ih =>
    refine List.mem_append_left _ ?_
    rcases List.mem_append.mp failed with early | last
    · exact ih early
    · obtain rfl := List.mem_singleton.mp last
      exact prior.failure_reports_waited valid inside

/-- A report still to pull, or pulled, is that of a connection of the log, when all that waited for a lookup are. -/
theorem report_named {log : List (CallsEv Message)} {pending : List (Nat × Report)} {waits : Nat → Option Nat}
    (read : pendingReports log = some pending) (trace : ResolutionTrace (resolutions log) waits)
    (waited : ∀ nm token, .resolution (.waiting token (some nm)) ∈ log → nm ∈ names (toHostLog log))
    {nm : Nat} {r : Report} (owed : (nm, r) ∈ pending ∨ ∃ t, .pullReport t nm r ∈ log) : nm ∈ names (toHostLog log) := by
  rcases reports_from read owed with none_ | here | ⟨token, told, listed, inside⟩
  · cases none_
  · exact here
  · obtain ⟨e, member, is⟩ := List.mem_filterMap.mp
      (failure_waited trace (List.mem_filterMap.mpr ⟨_, listed, rfl⟩) inside)
    refine waited nm token ?_
    split at is
    · cases is; exact member
    · cases is

end TcpLayerTopJoin

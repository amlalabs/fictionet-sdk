import IpMachine
import IpSpecDone

/-! # Runs of the IP machine are runs of admitted steps

`IpSpec.machine` (`IpMachine.lean`) is the engine in core's two-way shape.
This file ties its runs back to the engine spec, so that the four "spec
done" checks of `IpSpecDone.lean` read off the house theorems.

`run_admitted`: from a start of the machine, every state a run reaches
(steps from below and from above, pulls of both outputs, in any order) has
the start's configuration, a spec machine reached from `Interface.start` by
`Admitted` steps only, and the invariant. So:

1. **Memory bound** (`machine_memory`): the spec machine of every state a
   run reaches fits the storage budget and every table's rows. Every bound
   `IpSpecDone.lean` proves over an `AdmittedRun` (`run_state_bound`) holds
   of it, by `run_admitted`.
2. **The engine spec refines the protocol spec.** Each contract of check 2
   is proved over `Admitted` steps or over `AdmittedRun`; `run_admitted`
   carries it to every run of the machine.
3. **Interface agreement.** The machine's four items are the boundary
   records: `Interface.LinkInput` is `StackBoundary.IpInput`, `Frame` is
   `StackBoundary.Frame`, an `Output` carries `StackBoundary.IpDelivery`
   and an `Ask` a `StackBoundary.IpSend`. The machine assumes and
   guarantees nothing of its neighbors yet (`AssumesAbove` and the others
   are `True`).
4. **No deadlock** is `machine_progress` (`IpMachine.lean`): a step with
   work waiting does it, a step that did nothing changed nothing, no room
   has a cause, and a machine starts unspent.
-/

open Aeneas Aeneas.Std
open Machines

namespace IpSpec

/-- From `a` to `a'` the configuration is kept and the spec machine moved by
admitted steps only. -/
def Shell.Moved (a a' : Shell) : Prop :=
  a'.cfg = a.cfg ∧ AdmittedRun a.cfg a.machine a'.machine

theorem Shell.Moved.refl (a : Shell) : Shell.Moved a a := ⟨rfl, .refl⟩

theorem Shell.Moved.trans {a b c : Shell} (h₁ : Shell.Moved a b) (h₂ : Shell.Moved b c) :
    Shell.Moved a c := by
  obtain ⟨c₁, r₁⟩ := h₁
  obtain ⟨c₂, r₂⟩ := h₂
  rw [c₁] at r₂
  exact ⟨c₂.trans c₁, r₁.trans r₂⟩

theorem Shell.Took.moved {a a' : Shell} {msg : Message} (t : a.Took msg a') : Shell.Moved a a' :=
  ⟨t.cfg, .step msg .refl t.admitted⟩

theorem OfferedBelow.moved {a a' : Shell} {x : Interface.LinkInput} (h : OfferedBelow a x a') :
    Shell.Moved a a' := by
  cases h with
  | taken t => exact t.moved
  | refused _ => exact Shell.Moved.refl a

theorem OfferedAbove.moved {a a' : Shell} {x : Ask} (h : OfferedAbove a x a') :
    Shell.Moved a a' := by
  cases h with
  | taken _ t => exact t.moved
  | held _ => exact ⟨rfl, .refl⟩
  | dropped _ => exact Shell.Moved.refl a

theorem Retried.moved {a a' : Shell} (h : Retried a a') : Shell.Moved a a' := by
  unfold Retried at h
  split at h
  · rw [h]
    exact Shell.Moved.refl a
  · exact h.moved

theorem Drained.moved {a a' : Shell} (h : Drained a a') : Shell.Moved a a' := by
  induction h with
  | stop _ => exact Shell.Moved.refl _
  | emit t _ ih => exact t.moved.trans ih

theorem Clock.moved {a a' : Shell} {now : Nat} (h : Clock a now a') : Shell.Moved a a' := by
  by_cases later : a.machine.now < now
  · exact (h.1 later).moved
  · rw [h.2 later]
    exact Shell.Moved.refl a

theorem Offers.moved {X : Type} {offered : Shell → X → Shell → Prop} {room : Shell → Prop}
    (each : ∀ {a a' : Shell} {x : X}, offered a x a' → Shell.Moved a a')
    {a a' : Shell} {xs : List X} (h : Offers offered room a xs a') : Shell.Moved a a' := by
  induction h with
  | nil _ => exact Shell.Moved.refl _
  | cons _ first _ ih => exact (each first).trans ih

theorem Step.moved {X : Type} {offered : Shell → X → Shell → Prop} {room : Shell → Prop}
    (each : ∀ {a a' : Shell} {x : X}, offered a x a' → Shell.Moved a a')
    {a a' : Shell} {now : U64} {xs : List X} {did : Bool} (h : Step offered room a now xs did a') :
    Shell.Moved a a' := by
  cases did with
  | false =>
    rw [h.2.2 rfl]
    exact Shell.Moved.refl a
  | true =>
    obtain ⟨a₁, a₂, a₃, clock, offers, retried, drained⟩ := h.2.1 rfl
    exact clock.moved.trans ((offers.moved each).trans (retried.moved.trans drained.moved))

/-- Every run of the machine keeps the configuration, moves the spec machine
by admitted steps only, and keeps the invariant. -/
theorem run_moved (cfg : Config) (now : Nat) {a a' : Shell} (sound : a.Sound)
    (run : (machine cfg now).Run a a') : Shell.Moved a a' ∧ a'.Sound := by
  induction run with
  | start => exact ⟨Shell.Moved.refl a, sound⟩
  | fromBelow _ h ih =>
    obtain ⟨moved, s⟩ := ih
    obtain ⟨a₁, step, rfl⟩ := h
    have s' := (step.keeps offeredBelow_each).2.2 s
    have m' : Shell.Moved _ a₁ := step.moved (fun o => o.moved)
    exact ⟨moved.trans ⟨m'.1, m'.2⟩, ⟨s'.valid, s'.good, s'.kept⟩⟩
  | fromAbove _ h ih =>
    obtain ⟨moved, s⟩ := ih
    obtain ⟨a₁, step, rfl⟩ := h
    have s' := (step.keeps (fun o => o.keeps)).2.2 s
    have m' : Shell.Moved _ a₁ := step.moved (fun o => o.moved)
    exact ⟨moved.trans ⟨m'.1, m'.2⟩, ⟨s'.valid, s'.good, s'.kept⟩⟩
  | @giveUp a₁ a₂ o _ h ih =>
    obtain ⟨moved, s⟩ := ih
    cases o with
    | none =>
      obtain ⟨-, same⟩ := h
      rw [same]
      exact ⟨moved, s⟩
    | some x =>
      have adm := upOut_admitted s h
      obtain ⟨rest, -, -, c, held, -⟩ := h
      have took : Shell.Took a₁ .takeReceived { a₂ with trace := a₁.trace } :=
        ⟨adm, c, held, rfl⟩
      have s' := took.sound s
      exact ⟨moved.trans ⟨c, .step .takeReceived .refl adm⟩, ⟨s'.valid, s'.good, s'.kept⟩⟩
  | @giveDown a₁ a₂ o _ h ih =>
    obtain ⟨moved, s⟩ := ih
    cases o with
    | none =>
      obtain ⟨-, same⟩ := h
      rw [same]
      exact ⟨moved, s⟩
    | some x =>
      have adm := downOut_admitted s h
      obtain ⟨rest, -, -, c, held, -⟩ := h
      have took : Shell.Took a₁ .takeTransmitted { a₂ with trace := a₁.trace } :=
        ⟨adm, c, held, rfl⟩
      have s' := took.sound s
      exact ⟨moved.trans ⟨c, .step .takeTransmitted .refl adm⟩, ⟨s'.valid, s'.good, s'.kept⟩⟩

/-- From a start of the machine, every state a run reaches has the start's
configuration, a spec machine reached from `Interface.start` by admitted
steps only, and the invariant. -/
theorem run_admitted (cfg : Config) (now : Nat) {a a' : Shell} (init : (machine cfg now).init a)
    (run : (machine cfg now).Run a a') :
    a'.cfg = cfg ∧ AdmittedRun cfg (Interface.start cfg now) a'.machine ∧ a'.Sound := by
  have sound := (machine_laws cfg now).inv_init init
  obtain ⟨c, -, start, -⟩ := init
  obtain ⟨⟨c', r⟩, s⟩ := run_moved cfg now sound run
  rw [c, start] at r
  exact ⟨c'.trans c, r, s⟩

/-- Check 1, the memory bound, from the machine. In every state a run
reaches from a start, whatever the link and the transport gave and pulled,
the spec machine fits the storage budget and every table's rows. -/
theorem machine_memory (cfg : Config) (now : Nat) {a a' : Shell}
    (init : (machine cfg now).init a) (run : (machine cfg now).Run a a') :
    a'.machine.Fits cfg ∧ a'.machine.storage ≤ cfg.stateBudget := by
  obtain ⟨c, -, s⟩ := run_admitted cfg now init run
  have fits := s.good.fits
  rw [c] at fits
  exact ⟨fits, fits.1⟩

#print axioms run_admitted
#print axioms machine_memory

end IpSpec

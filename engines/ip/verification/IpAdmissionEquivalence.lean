import IpSpecDone

/-!
# The IP definitions the shared admission algebra replaced

`IpSpec.storageList`, `IpSpec.Run`, `IpSpec.AdmittedRun` and
`IpSpec.Interface.Engine.Steps` are now stated with `Admission.charge` and
`Admission.Steps` from core's `admission-spec`. The definitions they had
before are kept here, unchanged, under `IpSpec.Before`, with a proof that
each is equivalent to its replacement. Nothing else imports this file.

The equivalences live beside the engine rather than beside the shared
definitions, because they mention the engine's own types and the shared
package cannot import an engine.
-/

namespace IpSpec.Before

open IpSpec

/-- `IpSpec.storageList` as it was. -/
def storageList {α : Type} (size : α → Nat) (xs : List α) : Nat :=
  (xs.map (fun x => 1 + size x)).sum

/-- `IpSpec.Run` as it was. -/
inductive Run (cfg : Config) (s : Machine) : Machine → Prop where
  | refl : Run cfg s s
  | step {mid after : Machine} (m : Message) (first : Run cfg s mid)
      (next : Transition cfg mid m after) : Run cfg s after

/-- `IpSpec.AdmittedRun` as it was. -/
inductive AdmittedRun (cfg : Config) (s : Machine) : Machine → Prop where
  | refl : AdmittedRun cfg s s
  | step {mid after : Machine} (message : Message) (first : AdmittedRun cfg s mid)
      (next : Admitted cfg mid message after) : AdmittedRun cfg s after

/-- `IpSpec.Interface.Engine.Steps` as it was. -/
inductive Engine.Steps {State : Type} (e : IpSpec.Interface.Engine State) (s : State) : State → Prop where
  | refl : Engine.Steps e s s
  | step {mid after : State} (message : Message) (first : Engine.Steps e s mid)
      (stepped : e.step mid message = some after) : Engine.Steps e s after

end IpSpec.Before

namespace IpSpec.AdmissionEquivalence

open IpSpec

theorem storageList_eq {α : Type} (size : α → Nat) (xs : List α) :
    Before.storageList size xs = storageList size xs := rfl

theorem run_iff {cfg : Config} {s after : Machine} :
    Before.Run cfg s after ↔ Run cfg s after := by
  constructor
  · intro run
    induction run with
    | refl => exact .refl
    | step m _ next ih => exact .step m ih next
  · intro run
    induction run with
    | refl => exact .refl
    | step m _ next ih => exact .step m ih next

theorem admittedRun_iff {cfg : Config} {s after : Machine} :
    Before.AdmittedRun cfg s after ↔ AdmittedRun cfg s after := by
  constructor
  · intro run
    induction run with
    | refl => exact .refl
    | step m _ next ih => exact .step m ih next
  · intro run
    induction run with
    | refl => exact .refl
    | step m _ next ih => exact .step m ih next

theorem engineSteps_iff {State : Type} {e : Interface.Engine State} {s after : State} :
    Before.Engine.Steps e s after ↔ e.Steps s after := by
  constructor
  · intro run
    induction run with
    | refl => exact .refl
    | step m _ next ih => exact .step m ih next
  · intro run
    induction run with
    | refl => exact .refl
    | step m _ next ih => exact .step m ih next

#print axioms storageList_eq
#print axioms run_iff
#print axioms admittedRun_iff
#print axioms engineSteps_iff

end IpSpec.AdmissionEquivalence

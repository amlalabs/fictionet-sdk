import Capacity
import LinkAdapters

/-!
# The link definitions the shared admission algebra replaced

`LinkEngineSpec.Run` and `LinkAdapters.LossyWorldRun` are now
`Admission.Run` from core's `admission-spec`, over the same transition
relations. The definitions they had before are kept here, unchanged, under
`LinkEngineSpec.Before`, with a proof that each is equivalent to its
replacement. Nothing else imports this file.

The equivalences live beside the engine rather than beside the shared
definitions, because they mention the engine's own types and the shared
package cannot import an engine.
-/

namespace LinkEngineSpec.Before

open LinkEngineSpec

/-- `LinkEngineSpec.Run` as it was. -/
inductive Run : State → List Action → List (Option Output) → State → Prop where
  | nil (s : State) : Run s [] [] s
  | cons {s s' s'' : State} {a : Action} {«as» : List Action}
      {o : Option Output} {os : List (Option Output)} :
      Transition s a o s' → Run s' «as» os s'' → Run s (a :: «as») (o :: os) s''

/-- `LinkAdapters.LossyWorldRun` as it was. -/
inductive LossyWorldRun : State → List Action → List (Option LinkAdapters.AdapterOutput) →
    State → Prop where
  | nil (s) : LossyWorldRun s [] [] s
  | cons {s t u a actions output outputs}
      (first : LinkAdapters.LossyWorldTransition s a output t)
      (tail : LossyWorldRun t actions outputs u) :
      LossyWorldRun s (a :: actions) (output :: outputs) u

end LinkEngineSpec.Before

namespace LinkEngineSpec.AdmissionEquivalence

open LinkEngineSpec

theorem run_iff {s t : State} {actions : List Action} {outputs : List (Option Output)} :
    Before.Run s actions outputs t ↔ Run s actions outputs t := by
  constructor
  · intro run
    induction run with
    | nil s => exact .nil s
    | cons head _ ih => exact .cons head ih
  · intro run
    induction run with
    | nil s => exact .nil s
    | cons head _ ih => exact .cons head ih

theorem lossyWorldRun_iff {s t : State} {actions : List Action}
    {outputs : List (Option LinkAdapters.AdapterOutput)} :
    Before.LossyWorldRun s actions outputs t ↔ LinkAdapters.LossyWorldRun s actions outputs t := by
  constructor
  · intro run
    induction run with
    | nil s => exact .nil s
    | cons head _ ih => exact .cons head ih
  · intro run
    induction run with
    | nil s => exact .nil s
    | cons head _ ih => exact .cons head ih

#print axioms run_iff
#print axioms lossyWorldRun_iff

end LinkEngineSpec.AdmissionEquivalence

import DnsEngineSpec

/-!
# The DNS definitions the shared admission algebra replaced

`DnsEngine.Interface.clientCredits` is now `Admission.charge` and
`DnsEngine.Interface.Run` is `Admission.Run` over the unchanged
`Transition`, both from core's `admission-spec`. The definitions they had
before are kept here, unchanged, under `DnsEngine.Interface.Before`, with a
proof that each is equivalent to its replacement. Nothing else imports this
file.

The equivalences live beside the engine rather than beside the shared
definitions, because they mention the engine's own types and the shared
package cannot import an engine.
-/

namespace DnsEngine.Interface.Before

open DnsEngine.Interface

/-- `DnsEngine.Interface.clientCredits` as it was. -/
def clientCredits (ps : List Pending) : Nat := (ps.map pendingCredits).sum

/-- `DnsEngine.Interface.Run` as it was. -/
inductive Run (cfg : Config) : State → List Input → List (Option Output) → State → Prop
  | nil (s : State) : Run cfg s [] [] s
  | cons (s mid final : State) (i : Input) (o : Option Output) (is : List Input)
      (os : List (Option Output)) :
      Transition cfg s i o mid → Run cfg mid is os final → Run cfg s (i :: is) (o :: os) final

end DnsEngine.Interface.Before

namespace DnsEngine.Interface.AdmissionEquivalence

open DnsEngine.Interface

theorem clientCredits_eq (ps : List Pending) : Before.clientCredits ps = clientCredits ps := rfl

theorem run_iff {cfg : Config} {s t : State} {is : List Input} {os : List (Option Output)} :
    Before.Run cfg s is os t ↔ Run cfg s is os t := by
  constructor
  · intro run
    induction run with
    | nil s => exact .nil s
    | cons _ _ _ _ _ _ _ step _ ih => exact .cons step ih
  · intro run
    induction run with
    | nil s => exact .nil s
    | cons step _ ih => exact .cons _ _ _ _ _ _ _ step ih

#print axioms clientCredits_eq
#print axioms run_iff

end DnsEngine.Interface.AdmissionEquivalence

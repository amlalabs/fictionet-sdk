import Http3EngineSpec

/-!
# HTTP/3 row retirement before it used the shared erasure

`retireStream` and `retirePush` now erase through core's shared operations
(`admission-spec`, `Admission/Erase.lean`): the row map with
`Admission.clearAt none`, the live index lists and the push permissions with
`Admission.eraseKey id`. The definitions they had before are kept here,
unchanged, under `Http3Engine.Before`, with a proof that each equals its
replacement on every input. Nothing else imports this file.

What stays HTTP/3's own: when a row may retire (`Retirable`, with critical
streams never retiring, and `PushRetirable`, with its consumption rule,
RFC 9114 sections 4.1, 6.2.2 and 7.2.5), the grant bound that keeps a
retired push identity consumed (`DiscardedPush`), and the output queues,
which retirement leaves alone (`retireStream_outputs`).

The equivalences live beside the engine rather than beside the shared
definitions, because they mention the engine's own types and the shared
package cannot import an engine.
-/

namespace Http3Engine.Before

open Http3Engine

/-- `retireStream` as it was. -/
def retireStream (s : Connection) (id : Nat) : Connection :=
  { s with
    streams := fun other => if other = id then none else s.streams other
    streamIds := s.streamIds.filter fun other => other != id }

/-- `retirePush` as it was. -/
def retirePush (s : Connection) (push : Nat) : Connection :=
  { s with
    pushes := fun other => if other = push then none else s.pushes other
    pushIds := s.pushIds.filter fun other => other != push
    pushPermissions := s.pushPermissions.filter fun other => other != push }

end Http3Engine.Before

namespace Http3Engine.RetirementEquivalence

open Http3Engine

theorem retireStream_eq : Before.retireStream = retireStream := rfl

theorem retirePush_eq : Before.retirePush = retirePush := rfl

#print axioms retireStream_eq
#print axioms retirePush_eq

end Http3Engine.RetirementEquivalence

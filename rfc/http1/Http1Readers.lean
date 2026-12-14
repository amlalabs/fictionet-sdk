import Http1ProtoSpec
import Http1ProtoSpec.Tail3
import Http1Reference.Expect

/-! # The protocol's field readers, as decisions

Connection options and the 100-continue expectation are read with the
protocol spec's own definitions, `Http1Spec.hasConnectionOption` and
`Http1Spec.hasExpect100` (RFC 9110 5.2, 5.3, 5.6.1, 7.6.1, 10.1.1: the field
value is the combined value of its lines, read by its grammar). Both are
propositions over a grammar. A function decides each one
(`Http1Spec.Ref.hasConnOptB_iff`, `Http1Spec.Ref.hasExpect100B_iff`), which
gives the instances here, so a definition can branch on them.
-/

namespace Http1Spec

instance (fields : List Field) (opt : Bytes) : Decidable (hasConnectionOption fields opt) :=
  decidable_of_iff _ (Ref.hasConnOptB_iff fields opt)

instance (fields : List Field) : Decidable (hasExpect100 fields) :=
  decidable_of_iff _ (Ref.hasExpect100B_iff fields)

end Http1Spec

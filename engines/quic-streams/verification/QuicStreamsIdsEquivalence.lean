module
public import QuicStreamsEngineSpec
@[expose] public section

/-!
# QUIC stream names before they used the shared mark

`openThrough` now reads and advances each stream type's cumulative name
counter `nextNames k` with core's `Admission.Unused` and `Admission.advance`
(`admission-spec`, `Admission/Ids.lean`). The definition it had before is
kept here, unchanged, as `QuicStreamSpec.Before.openThrough`, with a proof
that it equals its replacement on every machine and stream ID. Nothing else
imports this file.

What stays QUIC's own (RFC 9000): the four stream types and their initiator
and direction bits (section 2.1), opening every lower missing name of the
same type when a name is opened (sections 2.1 and 3.2; HTTP/2 instead treats
skipped identifiers as closed), the 2^60 name bound, and the cumulative
MAX_STREAMS limit `nameLimit` (section 4.6), which no retirement refunds:
a retired stream keeps its name while its row is deleted.
-/

namespace QuicStreamSpec.Before

open QuicStreamSpec

/-- `openThrough` as it was. -/
def openThrough (m : Machine) (id : Nat) : Machine :=
  { m with
    streams := fun j => match m.streams j with
      | some s => some s
      | none =>
          if j % 4 = id % 4 ∧ m.nextNames (id % 4) ≤ j / 4 ∧ j / 4 ≤ id / 4
          then some (initial m j) else none,
    nextNames := fun k => if k = id % 4 then max (m.nextNames k) (id / 4 + 1) else m.nextNames k }

end QuicStreamSpec.Before

namespace QuicStreamSpec.IdsEquivalence

open QuicStreamSpec

/-- The former `openThrough` is the one the spec names now. -/
theorem openThrough_eq (m : Machine) (id : Nat) : Before.openThrough m id = openThrough m id := rfl

#print axioms openThrough_eq

end QuicStreamSpec.IdsEquivalence

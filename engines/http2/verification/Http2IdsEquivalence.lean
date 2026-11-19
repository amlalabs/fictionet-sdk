import Http2EngineSpec

/-!
# HTTP/2 stream identifiers before they used the shared mark

`Fresh` now compares an identifier with each initiator's mark through core's
`Admission.Unused` (`admission-spec`, `Admission/Ids.lean`). HTTP/2 stores
the largest identifier an initiator opened or reserved (`localHigh`,
`remoteHigh`), and the shared mark is the first identifier never used, so the
mark is that plus one. The definition `Fresh` had before is kept here,
unchanged, as `Http2Spec.Before.Fresh`, with a proof that the two are equal
on every connection, direction and identifier. `establish_mark` shows that
`Establish` moves that mark exactly as `Admission.advance` does. Nothing
else imports this file.

What stays HTTP/2's own (RFC 9113 section 5.1.1): odd client and even server
identifiers (`Local`), the 2^31-1 bound with no wrap, identifiers skipped by
an advance reading as closed (`Lookup`; QUIC opens them instead), and the
PROTOCOL_ERROR for an unexpected identifier.
-/

namespace Http2Spec.Before

open Http2Spec

/-- `Fresh` as it was. -/
def Fresh (c : Connection) (d : Direction) (id : Nat) : Bool :=
  0 < id && id ≤ MaxWindow &&
    (match d with
    | .send => Local c id && c.localHigh < id
    | .receive => !Local c id && c.remoteHigh < id)

end Http2Spec.Before

namespace Http2Spec.IdsEquivalence

open Http2Spec

/-- The former freshness test is the one the spec names now. -/
theorem fresh_eq (c : Connection) (d : Direction) (id : Nat) :
    Before.Fresh c d id = Fresh c d id := rfl

/-- `Establish` advances the initiator's mark, read as the largest identifier
used plus one, exactly as the shared `Admission.advance`. -/
theorem establish_mark (c : Connection) (id : Nat) (s : Stream) :
    (if Local c id then (Establish c id s).localHigh else (Establish c id s).remoteHigh) + 1 =
      Admission.advance ((if Local c id then c.localHigh else c.remoteHigh) + 1) id := by
  unfold Establish
  by_cases ours : Local c id = true
  · simp only [ours, ↓reduceIte, Put, Admission.advance]
    omega
  · simp only [ours, Bool.false_eq_true, ↓reduceIte, Put, Admission.advance]
    omega

#print axioms fresh_eq
#print axioms establish_mark

end Http2Spec.IdsEquivalence

import Http3EngineSpec.ProtocolState

namespace Http3Spec

/-- RFC 9114 section 4.2.2 counts every field's 32-byte overhead. Literal
octets are already known; indexed names and values can only increase this
lower bound. This rule needs neither a complete section nor a dynamic lookup. -/
def representationSizeFloor : Qpack.Rep → Nat
  | .indexed _ => 32
  | .literalRef _ _ value => value.length + 32
  | .literal _ nameBytes value => nameBytes.length + value.length + 32

def fieldPrefixMinimum (lines : List Qpack.Rep) : Nat :=
  (lines.map representationSizeFloor).sum

/-- The incremental form of the advisory size refusal in sections 4.2.2
and 10.5.1: once a parsed prefix alone exceeds the configured limit, a
receiver may abandon the section as malformed without retaining its suffix.
QPACK cancellation, rather than a fabricated section acknowledgment, follows
abandonment (RFC 9204 section 2.2.2.2). Placement and prefix errors are checked
before reaching this resource rule. A syntax failure grants no size refusal. -/
def fieldPrefixErrors (maximum : Option Nat) (limits : Qpack.Limits) (bytes : Bytes) : List Err :=
  match maximum, Qpack.Interface.readReps limits bytes with
  | some limit, .ok lines => errIf (limit < fieldPrefixMinimum lines) msgErr
  | _, _ => []

#print axioms fieldPrefixMinimum
#print axioms fieldPrefixErrors

end Http3Spec

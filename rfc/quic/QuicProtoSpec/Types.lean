module
@[expose] public section

namespace QuicSpec

/-- RFC 9000 sections 2.1 and 5: the initiating and accepting endpoints. -/
inductive Role | client | server
  deriving DecidableEq, Repr

/-- RFC 9000 sections 2.1 and 19.11: stream direction. -/
inductive Dir | bidi | uni
  deriving DecidableEq, Repr

/-- RFC 9000 section 19.3.1: one Gap / ACK Range Length pair. -/
structure AckRange where
  gap : Nat
  len : Nat
  deriving DecidableEq, Repr

/-- RFC 9000 section 19.3.2: the three ECN counters. -/
structure EcnCounts where
  ect0 : Nat
  ect1 : Nat
  ce : Nat
  deriving DecidableEq, Repr

end QuicSpec

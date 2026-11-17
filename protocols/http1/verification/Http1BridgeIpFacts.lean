import Http1Reference.Ip

/-! # Facts about the reference address machines

Nothing here needs the translation. The Rust reads an address piece by piece
(a run of digits or hex digits, then what follows it); the reference runs a
byte automaton. These facts say what the automaton does on a whole run. -/

namespace Http1Bridge

open Http1Spec Http1Spec.Ref

set_option autoImplicit false

end Http1Bridge

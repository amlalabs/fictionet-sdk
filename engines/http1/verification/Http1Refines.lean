import Http1Refines.Machine
import Http1Refines.Laws
import Http1Refines.Items
import Http1Refines.Rel
import Http1Refines.Contracts
import Http1Refines.Assemble
import Http1Refines.Wake
import Http1Refines.Clock
import Http1Refines.Closing

/-!
# The translated HTTP/1.1 engine refines the HTTP/1.1 machine

`Http1Refines.Machine`: the machine, `Http1Machine.spec`, a `Machines.Spec`
built with `Spec.ofTransitions` from the engine spec's moves.
-/

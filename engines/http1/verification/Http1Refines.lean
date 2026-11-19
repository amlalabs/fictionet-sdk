import Http1Refines.Machine
import Http1Refines.Laws
import Http1Refines.Items
import Http1Refines.Rel

/-!
# The translated HTTP/1.1 engine refines the HTTP/1.1 machine

`Http1Refines.Machine`: the machine, `Http1Machine.spec`, a `Machines.Spec`
built with `Spec.ofTransitions` from the engine spec's moves.
-/

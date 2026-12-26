import StackProofs.Top.Glue.TransportDispatch
import StackProofs.Effect.Ingress.DeliverLinkUpNotice
import StackProofs.Effect.Stack.DrainLinkUpLoop
import FictionetStack.Groups.next_config_gen
import FictionetStack.Groups.Stack_copied
import FictionetStack.Groups.Stack_poll_maintenance_now
import FictionetStack.Groups.Stack_sync6

/-! # What native maintenance reads and in which order -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackGlue

variable {R MB : Usize} {T B G C O X U P D A : Type}

/-- The maintenance cache reads IP's configuration generation. It copies
from the same post-pull IP state exactly when the generation changed. -/
theorem sync6_readback_eq (s : Stack R MB) :
    Stack.sync6 s =
      (do
        let conf ← fictionet_layer_ip.Host.configured6 (StackEffect.Tx.ipMem R MB) s.ip.host
        if conf.changes = s.generation then ok (false, s)
        else
          let cached ← Stack.copied s
          ok (true, cached)) := rfl

#print axioms sync6_readback_eq

end StackGlue

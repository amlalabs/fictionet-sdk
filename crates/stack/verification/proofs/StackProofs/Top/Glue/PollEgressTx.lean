import StackProofs.Top.Glue.PollTxTrace
import StackProofs.Top.Glue.PollLowerMatch
import StackProofs.Top.Glue.PollPublicRun

/-! Compose the per-call device traces in the order of the public poll. -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {D : Type}
variable {driver : device.Device D} {now : fictionet_core.Time}

/-- A device may refuse or return a short buffer. Every adequate loan
must have the requested length, as in the public Device contract. -/
def ExactTxGrant (driver : device.Device D) (now : fictionet_core.Time) : Prop :=
  ∀ dev len buf back, driver.transmit dev now len = ok (some buf, back) →
    len ≤ buf.len → buf.len = len

end StackGlue.Poll

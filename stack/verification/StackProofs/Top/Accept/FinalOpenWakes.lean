import StackProofs.Top.Accept.AtRest
import StackProofs.Top.Accept.FinalStands

/-! # OPEN: at rest, nothing is late

NOT PROVED. `not_late_at_rest`: in a stack that stands and rests at `t`, nothing that the records owe is late at `t`. The
polls that may have left data waiting are those the program made, and one more, not before the clock of the stack, with the
records as they are: a question for the next poll counts as one. From it come `PollDoes.late` for a poll in which the device took every
frame (`Stood.late`) and `WakesFor.late` (`CallRan.wakeLate`). Nothing else is in this file.

It waits for `put_off_held`, for the first Router Solicitation after a late poll or an early advertisement, for the override
timeout after a SYN,ACK that came again, and for four arms that are not written yet: the resend after a timeout, the
window probe, the override timeout and the end by the user timeout. Its other arms are in files of their own: `LateLink`,
`LateIp`, `LateTcpAck`, `LateTcpExpired`, `LateTcpEnded`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerHost IpLayerTop UdpLayerTop Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept.FinalOpen

open StackGlue.Poll StackAccept

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program} {r : Records}
  {t : Nat}

theorem not_late_at_rest (stood : Stood codeOffsets s n state m g r) (rest : AtRest state t) {polled : List (Nat × Records)}
    (seen : ∀ x ∈ polled, x ∈ g.polledAt ∨ (state.ifaceState.stack.last_now.val ≤ x.1 ∧ x.2 = r)) : ¬ Late codeOffsets s r polled False t := sorry

end StackAccept.FinalOpen

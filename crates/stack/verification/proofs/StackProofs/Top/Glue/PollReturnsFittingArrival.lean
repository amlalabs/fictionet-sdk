import LinkLayer.Effect.ReceiveLimit.Discovery
import StackProofs.Top.Glue.PollReturnsSteps

/-! # A frame within the receive limit is taken as without one

The relations of Link are over the Link without a limit, so this is how a received frame returns
on the Link the stack holds. -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace StackGlue.Poll

theorem fitting_arrival_returns {p : PublicProfile} : FittingArrivalReturns p := fun {link _ _ frame _} fits run =>
  ⟨_, (LinkReceiveLimit.receive_fitting_of_run link.receive_limit
    (Nat.not_lt.mp (LinkEffect.slice_len_not_gt_max frame)) fits run).1⟩

end StackGlue.Poll

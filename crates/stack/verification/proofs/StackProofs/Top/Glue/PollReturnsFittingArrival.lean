import LinkLayer.Top.ArriveLimit
import StackProofs.Top.Glue.PollReturnsSteps

/-! # A frame within the receive limit is taken as without one

The relations of Link are over the Link without a limit, so this is how a received frame returns
on the Link the stack holds. -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace StackGlue.Poll

theorem fitting_arrival_returns {p : PublicProfile} : FittingArrivalReturns p := fun fits run =>
  let ⟨next, taken, _⟩ := LinkLayerTop.arrive_any_limit (LinkLayerTop.limited_receive_limit ..)
    (by scalar_tac) fits (LinkLayerTop.set_receive_limit_back _ _ (LinkLayerTop.receive_limit_eq p.link.mem _)) run
  ⟨next, taken⟩

end StackGlue.Poll

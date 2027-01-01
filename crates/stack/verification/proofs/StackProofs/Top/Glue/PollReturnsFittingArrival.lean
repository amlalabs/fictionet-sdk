import LinkLayer.Top.ArriveFits
import StackProofs.Top.Glue.PollReturnsSteps

/-! # A frame within the receive limit is taken as without one

The relations of Link are over the Link without a limit, so this is how a received frame returns
on the Link the stack holds. -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace StackGlue.Poll

theorem fitting_arrival_returns {p : PublicProfile} : FittingArrivalReturns p := fun fits run =>
  let ⟨next, taken, _⟩ := LinkLayerTop.arrive_fits (LinkLayerTop.receive_limit_eq ..) fits
    (LinkLayerTop.set_receive_limit_eq ..) run
  ⟨next, taken⟩

end StackGlue.Poll

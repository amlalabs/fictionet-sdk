import StackProofs.Top.Glue.PollNativeRoutedLiftBase

/-! The owed messages that IP's log sends, in order, each with the clock of its event. -/

open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

/-- The owed messages a host event sends, with its clock. -/
def ipOwedOutputsBy : Whole.Ev → List (Nat × StackBoundary.Frame)
  | .out now frame => [(now, frame)]
  | _ => []

/-- The owed messages an event of IP's log sends, with its clock. -/
def ipOwedOutputsOf : IpNativeRoutedEv → List (Nat × StackBoundary.Frame)
  | .evolved (.normal ev) | .evolved (.routed ev _ _ _) | .evolved (.taken ev _ _ _ _)
  | .evolved (.routedWrap4 ev _ _ _ _ _) | .evolved (.routedWrap6 ev _ _ _) => ipOwedOutputsBy ev
  | .timed (.own ev _ _ _ _) => ipOwedOutputsBy ev
  | .evolved (.configuredOut now frame) => [(now, frame)]
  | _ => []

/-- The owed messages IP's log sends. -/
def ipOwedOutputs (log : List IpNativeRoutedEv) : List (Nat × StackBoundary.Frame) :=
  log.flatMap ipOwedOutputsOf

end StackGlue.Poll

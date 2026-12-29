import StackProofs.Top.Glue.PollNativeIpOp

/-! The IP layer the model of a public poll carries. -/

open Aeneas Aeneas.Std
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

/-- The IP layer at one point of the run. The model carries it: a step of the run starts from the
layer the step before it left. -/
structure IpOwedPoint (im : IpMemory) where
  ip : StackEffect.StackIp im

/-- Where the run starts: the IP layer the constructor made. -/
def IpOwedPoint.start (ip : StackEffect.StackIp im) : IpOwedPoint im := ⟨ip⟩

end StackGlue.Poll

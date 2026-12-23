import StackProofs.Top.Glue.PollNativeIpOp

/-! The IP layer the model of a public poll carries. -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The IP layer at one point of the run. The model carries it: a step of the run starts from the
layer the step before it left. -/
structure IpOwedPoint (R MB : Usize) where
  ip : StackEffect.StackIp R MB

/-- Where the run starts: the IP layer the constructor made. -/
def IpOwedPoint.start (ip : StackEffect.StackIp R MB) : IpOwedPoint R MB := ⟨ip⟩

end StackGlue.Poll

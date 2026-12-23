import StackProofs.Top.Glue.PollNativeStackPullBook
import StackProofs.Top.Glue.PollNativeIpAdmissionBook

/-! The exact list of Part C IP calls in a native Link notice drain. -/

open Aeneas Aeneas.Std Result fictionet_stack
open StackEffect (DrainLink DrainRun StackIp)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {U : Type}

/-- A notice contributes both native IP calls in the order they execute. -/
def NativeIpNotice.owedCallTimes (clock : U64) (notice : NativeIpNotice R MB) :
    List (IpCallAt R MB) :=
  [⟨.arrive notice.record .Done, clock, notice.before, notice.delivered⟩,
    ⟨.takeFailed6 notice.failure, clock, notice.delivered, notice.after⟩]

end StackGlue.Poll

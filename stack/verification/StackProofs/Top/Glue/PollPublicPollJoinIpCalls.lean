import StackProofs.Top.Glue.PollPublicPollJoinIpOwed
import StackProofs.Top.Glue.PollNativeIpAdmissionArrive
import StackProofs.Top.Glue.PollNativeIpAdmissionPrepare
import StackProofs.Top.Glue.PollNativeIpAdmissionOutCalls

/-! The book over the native calls in IP's law, each by its own theorem. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- `ReasmNamed6` is what an arrival asks of the IP layer. -/
theorem ipCallsKeep (R MB : Usize) : IpCallsKeep R MB ReasmNamed6 where
  arrive := IpCallKeeps.arrive
  refused := IpCallKeeps.refused
  release := IpCallKeeps.release
  wrap := IpCallKeeps.wrap
  want := IpCallKeeps.want
  prepare := IpCallKeeps.prepare
  unsent := IpCallKeeps.unsent
  deferred := IpCallKeeps.deferred
  unblocked := IpCallKeeps.unblocked
  pathTooBig := IpCallKeeps.pathTooBig
  emit here front size run := here.emit front size run

#print axioms ipCallsKeep

end StackGlue.Poll

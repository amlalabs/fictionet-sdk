import RestsOnFoundations
import NetProofs.Top.SocketCalls
import NetProofs.Acceptance.SocketCallsWrong

/-! The release theorems on the calls of `net` through a socket, and the wrong calls they refuse. Each rests on Lean's
foundations alone (`RestsOnFoundations`). -/

#rests_on_foundations
  NetAccept.socket_calls_are_the_stacks
  NetAccept.blind_refuted
  NetAccept.keepsOld_refuted
  NetAccept.trusting_refuted
  NetAccept.noError_refuted
  NetAccept.leaves_refuted
  NetAccept.forgets_refuted

import RestsOnFoundations
import NetProofs.Top.OpenCalls
import NetProofs.Acceptance.OpenCallsWrong

/-! The release theorems on the calls of `net` that open a socket, take a connection and close, and the wrong calls
their statement refuses. Each rests on Lean's foundations alone (`RestsOnFoundations`).

`NetAccept.OpenCallsAreTheStacks` is not here: of its three parts only the first, what each call runs, is proved. -/

#rests_on_foundations
  NetAccept.native_runs_meet
  NetAccept.alwaysCloses_refuted
  NetAccept.deafAccept_refuted
  NetAccept.noRow_refuted
  NetAccept.elsewhere_refuted
  NetAccept.keepsRow_refuted
  NetAccept.owesReset_refuted
  NetAccept.noSyn_refuted
  NetAccept.noBind_refuted

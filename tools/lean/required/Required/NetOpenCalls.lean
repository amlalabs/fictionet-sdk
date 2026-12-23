import RestsOnFoundations
import NetProofs.Top.Calls.BindUdpRow
import NetProofs.Top.Calls.OpenNames
import NetProofs.Top.OpenCalls
import NetProofs.Acceptance.OpenCallsWrong

/-! The release theorems on the calls of `net` that open a socket, take a connection and close, the steps of the
public trace each one is, the tag of every handle a program gets, and the wrong calls their statement refuses. Each
rests on Lean's foundations alone (`RestsOnFoundations`).

`NetAccept.OpenCallsAreTheStacks` is not here: of its three parts only the first, what each call runs, is proved. -/

#rests_on_foundations
  NetAccept.native_runs_meet
  NetCalls.listen
  NetCalls.connect
  NetCalls.bind_udp
  NetCalls.accept
  NetCalls.close_stream
  NetCalls.close_udp
  NetCalls.close_bootstrap
  NetCalls.close_listener_none
  NetCalls.close_listener_some
  NetCalls.listen_names
  NetCalls.connect_names
  NetCalls.bind_udp_names
  NetCalls.accept_stream
  NetCalls.accept_listener
  NetAccept.alwaysCloses_refuted
  NetAccept.deafAccept_refuted
  NetAccept.noRow_refuted
  NetAccept.elsewhere_refuted
  NetAccept.keepsRow_refuted
  NetAccept.owesReset_refuted
  NetAccept.noSyn_refuted
  NetAccept.noBind_refuted

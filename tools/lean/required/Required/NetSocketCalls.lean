import RestsOnFoundations
import NetProofs.Top.SocketCalls
import NetProofs.Top.SocketSteps
import NetProofs.Acceptance.SocketCallsWrong

/-! The release theorems on the calls of `net` through a socket, the step of the public trace each one that changes the
network is, and the wrong calls they refuse. Each rests on Lean's
foundations alone (`RestsOnFoundations`). -/

#rests_on_foundations
  NetAccept.socket_calls_are_the_stacks
  NetAccept.reached_after
  NetAccept.tcp_set_options
  NetAccept.tcp_shutdown
  NetAccept.tcp_take_error
  NetAccept.tcp_take_abandoned
  NetAccept.abort_stream
  NetAccept.listener_set_options_waiting
  NetAccept.listener_set_options
  NetAccept.abort_listener_waiting
  NetAccept.abort_listener
  NetAccept.udp_set_options
  NetAccept.udp_take_error
  NetAccept.start_bootstrap
  NetAccept.end_bootstrap
  NetAccept.poll_maintenance
  NetAccept.blind_refuted
  NetAccept.keepsOld_refuted
  NetAccept.trusting_refuted
  NetAccept.noError_refuted
  NetAccept.leaves_refuted
  NetAccept.forgets_refuted

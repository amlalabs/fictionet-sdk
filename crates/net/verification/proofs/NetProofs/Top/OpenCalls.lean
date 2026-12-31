import NetProofs.Acceptance.OpenCalls
import NetProofs.Top.Calls.Accept
import NetProofs.Top.Calls.BindUdp
import NetProofs.Top.Calls.Close
import NetProofs.Top.Calls.Connect
import NetProofs.Top.Calls.Listen
import NetProofs.Top.Calls.WaitingListener

/-! # `listen`, `connect`, `bind_udp`, `accept` and `close` are the stack's calls

`native_runs_meet` is the first part of `OpenCallsMeet`, for the calls that run. The second is in
`OpensMeet.lean`, the third and the whole in `RefusalsMeet.lean`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

/-- The calls of `net` that open a socket, take a connection
and close are the stack's calls, for every network, whether or not they return. -/
theorem native_runs_meet : RunsMeet nativeOpens where
  listen := listen_eq
  connect := connect_eq
  bindUdp := bind_udp_eq
  accept _ n listener := accept_eq n listener
  closeStream _ n stream := close_stream_eq n stream
  closeListener _ n listener := close_listener_eq n listener
  closeWaiting _ n listener none := (close_listener_eq n listener).trans (by
    rw [sockets.listener.SocketSet.close_listener, give_up_none none, Std.bind_ok]; rfl)
  closeUdp _ n socket := close_udp_eq n socket
  closeBroadcast _ n socket := close_bootstrap_eq n socket

#print axioms native_runs_meet

end NetAccept

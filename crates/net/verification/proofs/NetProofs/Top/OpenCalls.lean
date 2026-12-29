import NetProofs.Acceptance.OpenCalls
import NetProofs.Top.Options
import NetProofs.Top.Calls.Accept
import NetProofs.Top.Calls.BindUdp
import NetProofs.Top.Calls.Close
import NetProofs.Top.Calls.Connect
import NetProofs.Top.Calls.Listen

/-! # `listen`, `connect`, `bind_udp`, `accept` and `close` are the stack's calls

`native_runs_meet` is the first part of `OpenCallsMeet`, for the calls that run. The second is in
`OpensMeet.lean`. Of the third only the clause on `bind_udp` is proved, in `OpenRefusals.lean`, so the whole is not. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

private theorem close_listener_runs (p : PublicProfile) (n : NetOf p) (listener : TcpListener) (h : sockets.TcpHandle)
    (row : listener.listening.row = some h) : nativeOpens.closeListener p n listener = (do
      let status ← sockets.tcp.TcpSockets.status p.tcp n.sockets.tcp h
      match status with
      | .Err e => ok (.Err { socket := listener, error := e }, n)
      | .Ok status => ends n listener (if onItsWay status.state then sockets.SocketSet.release_tcp p.tcp p.udp n.sockets h
          else sockets.SocketSet.remove_tcp p.tcp p.udp n.sockets h)) := by
  refine (close_listener_eq n listener).trans ?_
  rw [row]
  dsimp only
  congr 1
  funext status
  cases status with
  | Err e => rfl
  | Ok status =>
    dsimp only
    cases status.state <;> rfl

/-- The calls of `net` that open a socket, take a connection
and close are the stack's calls, for every network, whether or not they return. -/
theorem native_runs_meet : RunsMeet nativeOpens where
  listen p _ into n at_ := by
    show fictionet_net.net.Net.listen p.tcp p.udp p.link.mem p.ip.mem into n at_ = _
    rw [fictionet_net.net.Net.listen,
      show sockets.tcp.TcpOptions.new = _ from native_options_meet.tcp, Std.bind_ok]
    rfl
  connect p _ _ toRemote toLocal n remote from_ := by
    show fictionet_net.net.Net.connect p.tcp p.udp p.link.mem p.ip.mem toRemote toLocal n remote from_ = _
    rw [fictionet_net.net.Net.connect,
      show sockets.tcp.TcpOptions.new = _ from native_options_meet.tcp, Std.bind_ok]
    rfl
  bindUdp p _ into n at_ := by
    show fictionet_net.net.Net.bind_udp p.tcp p.udp p.link.mem p.ip.mem into n at_ = _
    rw [fictionet_net.net.Net.bind_udp,
      show sockets.udp.UdpOptions.new = _ from native_options_meet.udp, Std.bind_ok]
    rfl
  listenWith := listen_with_eq
  connectWith := connect_with_eq
  bindUdpWith := bind_udp_with_eq
  accept _ n listener := accept_eq n listener
  closeStream _ n stream := close_stream_eq n stream
  closeWaiting _ n listener row := (close_listener_eq n listener).trans (by rw [row])
  closeListener := close_listener_runs
  closeUdp _ n socket := close_udp_eq n socket
  closeBroadcast _ n socket := close_bootstrap_eq n socket

#print axioms native_runs_meet

end NetAccept

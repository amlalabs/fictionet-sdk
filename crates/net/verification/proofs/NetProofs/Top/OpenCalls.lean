import NetProofs.Acceptance.OpenCalls
import NetProofs.Top.Options
import NetProofs.Top.Calls.Accept
import NetProofs.Top.Calls.BindUdp
import NetProofs.Top.Calls.Close
import NetProofs.Top.Calls.Connect
import NetProofs.Top.Calls.Listen

/-! # `listen`, `connect`, `bind_udp`, `accept` and `close` are the stack's calls

`native_runs_meet` is the first part of `OpenCallsMeet`, for the calls that run. Clauses of the other two are in
`OpenAnswers.lean` and `OpenRefusals.lean`; the whole is not proved. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

private theorem listenRefused_eq (e : sockets.tcp.ListenError) : listenError e = listenRefused e := by cases e <;> rfl
private theorem connectRefused_eq (e : sockets.tcp.ConnectError) : connectError e = connectRefused e := by
  cases e <;> rfl
private theorem bindRefused_eq (e : sockets.udp.BindError) : bindError e = bindRefused e := by cases e <;> rfl
private theorem tcpOptionRefused_eq (e : sockets.tcp.OptionsError) : tcpSettingsError e = tcpOptionRefused e := by
  cases e <;> rfl
private theorem udpOptionRefused_eq (e : sockets.udp.UdpOptionsError) : udpSettingsError e = udpOptionRefused e := by
  cases e <;> rfl

private theorem acceptAnswer_eq (r : core.result.Result (Option sockets.TcpHandle) sockets.listener.AcceptError) :
    acceptAnswer r = told acceptRefused (Option.map fun h => { h }) r := by
  rcases r with (_ | _) | e
  · rfl
  · rfl
  · cases e <;> rfl

private theorem closeAnswer_eq {S : Type} (socket : S) (r : core.result.Result Unit sockets.InvalidHandle) :
    closeAnswer socket r = gives socket dead () r := by
  cases r <;> rfl

private theorem ends_eq {p : PublicProfile} {S : Type} (n : NetOf p) (socket : S)
    (run : Result (core.result.Result Unit sockets.InvalidHandle × p.Sockets)) :
    (do let r ← run; ok (closeAnswer socket r.1, { n with sockets := r.2 }) : Result _) = ends n socket run := by
  simp only [closeAnswer_eq]
  rfl

private theorem listen_with_runs (p : PublicProfile) {T : Type} (into : core.convert.Into T LocalEnd) (n : NetOf p) (at_ : T)
    (options : TcpOptions) : nativeOpens.listenWith p into n at_ options = (do
      let named ← into.into at_
      onNewTcp n options fun n h => do
        let (answer, tcp) ← sockets.tcp_calls.TcpSockets.listen p.tcp n.sockets.tcp h (stackListenEndpoint named)
        ok (told listenRefused (fun _ => { listening := { row := some h, «local» := stackListenEndpoint named, options } })
          answer, withTcp n tcp)) := by
  refine (listen_with_eq into n at_ options).trans ?_
  congr 1
  funext named
  unfold onNewTcp
  congr 1
  funext ⟨added, next⟩
  cases added with
  | Err e => rfl
  | Ok h =>
    simp only [Std.uncurry_apply_pair]
    congr 1
    funext ⟨set, kept⟩
    cases set with
    | Err e => simp only [Std.bind_ok, Std.uncurry_apply_pair, tcpOptionRefused_eq]; rfl
    | Ok u =>
      simp only [Std.bind_assoc, Std.uncurry_apply_pair]
      congr 1
      funext ⟨opened, last⟩
      cases opened with
      | Err e => simp only [Std.bind_ok, Std.uncurry_apply_pair, listenRefused_eq]; rfl
      | Ok u => simp only [Std.bind_ok, Std.uncurry_apply_pair]; rfl

private theorem connect_with_runs (p : PublicProfile) {T S : Type} (toRemote : core.convert.Into T RemoteEnd)
    (toLocal : core.convert.Into S LocalEnd) (n : NetOf p) (remote : T) (from_ : S) (options : TcpOptions) :
    nativeOpens.connectWith p toRemote toLocal n remote from_ options = (do
      let remote ← toRemote.into remote
      let named ← toLocal.into from_
      onNewTcp n options fun n h => do
        let (answer, tcp, cx) ← sockets.tcp_calls.TcpSockets.connect p.tcp n.sockets.tcp h n.iface.core.cx n.iface.core.stack
          (stackEndpoint remote) (stackListenEndpoint named)
        ok (told connectRefused (fun _ => { h }) answer,
          { withTcp n tcp with iface := { core := { n.iface.core with cx } } })) := by
  refine (connect_with_eq toRemote toLocal n remote from_ options).trans ?_
  congr 1
  funext to_
  congr 1
  funext named
  unfold onNewTcp
  congr 1
  funext ⟨added, next⟩
  cases added with
  | Err e => rfl
  | Ok h =>
    simp only [Std.uncurry_apply_pair]
    congr 1
    funext ⟨set, kept⟩
    cases set with
    | Err e => simp only [Std.bind_ok, Std.uncurry_apply_pair, tcpOptionRefused_eq]; rfl
    | Ok u =>
      simp only [Std.bind_assoc, Std.uncurry_apply_pair]
      congr 1
      funext ⟨opened, last, cx⟩
      cases opened with
      | Err e => simp only [Std.bind_ok, Std.uncurry_apply_pair, connectRefused_eq]; rfl
      | Ok u => simp only [Std.bind_ok, Std.uncurry_apply_pair]; rfl

private theorem bind_udp_with_runs (p : PublicProfile) {T : Type} (into : core.convert.Into T LocalEnd) (n : NetOf p) (at_ : T)
    (options : UdpOptions) : nativeOpens.bindUdpWith p into n at_ options = (do
      let named ← into.into at_
      onNewUdp n options fun n h => do
        let (answer, ss) ← iface.InterfaceOf.bind_udp p.tcp p.udp n.iface.core n.sockets h (stackListenEndpoint named)
        ok (told bindRefused (fun _ => { h }) answer, withSockets n ss)) := by
  refine (bind_udp_with_eq into n at_ options).trans ?_
  congr 1
  funext named
  unfold onNewUdp
  congr 1
  funext ⟨added, next⟩
  cases added with
  | Err e => rfl
  | Ok h =>
    simp only [Std.uncurry_apply_pair]
    congr 1
    funext ⟨set, kept⟩
    cases set with
    | Err e => simp only [Std.bind_ok, Std.uncurry_apply_pair, udpOptionRefused_eq]; rfl
    | Ok u =>
      simp only [Std.bind_assoc, Std.uncurry_apply_pair]
      congr 1
      funext ⟨opened, last⟩
      cases opened with
      | Err e => simp only [Std.bind_ok, Std.uncurry_apply_pair, bindRefused_eq]; rfl
      | Ok u => simp only [Std.bind_ok, Std.uncurry_apply_pair]; rfl

private theorem close_listener_runs (p : PublicProfile) (n : NetOf p) (listener : TcpListener) (h : sockets.TcpHandle)
    (row : listener.listening.row = some h) : nativeOpens.closeListener p n listener = (do
      let status ← sockets.tcp.TcpSockets.status p.tcp n.sockets.tcp h
      match status with
      | .Err e => ok (.Err { socket := listener, error := dead e }, n)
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
    rw [ends_eq]
    cases status.state <;> rfl

/-- The calls of `net` that open a socket, take a connection
and close are the stack's calls, for every network, whether or not they return. -/
theorem native_runs_meet : RunsMeet nativeOpens where
  listen p _ into n at_ := by
    show fictionet_net.net.Net.listen p.tcp p.udp into n at_ = _
    rw [fictionet_net.net.Net.listen,
      show sockets.tcp.TcpOptions.new = _ from native_options_meet.tcp, Std.bind_ok]
    rfl
  connect p _ _ toRemote toLocal n remote from_ := by
    show fictionet_net.net.Net.connect p.tcp p.udp toRemote toLocal n remote from_ = _
    rw [fictionet_net.net.Net.connect,
      show sockets.tcp.TcpOptions.new = _ from native_options_meet.tcp, Std.bind_ok]
    rfl
  bindUdp p _ into n at_ := by
    show fictionet_net.net.Net.bind_udp p.tcp p.udp into n at_ = _
    rw [fictionet_net.net.Net.bind_udp,
      show sockets.udp.UdpOptions.new = _ from native_options_meet.udp, Std.bind_ok]
    rfl
  listenWith := listen_with_runs
  connectWith := connect_with_runs
  bindUdpWith := bind_udp_with_runs
  accept p n listener := by
    refine (accept_eq n listener).trans ?_
    simp only [acceptAnswer_eq]
    rfl
  closeStream _ n stream := (close_stream_eq n stream).trans (ends_eq n stream _)
  closeWaiting _ n listener row := (close_listener_eq n listener).trans (by rw [row])
  closeListener := close_listener_runs
  closeUdp _ n socket := (close_udp_eq n socket).trans (ends_eq n socket _)
  closeBroadcast _ n socket := (close_bootstrap_eq n socket).trans (ends_eq n socket _)

#print axioms native_runs_meet

end NetAccept

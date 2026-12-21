import StackProofs.Top.Glue.PollPublicMixedLifecycleTrace

/-! # A listener's opening and whether it listens, over translated `FictionetStack` calls

A listener is the generated `sockets.listener.Listening` (`stack/src/sockets/listener.rs`):
the row listening now, where it listens (`«local»`), and the settings each row takes. Its
`accept` and `listen_fresh` are translated; their laws are in `PollPublicNetAcceptLaws.lean`.

- `NetListenerOpenStep`: the calls that open a listener (`add_tcp`, `set_options`, `listen`).
- `NetListenerIsListening`: `Net::is_listening` (`net/src/net/view.rs`) over `TcpSockets.status`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section NetListenerAccept

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

/-- Predicate matching `Listener::is_listening` (`net/src/net/view.rs`) over
translated `TcpSockets.status`: a listener with no row is not listening. -/
def NetListenerIsListening (tcp : sockets.TcpMemory TM TE B G C O)
    (ts : TcpSocks) (listener : sockets.listener.Listening) (ans : Bool) : Prop :=
  match listener.row with
  | some h =>
      ∃ st, sockets.tcp.TcpSockets.status tcp ts h = ok (.Ok st) ∧
        ans = match st.state with | .Listen | .SynReceived => true | _ => false
  | none => ans = false

/-- Exact translated `FictionetStack` call sequence corresponding to a successful
`Net::listen_with` (`net/src/net.rs:485–510`). -/
structure NetListenerOpenStep
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (before after : State) (listener : sockets.listener.Listening) where
  st1 : State
  st2 : State
  h : sockets.TcpHandle
  baseOpts : sockets.tcp.TcpOptions
  tsOpts : TcpSocks
  tsListen : TcpSocks
  hAdd : sockets.SocketSet.add_tcp tcp udp before.sockets = ok (.Ok h, st1.sockets)
  hSt1 : st1.ifaceState = before.ifaceState ∧ st1.dev = before.dev
  hReadOpts : sockets.tcp.TcpSockets.options tcp st1.sockets.tcp h = ok (.Ok baseOpts)
  hSetOpts : sockets.tcp.TcpSockets.set_options tcp st1.sockets.tcp h listener.options =
    ok (.Ok (), tsOpts)
  hSt2 : st2 = { st1 with sockets := { st1.sockets with tcp := tsOpts } }
  hListen : sockets.tcp_calls.TcpSockets.listen tcp st2.sockets.tcp h listener.«local» =
    ok (.Ok (), tsListen)
  hAfter : after = { st2 with sockets := { st2.sockets with tcp := tsListen } }
  hRow : listener.row = some h

theorem NetListenerOpenStep.toTcpSixFitSequence {deviceMtu : U32}
    {before after : State} {listener : sockets.listener.Listening}
    (step : NetListenerOpenStep driver tcp udp before after listener) :
    PublicTcpSixFitSequence driver tcp udp deviceMtu before after :=
  .cons (.add_tcp (.Ok step.h) step.hAdd step.hSt1.1 step.hSt1.2) <|
  .cons (.set_options step.h listener.options (.Ok ()) step.tsOpts step.hSetOpts
    (by rw [step.hSt2]) (by rw [step.hSt2]) (by rw [step.hSt2])) <|
  .cons (.listen step.h listener.«local» (.Ok ()) step.tsListen step.hListen
    (congrArg (fun s => s.ifaceState) step.hAfter)
    (congrArg (fun s => s.dev) step.hAfter)
    (congrArg (fun s => s.sockets) step.hAfter)) <|
  .nil _

theorem NetListenerOpenStep.toMixedLifecycleSequence {deviceMtu : U32}
    {before after : State} {listener : sockets.listener.Listening}
    (step : NetListenerOpenStep driver tcp udp before after listener) :
    PublicMixedLifecycleSequence driver tcp udp deviceMtu before after :=
  .cons (.add_tcp (.Ok step.h) step.hAdd step.hSt1.1 step.hSt1.2) <|
  .cons (.set_options step.h listener.options (.Ok ()) step.tsOpts step.hSetOpts
    (by rw [step.hSt2]) (by rw [step.hSt2]) (by rw [step.hSt2])) <|
  .cons (.listen step.h listener.«local» (.Ok ()) step.tsListen step.hListen
    (congrArg (fun s => s.ifaceState) step.hAfter)
    (congrArg (fun s => s.dev) step.hAfter)
    (congrArg (fun s => s.sockets) step.hAfter)) <|
  .nil _

end NetListenerAccept

end StackGlue.Poll

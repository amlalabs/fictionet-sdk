import FictionetEngineSsh.Groups.step_Server_take_below
import SshEngine.Effect.Window.QuietCommand
import SshEngine.Effect.Window.QuietExchange

/-! # Packets that arrive

A packet of the client waits in the inbox at most once. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh
open ReceiveBufferProofs (bind_ok_inv)
open SshEngine.StrictRun (pair_ok)

set_option autoImplicit false

namespace SshEngine.Window

variable {B W A N M : Type} {s next : engine.Server B W A N M} {buf : world.Bytes B}
  {w : world.World W B N M} {a : world.Accounts A B} {m : types.Msg B N}

theorem Quiet.moves (quiet : Quiet s next) : Moves [] [m] s next := by
  constructor <;> grind

@[grind →] theorem quiet_kept_taken
    (h : engine.Server.kept_taken buf w a s = ok next) : Quiet s next := by
  quiet engine.Server.kept_taken h

@[grind →] theorem quiet_take_arrival {o}
    (h : engine.Server.take_arrival buf w a s = ok (o, next)) : Quiet s next := by
  quiet engine.Server.take_arrival h

@[grind →] theorem quiet_queue_request {request payload}
    (h : engine.Server.queue_request buf w a s request payload = ok next) : Quiet s next := by
  quiet engine.Server.queue_request h

@[grind →] theorem moves_queue_inbound {payload sequence place}
    (h : engine.Server.queue_inbound buf w a s m payload sequence place = ok next) :
    Moves [] [m] s next := by
  quiet engine.Server.queue_inbound h

@[grind →] theorem moves_receive_other {payload sequence ext_info}
    (h : engine.Server.receive_other buf w a s m payload sequence ext_info = ok next) :
    Moves [] [m] s next := by
  quiet engine.Server.receive_other h

@[grind →] theorem moves_receive_message {payload sequence ext_info}
    (h : engine.Server.receive_message buf w a s m payload sequence ext_info = ok next) :
    Moves [] [m] s next := by
  rw [engine.Server.receive_message.eq_def] at h
  cases m <;> first
    | exact moves_receive_other h
    | (apply Quiet.moves; local_frame h; all_goals first | grind | (constructor <;> grind))

@[grind →] theorem moves_receive_packet {payload}
    (h : engine.Server.receive_packet buf w a s m payload = ok next) : Moves [] [m] s next := by
  quiet engine.Server.receive_packet h

@[grind →] theorem moves_receive {payload}
    (h : engine.Server.receive buf w a s m payload = ok next) : Moves [] [m] s next := by
  quiet engine.Server.receive h

end SshEngine.Window

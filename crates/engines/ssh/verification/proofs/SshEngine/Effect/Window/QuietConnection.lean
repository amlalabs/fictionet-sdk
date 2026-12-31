import FictionetEngineSsh.Groups.connection_Server_announce
import FictionetEngineSsh.Groups.connection_Server_apply_request
import FictionetEngineSsh.Groups.connection_Server_channel_notice
import FictionetEngineSsh.Groups.connection_Server_drop_newest_remote_forward_loop
import FictionetEngineSsh.Groups.connection_Server_drop_remote_forwards_loop
import FictionetEngineSsh.Groups.connection_Server_queue_channel_request
import FictionetEngineSsh.Groups.connection_Server_queue_global
import FictionetEngineSsh.Groups.connection_Server_receive_global_reply
import FictionetEngineSsh.Groups.connection_Server_receive_request_reply
import FictionetEngineSsh.Groups.connection_Server_spend_x11
import FictionetEngineSsh.Groups.engine_Server_sent_channel_request
import FictionetEngineSsh.Groups.engine_Server_sent_global
import SshEngine.Effect.Forwards
import SshEngine.Effect.Window.QuietEnd

/-! # Requests and forwards -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh
open ReceiveBufferProofs (bind_ok_inv)
open SshEngine.StrictRun (pair_ok)

set_option autoImplicit false

namespace SshEngine.Window

attribute [local grind →] channel_at

variable {B W A N M : Type} {s next : engine.Server B W A N M} {buf : world.Bytes B}
  {w : world.World W B N M} {a : world.Accounts A B}

@[grind →] theorem quiet_queue_global {reply request}
    (h : connection.Server.queue_global buf w a s reply request = ok next) : Quiet s next := by
  quiet connection.Server.queue_global h

@[grind →] theorem quiet_announce {pos}
    (h : connection.Server.announce buf w a s pos = ok next) : Quiet s next := by
  quiet connection.Server.announce h

@[grind →] theorem quiet_apply_request {pos r}
    (h : connection.Server.apply_request buf w a s pos r = ok next) : Quiet s next := by
  quiet connection.Server.apply_request h

@[grind →] theorem quiet_channel_notice {pos want_reply request}
    (h : connection.Server.channel_notice buf w a s pos want_reply request = ok next) : Quiet s next := by
  quiet connection.Server.channel_notice.eq_def h

@[grind →] theorem quiet_queue_channel_request {pos reply request}
    (h : connection.Server.queue_channel_request buf w a s pos reply request = ok next) : Quiet s next := by
  quiet connection.Server.queue_channel_request h

@[grind →] theorem quiet_receive_request_reply {pos accepted}
    (h : connection.Server.receive_request_reply buf w a s pos accepted = ok next) : Quiet s next := by
  quiet connection.Server.receive_request_reply h

@[grind →] theorem quiet_drop_newest_remote_forward {address port}
    (h : connection.Server.drop_newest_remote_forward buf w a s address port = ok next) : Quiet s next := by
  quiet connection.Server.drop_newest_remote_forward h

@[grind →] theorem quiet_drop_remote_forwards {address port}
    (h : connection.Server.drop_remote_forwards buf w a s address port = ok next) : Quiet s next := by
  obtain ⟨_, rfl⟩ := StrictRun.drops_remote h
  constructor <;> grind

@[grind →] theorem quiet_receive_global_reply {success data}
    (h : connection.Server.receive_global_reply buf w a s success data = ok next) : Quiet s next := by
  quiet connection.Server.receive_global_reply h

@[grind →] theorem quiet_spend_x11 {kind local_session}
    (h : connection.Server.spend_x11 buf w a s kind local_session = ok next) : Quiet s next := by
  quiet connection.Server.spend_x11.eq_def h

@[grind →] theorem quiet_sent_global {want_reply request}
    (h : engine.Server.sent_global buf w a s want_reply request = ok next) : Quiet s next := by
  quiet engine.Server.sent_global.eq_def h

@[grind →] theorem quiet_sent_channel_request {peer want_reply request}
    (h : engine.Server.sent_channel_request buf w a s peer want_reply request = ok next) : Quiet s next := by
  quiet engine.Server.sent_channel_request.eq_def h

end SshEngine.Window

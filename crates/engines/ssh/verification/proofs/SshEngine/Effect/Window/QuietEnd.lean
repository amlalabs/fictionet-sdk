import FictionetEngineSsh.Groups.engine_Server_disconnect
import FictionetEngineSsh.Groups.engine_Server_emit
import FictionetEngineSsh.Groups.engine_Server_stop
import SshEngine.Effect.Window.Quiet

/-! # Ending the connection -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh
open ReceiveBufferProofs (bind_ok_inv)
open SshEngine.StrictRun (pair_ok)

set_option autoImplicit false

namespace SshEngine.Window

variable {B W A N M : Type} {s next : engine.Server B W A N M} {buf : world.Bytes B}
  {w : world.World W B N M} {a : world.Accounts A B}

theorem moves_emit {message}
    (h : engine.Server.emit buf w a s message = ok next) : Moves (mark message).toList [] s next := by
  cases eq : mark message <;> quiet engine.Server.emit h

@[grind →] theorem quiet_stop {reason}
    (h : engine.Server.stop buf w a s reason = ok next) : Quiet s next := by
  quiet engine.Server.stop h

@[grind →] theorem quiet_emit {message} (h : engine.Server.emit buf w a s message = ok next)
    (plain : mark message = none) : Quiet s next := by
  simpa [plain] using moves_emit h

@[grind →] theorem quiet_disconnect {reason}
    (h : engine.Server.disconnect buf w a s reason = ok next) : Quiet s next := by
  quiet engine.Server.disconnect h

end SshEngine.Window

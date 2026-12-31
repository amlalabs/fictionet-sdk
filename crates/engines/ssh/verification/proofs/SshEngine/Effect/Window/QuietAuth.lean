import FictionetEngineSsh.Groups.auth_Server_auth_reply
import FictionetEngineSsh.Groups.auth_Server_auth_result
import FictionetEngineSsh.Groups.auth_Server_authenticate
import FictionetEngineSsh.Groups.auth_Server_authenticate_method
import FictionetEngineSsh.Groups.auth_Server_begin_request
import FictionetEngineSsh.Groups.auth_Server_key_result
import FictionetEngineSsh.Groups.auth_Server_password
import FictionetEngineSsh.Groups.auth_Server_password_change
import FictionetEngineSsh.Groups.auth_Server_unimplemented
import FictionetEngineSsh.Groups.auth_Server_userauth_request
import FictionetEngineSsh.Groups.engine_PROTOCOL_ERROR
import FictionetEngineSsh.Groups.engine_Server_hold
import SshEngine.Effect.Window.QuietEnd

/-! # Logging in -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh
open ReceiveBufferProofs (bind_ok_inv)
open SshEngine.StrictRun (pair_ok)

set_option autoImplicit false

namespace SshEngine.Window

variable {B W A N M : Type} {s next : engine.Server B W A N M} {buf : world.Bytes B}
  {w : world.World W B N M} {a : world.Accounts A B}

@[grind →] theorem quiet_hold {m}
    (h : engine.Server.hold buf w a s m = ok next) (plain : mark m = none) : Quiet s next := by
  quiet engine.Server.hold h

@[grind →] theorem quiet_auth_reply {m continuation}
    (h : auth.Server.auth_reply buf w a s m continuation = ok next) (plain : mark m = none) : Quiet s next := by
  quiet auth.Server.auth_reply h

@[grind →] theorem quiet_auth_result {method ok1}
    (h : auth.Server.auth_result buf w a s method ok1 = ok next) : Quiet s next := by
  quiet auth.Server.auth_result.eq_def h

@[grind →] theorem quiet_key_result {method key ok1}
    (h : auth.Server.key_result buf w a s method key ok1 = ok next) : Quiet s next := by
  quiet auth.Server.key_result h

@[grind →] theorem quiet_password {password}
    (h : auth.Server.password buf w a s password = ok next) : Quiet s next := by
  quiet auth.Server.password h

@[grind →] theorem quiet_password_change {old new}
    (h : auth.Server.password_change buf w a s old new = ok next) : Quiet s next := by
  quiet auth.Server.password_change h

@[grind →] theorem quiet_authenticate_method {user service method}
    (h : auth.Server.authenticate_method buf w a s user service method = ok next) : Quiet s next := by
  quiet auth.Server.authenticate_method.eq_def h

@[grind →] theorem quiet_begin_request {user service}
    (h : auth.Server.begin_request buf w a s user service = ok next) : Quiet s next := by
  quiet auth.Server.begin_request h

@[grind →] theorem quiet_authenticate {request}
    (h : auth.Server.authenticate buf w a s request = ok next) : Quiet s next := by
  quiet auth.Server.authenticate h

@[grind →] theorem quiet_unimplemented {sequence}
    (h : auth.Server.unimplemented buf w a s sequence = ok next) : Quiet s next := by
  quiet auth.Server.unimplemented h

@[grind →] theorem quiet_userauth_request {request service_allowed}
    (h : auth.Server.userauth_request buf w a s request service_allowed = ok next) : Quiet s next := by
  quiet auth.Server.userauth_request h

@[grind →] theorem quiet_service_request {label allowed}
    (h : auth.Server.service_request buf w a s label allowed = ok next) : Quiet s next := by
  quiet auth.Server.service_request h

end SshEngine.Window

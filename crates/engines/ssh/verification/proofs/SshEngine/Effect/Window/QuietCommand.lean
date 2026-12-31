import FictionetEngineSsh.Groups.connection_Server_drop_local_forwards_loop
import FictionetEngineSsh.Groups.connection_Server_forward_result
import FictionetEngineSsh.Groups.step_Server_give_above
import FictionetEngineSsh.Groups.step_Server_on_answer_global
import FictionetEngineSsh.Groups.step_Server_on_answer_request
import FictionetEngineSsh.Groups.step_Server_on_banner
import FictionetEngineSsh.Groups.step_Server_on_channel_request
import FictionetEngineSsh.Groups.step_Server_on_disconnect
import FictionetEngineSsh.Groups.step_Server_on_end_output
import FictionetEngineSsh.Groups.step_Server_on_global_request
import FictionetEngineSsh.Groups.step_Server_on_identify
import FictionetEngineSsh.Groups.step_Server_on_preamble
import FictionetEngineSsh.Groups.step_Server_on_program_exit
import FictionetEngineSsh.Groups.step_Server_on_rekey
import FictionetEngineSsh.Groups.step_Server_on_send_data
import FictionetEngineSsh.Groups.step_Server_on_send_generic
import FictionetEngineSsh.Groups.step_Server_on_transport_lost
import SshEngine.Effect.Window.QuietAuth
import SshEngine.Effect.Window.QuietExchange
import SshEngine.Effect.Window.QuietConnection

/-! # Commands that leave the channels as they are -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh
open ReceiveBufferProofs (bind_ok_inv)
open SshEngine.StrictRun (pair_ok)

set_option autoImplicit false

namespace SshEngine.Window

variable {B W A N M : Type} {s next : engine.Server B W A N M} {buf : world.Bytes B}
  {w : world.World W B N M} {a : world.Accounts A B}

@[grind →] theorem quiet_drop_local_forwards {address port}
    (h : connection.Server.drop_local_forwards buf w a s address port = ok next) : Quiet s next := by
  obtain ⟨_, rfl⟩ := StrictRun.drops_local h
  constructor <;> grind

@[grind →] theorem quiet_forward_result {q accepted allocated answer}
    (h : connection.Server.forward_result buf w a s q accepted allocated = ok (answer, next)) : Quiet s next := by
  quiet connection.Server.forward_result h

@[grind →] theorem forward_plain {q accepted allocated answer}
    (h : connection.Server.forward_result buf w a s q accepted allocated = ok (answer, next)) :
    readyMark answer = none := by
  rw [connection.Server.forward_result] at h
  repeat' first
    | (with_reducible apply bind_ok_inv at h); obtain ⟨_, -, h⟩ := h
    | split at h
  all_goals grind

@[grind →] theorem generic_plain {m : types.Msg B N} (h : step.is_generic m = ok true) :
    mark m = none := by
  cases m <;> simp_all [step.is_generic, mark]

@[grind →] theorem quiet_on_answer_global {accepted allocated answer}
    (h : step.Server.on_answer_global buf w a s accepted allocated = ok (answer, next)) : Quiet s next := by
  quiet step.Server.on_answer_global h

@[grind →] theorem quiet_on_answer_request {id accepted answer}
    (h : step.Server.on_answer_request buf w a s id accepted = ok (answer, next)) : Quiet s next := by
  quiet step.Server.on_answer_request h

@[grind →] theorem quiet_on_banner {text lang answer}
    (h : step.Server.on_banner buf w a s text lang = ok (answer, next)) : Quiet s next := by
  quiet step.Server.on_banner h

@[grind →] theorem quiet_on_channel_request {id want_reply request answer}
    (h : step.Server.on_channel_request buf w a s id want_reply request = ok (answer, next)) : Quiet s next := by
  quiet step.Server.on_channel_request.eq_def h

@[grind →] theorem quiet_on_disconnect {reason answer}
    (h : step.Server.on_disconnect buf w a s reason = ok (answer, next)) : Quiet s next := by
  quiet step.Server.on_disconnect h

@[grind →] theorem quiet_on_end_output {id answer}
    (h : step.Server.on_end_output buf w a s id = ok (answer, next)) : Quiet s next := by
  quiet step.Server.on_end_output h

@[grind →] theorem quiet_on_global_request {want_reply request answer}
    (h : step.Server.on_global_request buf w a s want_reply request = ok (answer, next)) : Quiet s next := by
  quiet step.Server.on_global_request h

@[grind →] theorem quiet_on_identify {answer}
    (h : step.Server.on_identify buf w a s = ok (answer, next)) : Quiet s next := by
  quiet step.Server.on_identify h

@[grind →] theorem quiet_on_preamble {text answer}
    (h : step.Server.on_preamble buf w a s text = ok (answer, next)) : Quiet s next := by
  quiet step.Server.on_preamble h

@[grind →] theorem quiet_on_program_exit {id exit answer}
    (h : step.Server.on_program_exit buf w a s id exit = ok (answer, next)) : Quiet s next := by
  quiet step.Server.on_program_exit h

@[grind →] theorem quiet_on_rekey {answer}
    (h : step.Server.on_rekey buf w a s = ok (answer, next)) : Quiet s next := by
  quiet step.Server.on_rekey h

@[grind →] theorem quiet_on_send_data {id code bytes answer}
    (h : step.Server.on_send_data buf w a s id code bytes = ok (answer, next)) : Quiet s next := by
  quiet step.Server.on_send_data h

@[grind →] theorem quiet_on_send_generic {m answer}
    (h : step.Server.on_send_generic buf w a s m = ok (answer, next)) : Quiet s next := by
  quiet step.Server.on_send_generic h

@[grind →] theorem quiet_on_transport_lost
    (h : step.Server.on_transport_lost buf w a s = ok next) : Quiet s next := by
  rw [step.Server.on_transport_lost] at h
  obtain ⟨_, lost, h⟩ := bind_ok_inv h
  have := Gains.clear (f := outMark) Same.refl lost
  local_frame h
  all_goals (constructor <;> grind)

@[grind →] theorem quiet_give_above {answer}
    (h : step.Server.give_above buf w a s = ok (answer, next)) : Quiet s next := by
  quiet step.Server.give_above h

end SshEngine.Window

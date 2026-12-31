import FictionetEngineSsh.Groups.engine_Server_accept_kexinit
import FictionetEngineSsh.Groups.engine_Server_answer_dh
import FictionetEngineSsh.Groups.engine_Server_begin_exchange
import FictionetEngineSsh.Groups.engine_Server_finish_exchange
import FictionetEngineSsh.Groups.engine_Server_first_kexinit
import FictionetEngineSsh.Groups.engine_Server_first_kexinit_refused
import FictionetEngineSsh.Groups.engine_Server_fresh_offer
import FictionetEngineSsh.Groups.engine_Server_impl_transmitted
import FictionetEngineSsh.Groups.engine_Server_receive_dh
import FictionetEngineSsh.Groups.engine_Server_receive_kexinit
import FictionetEngineSsh.Groups.engine_Server_receive_newkeys
import FictionetEngineSsh.Groups.engine_Server_sent_newkeys
import FictionetEngineSsh.Groups.engine_Server_tick
import SshEngine.Effect.Window.QuietEnd

/-! # Exchanging keys -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh
open ReceiveBufferProofs (bind_ok_inv)
open SshEngine.StrictRun (pair_ok)

set_option autoImplicit false

namespace SshEngine.Window

variable {B W A N M : Type} {s next : engine.Server B W A N M} {buf : world.Bytes B}
  {w : world.World W B N M} {a : world.Accounts A B}

@[grind →] theorem quiet_fresh_offer {answer}
    (h : engine.Server.fresh_offer buf w a s = ok (answer, next)) : Quiet s next := by
  quiet engine.Server.fresh_offer h

@[grind →] theorem quiet_begin_exchange
    (h : engine.Server.begin_exchange buf w a s = ok next) : Quiet s next := by
  quiet engine.Server.begin_exchange h

@[grind →] theorem quiet_accept_kexinit {k payload n}
    (h : engine.Server.accept_kexinit buf w a s k payload n = ok next) : Quiet s next := by
  quiet engine.Server.accept_kexinit h

@[grind →] theorem quiet_answer_dh {e}
    (h : engine.Server.answer_dh buf w a s e = ok next) : Quiet s next := by
  quiet engine.Server.answer_dh h

@[grind →] theorem quiet_finish_exchange
    (h : engine.Server.finish_exchange buf w a s = ok next) : Quiet s next := by
  quiet engine.Server.finish_exchange h

@[grind →] theorem quiet_first_kexinit {peer}
    (h : engine.Server.first_kexinit buf w a s peer = ok next) : Quiet s next := by
  quiet engine.Server.first_kexinit h

@[grind →] theorem quiet_first_kexinit_refused {peer answer}
    (h : engine.Server.first_kexinit_refused buf w a s peer = ok (answer, next)) : Quiet s next := by
  quiet engine.Server.first_kexinit_refused h

@[grind →] theorem quiet_receive_dh {e}
    (h : engine.Server.receive_dh buf w a s e = ok next) : Quiet s next := by
  quiet engine.Server.receive_dh h

@[grind →] theorem quiet_receive_kexinit {k payload}
    (h : engine.Server.receive_kexinit buf w a s k payload = ok next) : Quiet s next := by
  quiet engine.Server.receive_kexinit h

@[grind →] theorem quiet_receive_newkeys
    (h : engine.Server.receive_newkeys buf w a s = ok next) : Quiet s next := by
  quiet engine.Server.receive_newkeys h

@[grind →] theorem quiet_sent_newkeys
    (h : engine.Server.sent_newkeys buf w a s = ok next) : Quiet s next := by
  quiet engine.Server.sent_newkeys h

@[grind →] theorem quiet_tick {answer}
    (h : engine.Server.tick buf w a s = ok (answer, next)) : Quiet s next := by
  quiet engine.Server.tick h

@[grind →] theorem quiet_transmitted {epoch bytes}
    (h : engine.Server.impl.transmitted buf w a s epoch bytes = ok next) : Quiet s next := by
  quiet engine.Server.impl.transmitted h

end SshEngine.Window

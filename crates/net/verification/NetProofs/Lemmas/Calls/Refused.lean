import NetProofs.Acceptance.DataCalls
import NetProofs.Lemmas.Calls.DataAnswers
import NetProofs.Lemmas.Calls.SettingsError

/-! # Net's error for each refusal of the stack

The conversions net runs are the ones the acceptance texts write out, name by name. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

theorem from_dead_eq (e : sockets.InvalidHandle) :
    fictionet_net.net.error.Error.Insts.CoreConvertFromInvalidHandle.from e = ok (dead e) := by
  simp [fictionet_net.net.error.Error.Insts.CoreConvertFromInvalidHandle.from, dead]

theorem from_close_error_eq (e : sockets.tcp.CloseError) :
    fictionet_net.net.error.Error.Insts.CoreConvertFromCloseError.from e = ok (closeRefused e) := by
  cases e <;> simp [fictionet_net.net.error.Error.Insts.CoreConvertFromCloseError.from, closeRefused]

theorem from_tcp_options_error_eq (e : sockets.tcp.OptionsError) :
    fictionet_net.net.error.Error.Insts.CoreConvertFromOptionsError.from e = ok (tcpOptionRefused e) := by
  cases e <;> rfl

theorem from_udp_options_error_eq (e : sockets.udp.UdpOptionsError) :
    fictionet_net.net.error.Error.Insts.CoreConvertFromUdpOptionsError.from e = ok (udpOptionRefused e) := by
  cases e <;> rfl

theorem from_bootstrap_error_eq (e : sockets.udp.BootstrapError) :
    fictionet_net.net.error.Error.Insts.CoreConvertFromBootstrapError.from e = ok (bootstrapRefused e) := by
  rcases e with _ | (_ | _ | _ | _) <;> rfl

theorem recvError_eq : recvError = recvRefused := by funext e; cases e <;> rfl
theorem sendError_eq : sendError = sendRefused := by funext e; cases e <;> rfl
theorem udpRecvError_eq : udpRecvError = udpRecvRefused := by funext e; cases e <;> rfl
theorem udpSendError_eq : udpSendError = udpSendRefused := by funext e; cases e <;> rfl

/-- An answer whose success the program gets unchanged. -/
theorem answerOf_eq {α E : Type} (convert : E → Error) :
    (answerOf convert : core.result.Result α E → SocketAnswer α) = told convert id := by
  funext r
  cases r <;> rfl

theorem loanReturned_eq {E : Type} : (loanReturned : core.result.Result (Slice U8) E → _) = leftIn := by
  funext r written
  cases r <;> rfl

end NetAccept

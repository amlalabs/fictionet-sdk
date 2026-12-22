import FictionetNet

/-! # What the user reads of the stack's answer to a data call

A success is the stack's, unchanged; an error is net's error of the same name. -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace NetCalls

/-- Net's error for a TCP read the stack refused. -/
def recvError : sockets.tcp.RecvError → fictionet_net.net.error.Error
  | .InvalidHandle => .InvalidHandle
  | .InvalidState => .InvalidState
  | .WouldBlock => .WouldBlock
  | .Finished => .Finished
  | .Reset => .Reset
  | .Refused => .Refused
  | .TimedOut => .TimedOut
  | .InvalidCount => .InvalidCount

/-- Net's error for a TCP write the stack refused. -/
def sendError : sockets.tcp.SendError → fictionet_net.net.error.Error
  | .InvalidHandle => .InvalidHandle
  | .InvalidState => .InvalidState
  | .WouldBlock => .WouldBlock
  | .InvalidCount => .InvalidCount

/-- Net's error for a datagram the stack did not give. -/
def udpRecvError : sockets.udp.UdpRecvError → fictionet_net.net.error.Error
  | .InvalidHandle => .InvalidHandle
  | .WouldBlock => .WouldBlock
  | .Truncated => .Truncated

/-- Net's error for a datagram the stack refused. -/
def udpSendError : sockets.udp.UdpSendError → fictionet_net.net.error.Error
  | .InvalidHandle => .InvalidHandle
  | .Unaddressable => .Unaddressable
  | .WouldBlock => .WouldBlock
  | .TooLarge => .TooLarge
  | .InvalidCount => .InvalidCount

/-- The stack's answer for the user, its error converted by `convert`. -/
def answerOf {α E : Type} (convert : E → fictionet_net.net.error.Error) :
    core.result.Result α E → core.result.Result α fictionet_net.net.error.Error
  | .Ok given => .Ok given
  | .Err e => .Err (convert e)

theorem from_recv_error_eq (e : sockets.tcp.RecvError) :
    fictionet_net.net.error.Error.Insts.CoreConvertFromRecvError.from e = ok (recvError e) := by
  cases e <;> simp [fictionet_net.net.error.Error.Insts.CoreConvertFromRecvError.from, recvError]

theorem from_send_error_eq (e : sockets.tcp.SendError) :
    fictionet_net.net.error.Error.Insts.CoreConvertFromSendError.from e = ok (sendError e) := by
  cases e <;> simp [fictionet_net.net.error.Error.Insts.CoreConvertFromSendError.from, sendError]

theorem from_udp_recv_error_eq (e : sockets.udp.UdpRecvError) :
    fictionet_net.net.error.Error.Insts.CoreConvertFromUdpRecvError.from e = ok (udpRecvError e) := by
  cases e <;> simp [fictionet_net.net.error.Error.Insts.CoreConvertFromUdpRecvError.from, udpRecvError]

theorem from_udp_send_error_eq (e : sockets.udp.UdpSendError) :
    fictionet_net.net.error.Error.Insts.CoreConvertFromUdpSendError.from e = ok (udpSendError e) := by
  cases e <;> simp [fictionet_net.net.error.Error.Insts.CoreConvertFromUdpSendError.from, udpSendError]

end NetCalls

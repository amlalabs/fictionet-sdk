import NetProofs.Lemmas.Calls.Base

/-! # Net's error for options the stack refused -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace NetCalls

/-- Net's error for a TCP socket's options the stack refused. -/
def tcpSettingsError : sockets.tcp.OptionsError → fictionet_net.net.error.Error
  | .InvalidHandle => .InvalidHandle
  | .InvalidOption => .InvalidOption

/-- Net's error for a UDP socket's options the stack refused. -/
def udpSettingsError : sockets.udp.UdpOptionsError → fictionet_net.net.error.Error
  | .InvalidHandle => .InvalidHandle
  | .InvalidOption => .InvalidOption

theorem tcpSettingsError_eq (e : sockets.tcp.OptionsError) :
    core.convert.IntoFrom.into fictionet_net.net.error.Error.Insts.CoreConvertFromOptionsError e =
      ok (tcpSettingsError e) := by
  cases e <;> rfl

theorem udpSettingsError_eq (e : sockets.udp.UdpOptionsError) :
    core.convert.IntoFrom.into fictionet_net.net.error.Error.Insts.CoreConvertFromUdpOptionsError e =
      ok (udpSettingsError e) := by
  cases e <;> rfl

end NetCalls

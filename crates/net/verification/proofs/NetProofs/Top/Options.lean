import NetProofs.Acceptance.Options
import StackProofs.Top.Accept.IpOptionsMade

/-! # The settings of a socket are what their names say -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackAccept (newTcpOptions)

set_option autoImplicit false

namespace NetAccept

private theorem new_tcp_options : sockets.tcp.TcpOptions.new = ok newTcpOptions := by
  unfold sockets.tcp.TcpOptions.new sockets.tcp.Settings.options
  simp [sockets.tcp.Settings.NEW, sockets.tcp.Settings.OPENED, sockets.tcp.user_timeout,
    sockets.tcp.duration_or_none, core.time.Duration.from_millis, newTcpOptions]

theorem native_options_meet : OptionsAreAsNamed := by
  constructor
  case tcp => exact new_tcp_options
  case newIpOptions => exact StackAccept.new_ipOptions
  case ipOptionBytes => exact fun _ => StackAccept.ipOptions_bytes
  all_goals intros; rfl

#print axioms native_options_meet

end NetAccept

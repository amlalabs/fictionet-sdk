import NetProofs.Acceptance.Options
import StackProofs.Lemmas.TimeConstructors

/-! # The settings of a socket are what their names say -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackAccept (newTcpOptions)

set_option autoImplicit false

namespace NetAccept

private theorem new_tcp_options : sockets.tcp.TcpOptions.new = ok newTcpOptions := by
  obtain ⟨⟨micros⟩, made, value⟩ := StackTime.duration_from_millis_whole (millis := 10#u64) (by scalar_tac)
  obtain rfl : micros = 10000#u64 := UScalar.eq_of_val_eq value
  unfold sockets.tcp.TcpOptions.new sockets.tcp.Settings.options
  simp [sockets.tcp.Settings.NEW, sockets.tcp.Settings.OPENED, sockets.tcp.user_timeout,
    sockets.tcp.duration_or_none, made, newTcpOptions]

theorem native_options_meet : OptionsAreAsNamed := by
  constructor
  case tcp => exact new_tcp_options
  all_goals intros; rfl

#print axioms native_options_meet

end NetAccept

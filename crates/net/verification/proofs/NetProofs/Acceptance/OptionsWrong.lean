import NetProofs.Acceptance.Options

/-! # Wrong settings do not meet the statement

* `deafNagle`: the setter `nagle` leaves the value as it was.
* `forgets`: the setter `tos` starts from new settings, so an earlier setting is lost.
* `noDelay`: a new value answers each segment at once. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackAccept (newTcpOptions)

set_option autoImplicit false

namespace NetAccept.OptionsWrong

def deafNagle : OptionCalls := { nativeOptions with nagle := fun o _ => ok o }
def forgets : OptionCalls := { nativeOptions with tos := fun _ tos => ok { newTcpOptions with tos } }
def noDelay : OptionCalls := { nativeOptions with tcp := ok { newTcpOptions with ack_delay := none } }

theorem deafNagle_refuted : ¬ OptionsMeet deafNagle := fun meets =>
  absurd (congrArg sockets.tcp.TcpOptions.nagle_enabled (Result.ok_injective (meets.nagle newTcpOptions false))) (by decide)

theorem forgets_refuted : ¬ OptionsMeet forgets := fun meets =>
  absurd (congrArg sockets.tcp.TcpOptions.nagle_enabled
    (Result.ok_injective (meets.tos { newTcpOptions with nagle_enabled := false } 0#u8))) (by decide)

theorem noDelay_refuted : ¬ OptionsMeet noDelay := fun meets => by
  cases congrArg sockets.tcp.TcpOptions.ack_delay (Result.ok_injective meets.tcp)

#print axioms deafNagle_refuted
#print axioms forgets_refuted
#print axioms noDelay_refuted

end NetAccept.OptionsWrong

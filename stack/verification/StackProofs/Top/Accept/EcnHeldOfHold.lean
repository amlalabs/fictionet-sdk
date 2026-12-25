import StackProofs.Acceptance.Sent
import TcpLayer.Top.Wake.EchoHold

/-! # The hold after an ECN-Echo, in the words of the text

TCP's Top says of the log that an echo holds sending until a time (`EchoHoldsUntil`). `ecnHeld_of_hold` gives `EcnHeld`: the
timeout after the echo is the same term in both. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

/-- The timeout in whole milliseconds is the same term in the text and in TCP's Top. -/
theorem wholeRto_eq (p : RtoProfile) (a : Agreed)
    (tr : List (Entry fictionet_interface_datagrams.IcmpMessage)) :
    wholeRto p a tr = TcpLayerRtoWhole.wholeRto p a tr := by
  unfold wholeRto TcpLayerRtoWhole.wholeRto
  congr 1
  funext whole ⟨before, e⟩
  cases e with
  | rtt t sample => dsimp only; cases (rtoAfter p a (before ++ [.rtt t sample])).estimate <;> rfl
  | _ => rfl

theorem ecnHeld_of_hold {a : Agreed} {log : List (Entry fictionet_interface_datagrams.IcmpMessage)} {now : Nat}
    {ends : Rat} (held : TcpLayerEcnEcho.EchoHoldsUntil tcpEndpointConfig.rto a log ends) (soon : now < ends + 2) :
    EcnHeld a log now := by
  obtain ⟨i, x, m, at_, echo, bound, none_⟩ := held
  refine ⟨i, x, m, at_, echo, ?_, fun k t after is => ?_⟩
  · rw [wholeRto_eq]; linarith
  · rw [none_ k after] at is; cases is

end StackAccept

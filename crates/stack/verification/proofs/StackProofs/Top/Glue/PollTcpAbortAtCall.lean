import StackProofs.Top.Glue.PollTcpTableRan

/-! # The host call an ABORT at a place is -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}

/-- It names the place, and is taken or refused. -/
theorem tcpAbortAtCall_answered {host : Tcp TM B G C O} {now : U64} {at_ : Usize}
    {call : TcpSettleCall × TcpSettleAnswer} (asked : tcpAbortAtCall tcp host now at_ = ok call) :
    ∃ number ans, call = (.inl (.Abort ⟨at_, number⟩, tcpNoOctets), .inl (ans, [])) ∧
      (ans = .Taken ∨ ∃ e, ans = .Refused e) := by
  unfold tcpAbortAtCall at asked
  obtain ⟨place, _, asked⟩ := Library.bind_ok_inv asked
  obtain ⟨said, _, asked⟩ := Library.bind_ok_inv asked
  obtain rfl := Library.ok_inj asked
  refine ⟨_, _, by rw [← tcpPlaceName_at], ?_⟩
  unfold TcpEffect.abortSaid
  split <;> simp

end StackGlue.Poll

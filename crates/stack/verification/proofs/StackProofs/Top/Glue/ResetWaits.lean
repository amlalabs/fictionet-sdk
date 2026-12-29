import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollReplyReoffer
import StackProofs.Top.Glue.Settles
import TcpLayer.Top.Wake.OwedRequest

/-! # A reset that the layers below put off is put off again

TCP asks for the same packet each time it offers the reset it owes, and drops the reset on any refusal. So a reset still owed
was answered `Later` when it was put off. Nothing that the answer reads has changed since, or TCP was told
(`ResetWaits.untold`), so IP or Link answers `Later` again (`ResetWaits.now`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {start a b : stackOn! p.link p.R p.MB} {owed : fictionet_layer_tcp.Owed}

/-- At `start` the layers below put the reset off. -/
structure ResetPutOffAt (start : stackOn! p.link p.R p.MB) (owed : fictionet_layer_tcp.Owed) : Prop where
  lower : ∃ m : PublicModel p, LowerAt m (unlimitedStack start)
  routes : IpRoutesNow start
  waits : ∃ request, TcpTop.OwedRequest owed request ∧ ReplyWaitsBelow start request

/-- The reset was put off, and nothing below ended since; or Link has yet to tell IP what ended, and then TCP hears of it. -/
def ResetWaits (a : stackOn! p.link p.R p.MB) (owed : fictionet_layer_tcp.Owed) : Prop :=
  0 < a.link.owed_up_len.val ∨ ∃ start, ResetPutOffAt start owed ∧ Settles start a

theorem ResetWaits.untold (waits : ResetWaits a owed) (untold : Untold a b) : ResetWaits b owed :=
  waits.imp untold.link.notices fun ⟨start, put, held⟩ => ⟨start, put, untold.settles held⟩

/-- **Once Link has told IP all**, the layers below answer the reset `Later`. -/
theorem ResetWaits.now {n : PublicModel p} (waits : ResetWaits a owed) (told : a.link.owed_up_len.val = 0)
    (lower : LowerAt n (unlimitedStack a)) (routes : IpRoutesNow a)
    (source : match owed.ends.network with
      | .V4 source _ => source ≠ 0#u32
      | .V6 source _ => source ≠ 0#u128) :
    ∃ request, TcpTop.OwedRequest owed request ∧ ReplyWaitsBelow a request := by
  obtain owes | ⟨start, ⟨⟨_, before⟩, old, request, asks, waits⟩, held⟩ := waits
  · exact absurd told owes.ne'
  refine ⟨request, asks, before.reoffer_waiting_reply lower old routes held.clock held.hops held.six held.family held.later
    asks.short (asks.source source) waits⟩

#print axioms ResetWaits.untold
#print axioms ResetWaits.now

end StackGlue.Poll

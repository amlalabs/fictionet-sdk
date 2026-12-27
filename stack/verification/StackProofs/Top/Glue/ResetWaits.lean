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

variable {p : PublicProfile} {start a b : Stack p.R p.MB} {owed : fictionet_layer_tcp.Owed}

/-- At `start` the layers below put the reset off. -/
structure ResetPutOffAt (start : Stack p.R p.MB) (owed : fictionet_layer_tcp.Owed) : Prop where
  lower : ∃ m : PublicModel p, LowerAt m (unlimitedStack start)
  routes : IpRoutesNow start
  waits : ∃ request, TcpTop.OwedRequest owed request ∧ ReplyWaitsBelow start request

/-- The reset was put off, and nothing below ended since; or Link has yet to tell IP what ended, and then TCP hears of it. -/
def ResetWaits (a : Stack p.R p.MB) (owed : fictionet_layer_tcp.Owed) : Prop :=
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
    asks.short ?_ waits⟩
  have ends := asks.ends
  cases network : owed.ends.network with
  | V4 =>
    rw [network] at source ends
    have ⟨from_, to_⟩ := Library.ok_pair_inj ((TcpEffect.addresses_of_v4 _ _).symm.trans ends)
    rw [← to_]
    exact ⟨_, from_.symm, by rwa [AddressOctets.u32_from_to]⟩
  | V6 =>
    rw [network] at source ends
    have ⟨from_, to_⟩ := Library.ok_pair_inj ((TcpEffect.addresses_of_v6 _ _).symm.trans ends)
    rw [← to_]
    exact ⟨_, from_.symm, by rwa [AddressOctets.u128_from_to]⟩

#print axioms ResetWaits.untold
#print axioms ResetWaits.now

end StackGlue.Poll

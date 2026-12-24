import StackProofs.Top.Glue.PollPublicPollJoinParts

/-! # A log of UDP that only refuses datagrams for their size

A sync that starts with no refusal owed hands up no other report: each datagram that leaves its queue no longer fits
the sizes the sync brings. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- One item of the report of a datagram that no longer fits: the report by itself, or the pull that asks for it and
its answer. -/
inductive UdpUnfitItem : PublicUdpHistoryItem → Prop
  | told : UdpUnfitItem (.up (.record (.Sent (.Refused .DoesNotFit))))
  | pull : UdpUnfitItem (.above (.call (.inl (.inr ()))))
  | pulled : UdpUnfitItem (.up (.answer (.inl (.inr (.Up (.Sent (.Refused .DoesNotFit)))))))

/-- UDP took no datagram, and all that passed its sides is such reports. -/
structure UdpUnfitLog (log : PublicUdpLog) : Prop where
  sends : log.sends = []
  passed : ∃ crossed, PublicUdpCrossing log crossed ∧ ∀ e ∈ crossed, UdpUnfitItem e

theorem UdpUnfitLog.nil : UdpUnfitLog [] := ⟨rfl, [], .nil, List.forall_mem_nil _⟩

theorem UdpUnfitLog.append {log more : PublicUdpLog} (first : UdpUnfitLog log) (next : UdpUnfitLog more) :
    UdpUnfitLog (log ++ more) := by
  obtain ⟨a, crossedA, unfitA⟩ := first.passed
  obtain ⟨b, crossedB, unfitB⟩ := next.passed
  exact ⟨by rw [PublicUdpLog.sends_append, first.sends, next.sends]; rfl, a ++ b, crossedA.append crossedB,
    List.forall_mem_append.mpr ⟨unfitA, unfitB⟩⟩

end StackGlue.Poll

import RestsOnFoundations
import StackAcceptance.IpRunsWrong
import StackProofs.Acceptance.MessagesLost
import StackProofs.Acceptance.PlacesAsked

/-! The stacks that lose an ICMP message with no right to, and what the rules say where the allocator refused nothing. Each
theorem rests on Lean's foundations alone (`RestsOnFoundations`). -/

#rests_on_foundations
  Machines.Storage.Reaches.same_gain
  StackAccept.one_for_one
  StackAccept.without_asking
  StackAccept.none_on_fixed_memory
  StackAccept.no_refusal_no_loss
  StackAccept.on_an_old_refusal
  StackAccept.asks_too_much
  StackAccept.time_exceeded_with_room
  StackDifftest.ip_layer_places
  StackDifftest.ip_layer_refuses

#rests_on_foundations
  StackAcceptance.IpRuns.wrong_without_asking
  StackAcceptance.IpRuns.wrong_on_an_old_refusal
  StackAcceptance.IpRuns.wrong_asks_too_much
  StackAcceptance.IpRuns.wrong_time_exceeded

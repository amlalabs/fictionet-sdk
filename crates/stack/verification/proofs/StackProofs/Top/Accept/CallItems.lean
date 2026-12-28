import StackProofs.Top.Accept.UdpItemsCrossed
import StackProofs.Top.Glue.PollNetTraceHandsUp

/-! # The items of what UDP logged in one call

`UdpItemsOf` reads the items of the text's records off a log of the model. The step the native code of a call
made (`PublicCall.Saw`) logs at UDP a piece that has items by itself: a poll by its steps, each of which
logged what crossed UDP's sides in it (`PublicPollQuiet.udpCrossed`), and every other call by what `Saw` names. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerTop

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- The items of a run of the model's own items. -/
theorem UdpItemsOf.of_items (items : List PublicUdpHistoryItem) :
    UdpItemsOf (items.map .model) (items.map .ordinary) := by
  induction items using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton _ item ih => simpa using ih.model item

/-- What a call on the UDP table logged has the call's items. -/
theorem UdpItemsOf.of_ran {p : PublicProfile} (run : List RetainedUdpEvent) (items : List UdpPullHistoryItem) :
    UdpItemsOf (PublicObservation.udps (udpRanSeen (p := p) run items))
      ((items.map PublicUdpHistoryItem.layerEvent).map .ordinary) := by
  rw [(udpRan_seen_udp (p := p) run items).2]
  simpa [Function.comp_def] using UdpItemsOf.of_items (items.map PublicUdpHistoryItem.layerEvent)

/-- What UDP logged in the step the native code of a call made has its items. -/
theorem call_items {p : PublicProfile} {before after : p.State} {call : PublicCall p before after}
    {m next : PublicModel p} {seen : List (PublicObservation p)} (saw : call.Saw m next seen) :
    ∃ items, UdpItemsOf (PublicObservation.udps seen) items := by
  cases saw with
  | nothing | receiveLimit => exact ⟨[], .nil⟩
  | tcp => exact ⟨[], by rw [tcpRanSeen_udps]; exact .nil⟩
  | poll _ _ _ _ _ quiet =>
    obtain ⟨_, crossed⟩ := quiet.udpCrossed
    obtain ⟨items, read, _⟩ := UdpItemsOf.of_crossing crossed
    exact ⟨items, read⟩
  | taken _ _ _ gave tells =>
    obtain ⟨_, crossed, _⟩ := (gave.transports tells.kept.transports).udpErrors
    obtain ⟨items, read, _⟩ := UdpItemsOf.of_crossing crossed
    exact ⟨items, read⟩
  | udp _ _ record => cases record <;> exact ⟨_, .of_ran _ _⟩
  | made _ _ _ _ named =>
    rcases named.step with ⟨_, _, _, _, _, _, _, settings, step, rfl⟩ | ⟨_, run, added, _, _, events, _, _, rfl⟩
    · obtain ⟨-, run, items, rfl⟩ := step.udpRan
      rw [PublicObservation.udps_append]
      exact ⟨_, settings.2.2.2.2.2.2.items.append (.of_ran run items)⟩
    · obtain ⟨items, read, _⟩ := UdpItemsOf.of_crossing (events.crossed (PublicUdpCrossing.nil (old := [])))
      exact ⟨items, by rw [(udpSendSeen_udp run added).2]; simpa using read⟩
  | setting _ _ _ _ named => exact ⟨[], named.quiet.udpSilent.items⟩

#print axioms call_items

end StackAccept

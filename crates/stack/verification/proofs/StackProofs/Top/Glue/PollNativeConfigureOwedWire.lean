import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollNativePublicConfigure
import StackProofs.Top.Glue.PollNativeConfigureGateway

/-! The wire record of each queued occurrence retained by native configuration. -/

open Aeneas Aeneas.Std fictionet_core fictionet_stack IpLayerWire IpLayerQueue IpLayerDropTo
open _root_.Ip.Calls (IpMemory)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- The stored hop can change during a recheck. These are the occurrence fields
that stay with the message. -/
def owedOccurrenceWire {Id : Type} (entry : Id × StackBoundary.Frame) :
    Id × List UInt8 × Nat :=
  (entry.1, entry.2.bytes, entry.2.tos)

theorem nativeOwedSurvivors_wire_sublist {Id : Type}
    (pick : StackBoundary.Frame → Option fictionet_core.addresses.Address)
    (pending : List (Id × StackBoundary.Frame)) :
    ((nativeOwedSurvivors pick pending).map owedOccurrenceWire).Sublist
      (pending.map owedOccurrenceWire) := by
  induction pending with
  | nil => exact .slnil
  | cons entry rest ih =>
    obtain ⟨id, frame⟩ := entry
    cases selected : pick frame with
    | none =>
      simp only [nativeOwedSurvivors, List.filterMap_cons, selected, Option.map_none, List.map_cons]
        at ih ⊢
      exact .cons _ ih
    | some hop =>
      simp only [nativeOwedSurvivors, List.filterMap_cons, selected, Option.map_some, List.map_cons]
        at ih ⊢
      exact .cons_cons _ ih

/-- The actual returned ring preserves the wire bytes, TOS and relative
order of all surviving occurrences after either configuration mode. -/
theorem NativeInterfaceConfigureRun.owed_wire_order {Id : Type}
    {before after : ifaceOn! lm im} {requested : iface.Addressing}
    {deferred accepted : Bool}
    (step : NativeInterfaceConfigureRun before after requested deferred accepted)
    (laws : MemLaws (ipMem im)) (pending : List (Id × StackBoundary.Frame))
    (owed : Owes (ipMem im) before.stack.ip.host.icmp (pending.map Prod.snd))
    (countBound : before.stack.ip.host.icmp.count.val + before.stack.ip.host.icmp.count.val ≤ Usize.max) :
    ∃ survivors : List (Id × StackBoundary.Frame), Owes (ipMem im) after.stack.ip.host.icmp (survivors.map Prod.snd) ∧
      (survivors.map owedOccurrenceWire).Sublist (pending.map owedOccurrenceWire) := by
  obtain ⟨survivors, final, actual⟩ := step.owed laws pending owed countBound
  refine ⟨survivors, final, ?_⟩
  cases accepted with
  | false =>
    change survivors = pending at actual
    rw [actual]
  | true =>
    obtain ⟨stages, _, v6pass⟩ := actual
    have v4order := nativeOwedSurvivors_wire_sublist
      (nativeObservedHop (ipMem im) stages.gw.kept .V4
        (core.cmp.impls.OrdU64.max before.stack.last_now stages.gw.kept.now)) pending
    rcases v6pass with ⟨_, same⟩ | ⟨routed, _, _, _, _, _, same⟩
    · rw [same]
      exact v4order
    · rw [same]
      exact (nativeOwedSurvivors_wire_sublist
        (nativeObservedHop (ipMem im) routed .V6
          (core.cmp.impls.OrdU64.max before.stack.last_now routed.now)) _).trans v4order

end StackGlue.Poll

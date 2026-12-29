import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollNativeConfigureOwedWire
import StackProofs.Top.Glue.PollNativeConfigureGateway

/-! Exact stable-ID readback across the native configuration rechecks. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerWire IpLayerQueue IpLayerDropTo
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- The actual check for one old occurrence changes only its next hop. -/
def recheckedOwedFrame (pick : StackBoundary.Frame → Option addresses.Address)
    (frame : StackBoundary.Frame) : Option StackBoundary.Frame :=
  (pick frame).map fun hop => { frame with nextHop := addrOf hop }

theorem nativeOwedSurvivors_ids_sublist {Id : Type}
    (pick : StackBoundary.Frame → Option addresses.Address) (pending : List (Id × StackBoundary.Frame)) :
    ((nativeOwedSurvivors pick pending).map Prod.fst).Sublist (pending.map Prod.fst) := by
  simpa only [List.map_map, Function.comp_def, owedOccurrenceWire] using
    (nativeOwedSurvivors_wire_sublist pick pending).map Prod.fst

/-- Stable identity selects the frame before any recheck, including when two
queued frames have identical bytes. A rejected occurrence cannot be replaced
by another occurrence in the tail. -/
theorem nativeOwedSurvivors_lookup {Id : Type} [BEq Id] [LawfulBEq Id]
    (pick : StackBoundary.Frame → Option addresses.Address) (pending : List (Id × StackBoundary.Frame))
    (unique : (pending.map Prod.fst).Nodup) (id : Id) :
    (nativeOwedSurvivors pick pending).lookup id =
      (pending.lookup id).bind (recheckedOwedFrame pick) := by
  induction pending with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨key, frame⟩ := entry
    obtain ⟨fresh, restUnique⟩ := List.nodup_cons.mp unique
    have tailLookup := ih restUnique
    by_cases same : id = key
    · subst id
      have noKey : key ∉ (nativeOwedSurvivors pick rest).map Prod.fst :=
        fun found => fresh ((nativeOwedSurvivors_ids_sublist pick rest).subset found)
      have missing : (nativeOwedSurvivors pick rest).lookup key = none :=
        List.lookup_eq_none_iff.mpr fun entry present => by
          have differs : key ≠ entry.1 := fun eq =>
            noKey (List.mem_map.mpr ⟨entry, present, eq.symm⟩)
          simpa using differs
      cases selected : pick frame with
      | none =>
        simpa only [nativeOwedSurvivors, List.filterMap_cons, selected, Option.map_none,
          List.lookup_cons_self, Option.bind_some, recheckedOwedFrame] using missing
      | some hop =>
        simp only [nativeOwedSurvivors, List.filterMap_cons, selected, Option.map_some,
          List.lookup_cons_self, Option.bind_some, recheckedOwedFrame]
    · have differs : (id == key) = false := by simpa using same
      cases selected : pick frame <;>
        simpa only [nativeOwedSurvivors, List.filterMap_cons, selected, Option.map_none,
          Option.map_some, List.lookup_cons, differs, Bool.false_eq_true, ite_false] using tailLookup

/-- A native configure call reads back a queue whose original IDs follow the
two physical passes. Constancy of the bytes does not affect either lookup. -/
theorem NativeInterfaceConfigureRun.owed_lookup {Id : Type} [BEq Id] [LawfulBEq Id]
    {before after : ifaceOn! lm im} {requested : iface.Addressing}
    {deferred accepted : Bool} (step : NativeInterfaceConfigureRun before after requested deferred accepted)
    (laws : MemLaws (ipMem im)) (pending : List (Id × StackBoundary.Frame))
    (owed : Owes (ipMem im) before.stack.ip.host.icmp (pending.map Prod.snd))
    (countBound : before.stack.ip.host.icmp.count.val + before.stack.ip.host.icmp.count.val ≤ Usize.max)
    (unique : (pending.map Prod.fst).Nodup) :
    ∃ survivors : List (Id × StackBoundary.Frame),
      Owes (ipMem im) after.stack.ip.host.icmp (survivors.map Prod.snd) ∧
      (survivors.map owedOccurrenceWire).Sublist (pending.map owedOccurrenceWire) ∧
      if accepted then
        ∃ stages : NativeStackConfigureStages (clocked before.stack) requested.v4 requested.n4
            requested.v6 requested.n6 requested.routing after.stack,
        let v4 := nativeObservedHop (ipMem im) stages.gw.kept .V4
          (core.cmp.impls.OrdU64.max before.stack.last_now stages.gw.kept.now)
        Owes (ipMem im) stages.gatewaySet.host.icmp ((nativeOwedSurvivors v4 pending).map Prod.snd) ∧
        ((stages.gatewaySet.host.icmp.len = 0#usize ∧
            ∀ id, survivors.lookup id = (pending.lookup id).bind (recheckedOwedFrame v4)) ∨
          ∃ routed rechecked : StackDifftest.StackHost im,
            routed.icmp = stages.gatewaySet.host.icmp ∧ routed.icmp.len ≠ 0#usize ∧
            Host.revalidate_owed (ipMem im) routed before.stack.last_now .V6 = ok rechecked ∧
            after.stack.ip.host.icmp = rechecked.icmp ∧
            let v6 := nativeObservedHop (ipMem im) routed .V6
              (core.cmp.impls.OrdU64.max before.stack.last_now routed.now)
            ∀ id, survivors.lookup id =
              ((pending.lookup id).bind (recheckedOwedFrame v4)).bind (recheckedOwedFrame v6))
      else survivors = pending := by
  obtain ⟨survivors, returned, observed⟩ := step.owed laws pending owed countBound
  cases accepted with
  | false =>
    change survivors = pending at observed
    exact ⟨survivors, returned, observed ▸ .refl _, observed⟩
  | true =>
    obtain ⟨stages, checkedV4, rechecked⟩ := observed
    let v4 := nativeObservedHop (ipMem im) stages.gw.kept .V4
      (core.cmp.impls.OrdU64.max before.stack.last_now stages.gw.kept.now)
    have wire := nativeOwedSurvivors_wire_sublist v4 pending
    have readV4 := nativeOwedSurvivors_lookup v4 pending unique
    rcases rechecked with ⟨empty, same⟩ | ⟨routed, checked, ring, nonempty, run, final, same⟩
    · refine ⟨survivors, returned, ?_, stages, checkedV4, Or.inl ⟨empty, ?_⟩⟩
      · rw [same]
        exact wire
      · intro id
        rw [same]
        exact readV4 id
    · let v6 := nativeObservedHop (ipMem im) routed .V6
        (core.cmp.impls.OrdU64.max before.stack.last_now routed.now)
      refine ⟨survivors, returned, ?_, stages, checkedV4, Or.inr ⟨routed, checked, ring, nonempty, run, final, ?_⟩⟩
      · rw [same]
        exact (nativeOwedSurvivors_wire_sublist v6 (nativeOwedSurvivors v4 pending)).trans wire
      · dsimp only
        intro id
        have survivorsUnique := (nativeOwedSurvivors_ids_sublist v4 pending).nodup unique
        rw [same]
        change (nativeOwedSurvivors v6 (nativeOwedSurvivors v4 pending)).lookup id = _
        rw [nativeOwedSurvivors_lookup _ _ survivorsUnique, readV4]

end StackGlue.Poll

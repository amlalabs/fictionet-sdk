import StackProofs.Top.Glue.PollPublicInterfaceSettersNeighbourReads
import StackProofs.Top.Glue.PollEntryBareIpConfigRel

/-! # What the public neighbour call leaves as it was, and bare IP -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace StackGlue.Poll

attribute [local instance] LinkLayerArp.instDecidableEqKept_linkLayer

variable {R MB : Usize}

private theorem stack_learned {before after : Stack R MB} {address : U32} {mac : Std.Array U8 6#usize}
    (ready : NeighbourTableReady before.link) (ran : Stack.learn_neighbour4 before address mac = ok after) :
    after = { before with link := after.link } ∧
      NeighbourLearned before.link before.last_now address mac after.link := by
  unfold Stack.learn_neighbour4 at ran
  obtain ⟨⟨merged, link⟩, learned, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  exact ⟨rfl, neighbourLearned_of_run ready learned⟩

/-- What the call leaves: everything but the ARP table, its used count and its hint. So the lower
wake does not move, the Link still waits as it did, and a datagram that waits for this neighbour
is not released by the call (#550). An open lookup of another address goes on as it was. -/
theorem stack_learn_neighbour4_waits {before after : Stack R MB} {address : U32}
    {mac : Std.Array U8 6#usize} (ready : NeighbourTableReady before.link)
    (ran : Stack.learn_neighbour4 before address mac = ok after) :
    after = { before with link := { before.link with
        neighbours := after.link.neighbours
        neighbours_used := after.link.neighbours_used
        neighbour_hint := after.link.neighbour_hint } } ∧
      Stack.lower_wake after = Stack.lower_wake before ∧
      ∀ i row, i < 8 → before.link.neighbours.val[i]? = some row → row.kept = .Unresolved →
        row.address ≠ address → after.link.neighbours.val[i]? = some row := by
  obtain ⟨same, learned⟩ := stack_learned ready ran
  refine ⟨by rw [← learned.frame]; exact same, by rw [same]; exact learned.keeps_wake, ?_⟩
  intro i row low read unresolved other
  have elsewhere : ∀ {j : Usize} {old new : Neighbour}, before.link.neighbours.val[j.val]? = some old →
      (old.kept ≠ .Unresolved ∨ old.address = address) → NeighbourWritten before.link j new after.link →
      after.link.neighbours.val[i]? = some row := by
    intro j old new at_ why written
    rw [written.rows, List.getElem?_set_ne, read]
    rintro rfl
    cases at_.symm.trans read
    exact why.elim (fun no => no unresolved) other
  clear same ran
  generalize after.link = out at learned elsewhere
  cases learned with
  | group | locked | full => exact read
  | merged _ at_ _ named _ _ written => exact elsewhere at_ (.inr named) written
  | renewed _ at_ _ named _ written => exact elsewhere at_ (.inr named) written
  | added _ _ chosen written =>
    obtain ⟨j, post⟩ := place_for_spec before.link before.last_now .Peer
    cases Library.ok_inj (post.run.symm.trans chosen)
    obtain ⟨old, at_, why⟩ := post.found written.place
    refine elsewhere at_ (.inl ?_) written
    intro unresolved
    rcases why with (⟨empty, _⟩ | again) | peer | ⟨ours, _⟩
    · rw [unresolved] at empty; cases empty
    · unfold ArpSlotReusable at again; simp [unresolved] at again
    · unfold givesWay at peer; simp [unresolved] at peer
    · cases ours

/-- On bare IP the call writes a row all the same, and the present relation has no place for it. -/
theorem bare_ip_learn_neighbour4_no_relation {before after : Stack R MB} {address : U32}
    {mac : Std.Array U8 6#usize} (ready : NeighbourTableReady before.link)
    (ran : Stack.learn_neighbour4 before address mac = ok after) (wrote : after ≠ before)
    (c₀ : _root_.Link.Calls.Config) (l : List LinkConfigEv) (h : LinkCrossed) :
    ¬ BareIpConfigRel c₀ after.link l h := by
  obtain ⟨same, learned⟩ := stack_learned ready ran
  rintro ⟨cs, body⟩
  have none_ := congrArg UScalar.val body.unused
  have used : ∀ {j : Usize} {new : Neighbour}, NeighbourWritten before.link j new after.link → False :=
    fun written => by
      have := written.used
      have zero : (0#usize : Usize).val = 0 := rfl
      omega
  have kept : after.link = before.link → False := fun eq => wrote (by rw [same, eq])
  generalize after.link = out at learned used kept
  cases learned with
  | group | locked | full => exact kept rfl
  | merged _ _ _ _ _ _ written => exact used written
  | renewed _ _ _ _ _ written => exact used written
  | added _ _ _ written => exact used written

#print axioms stack_learn_neighbour4_waits
#print axioms bare_ip_learn_neighbour4_no_relation

end StackGlue.Poll

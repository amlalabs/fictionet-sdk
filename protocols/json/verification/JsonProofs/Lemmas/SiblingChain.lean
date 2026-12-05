module

public import JsonProofs.Lemmas.MemberInvariant

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

def firstSiblingSlot (slots : List Usize) : Usize := slots.head?.getD NO_NODE

def lastSiblingSlot (slots : List Usize) : Usize := slots.getLast?.getD NO_NODE

/-- A finite path following the sibling pointers stored in the index. -/
inductive SiblingChain {capacity : Usize} (index : parse.Index capacity) : Usize → List Usize → Prop where
  | empty : SiblingChain index NO_NODE []
  | child (present : slot ≠ NO_NODE) (read : readNode index slot = ok node)
      (tail : SiblingChain index node.next slots) : SiblingChain index slot (slot :: slots)

theorem SiblingChain.first_eq {capacity : Usize} {index : parse.Index capacity}
    (chain : SiblingChain index first slots) : first = firstSiblingSlot slots := by
  cases chain <;> rfl

theorem SiblingChain.unique {capacity : Usize} {index : parse.Index capacity}
    (left : SiblingChain index first slots) (right : SiblingChain index first others) : slots = others := by
  induction left generalizing others with
  | empty =>
    cases right with
    | empty => rfl
    | child present _ _ => exact (present rfl).elim
  | child present read _ ih =>
    cases right with
    | empty => exact (present rfl).elim
    | child _ found tail =>
      have same := ok_injective (read.symm.trans found)
      subst_vars
      rw [ih tail]

theorem SiblingChain.transport {capacity : Usize} {index next : parse.Index capacity}
    (chain : SiblingChain index first slots)
    (frame : ∀ current ∈ slots, ∀ node, readNode index current = ok node →
      ∃ changed, readNode next current = ok changed ∧ changed.next = node.next) :
    SiblingChain next first slots := by
  induction chain with
  | empty => exact .empty
  | @child current node slots present read tail ih =>
    obtain ⟨changed, found, same⟩ := frame current (by simp) node read
    exact .child present found (same ▸ ih (fun slot member => frame slot (List.mem_cons_of_mem _ member)))

theorem SiblingChain.last_read {capacity : Usize} {index : parse.Index capacity}
    (chain : SiblingChain index first slots) (nonempty : slots ≠ []) :
    ∃ node, readNode index (lastSiblingSlot slots) = ok node ∧ node.next = NO_NODE := by
  induction chain with
  | empty => exact (nonempty rfl).elim
  | @child current node slots present read tail ih =>
    by_cases empty : slots = []
    · subst slots
      exact ⟨node, read, tail.first_eq⟩
    · obtain ⟨last, found, terminal⟩ := ih empty
      have same : lastSiblingSlot (current :: slots) = lastSiblingSlot slots := by
        cases slots with
        | nil => contradiction
        | cons a b => rfl
      exact ⟨last, same ▸ found, terminal⟩

/-- The existing tail links to a newly allocated slot and the new slot
terminates the chain. Older siblings retain their relative order. -/
theorem SiblingChain.append {capacity : Usize} {index next : parse.Index capacity}
    {first added : Usize} {slots : List Usize} {member : Node}
    (chain : SiblingChain index first slots) (present : added ≠ NO_NODE)
    (read : readNode next added = ok member) (terminal : member.next = NO_NODE)
    (ordered : slots.Pairwise (fun left right => left.val < right.val))
    (frame : ∀ current ∈ slots, ∀ node, readNode index current = ok node →
      ∃ changed, readNode next current = ok changed ∧ changed.next =
        if current = lastSiblingSlot slots then added else node.next) :
    SiblingChain next (firstSiblingSlot (slots ++ [added])) (slots ++ [added]) := by
  induction chain with
  | empty => exact .child present read (terminal ▸ .empty)
  | @child current node slots oldPresent found tail ih =>
    obtain ⟨beforeTail, tailOrder⟩ := List.pairwise_cons.mp ordered
    obtain ⟨changed, changedRead, changedNext⟩ := frame current (by simp) node found
    by_cases empty : slots = []
    · subst slots
      have new : SiblingChain next added [added] := .child present read (terminal ▸ .empty)
      have points : changed.next = added := by simpa [lastSiblingSlot] using changedNext
      exact .child oldPresent changedRead (points ▸ new)
    · have same : lastSiblingSlot (current :: slots) = lastSiblingSlot slots := by
        cases slots with
        | nil => contradiction
        | cons a b => rfl
      rw [same] at frame changedNext
      have lastIn : lastSiblingSlot slots ∈ slots := by
        rw [lastSiblingSlot, List.getLast?_eq_some_getLast empty]
        exact List.getLast_mem empty
      have distinct : current ≠ lastSiblingSlot slots := by
        intro equal
        have earlier := beforeTail _ lastIn
        rw [← equal] at earlier
        exact (Nat.lt_irrefl _ earlier)
      rw [ite_eq_right distinct] at changedNext
      have longer := ih tailOrder (fun slot inTail row located =>
        frame slot (List.mem_cons_of_mem _ inTail) row located)
      have firstSame : firstSiblingSlot (slots ++ [added]) = firstSiblingSlot slots := by
        cases slots with
        | nil => contradiction
        | cons _ _ => rfl
      have starts := (changedNext.trans tail.first_eq).trans firstSame.symm
      exact .child oldPresent changedRead (starts ▸ longer)

theorem MemberChain.sibling_chain {capacity : Usize} {index : parse.Index capacity} {input : Slice U8}
    (chain : MemberChain input index first members) : SiblingChain index first (members.map Prod.fst) := by
  induction chain with
  | empty => exact .empty
  | child present read _ _ _ tail => exact .child present read tail

end JsonProtoSpec.Runtime

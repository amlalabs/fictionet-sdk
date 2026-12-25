import LinkLayer.Inv.State.Invariant.Cooldown

/-! # The open rows count the requests on record

`ArpCounted`: an address with requests on record since its last answer or failure has an open row that sent as many.
`HoldEnds`: no place remembers a failure longer than the lookup in it takes. -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerState

/-- The row `row` counts the requests `attempts` for `address`, and names the time of the last. -/
structure RowCounts (row : Neighbour) (address : U32) (attempts : List (_root_.Link.Bytes × Nat)) : Prop where
  unresolved : row.kept = .Unresolved
  named : row.address = address
  enough : attempts.length ≤ row.sent.val
  latest : ∀ x ∈ attempts, ∃ last : U64, row.asked = .At last ∧ x.2 ≤ last.val

/-- An address with requests on record since its last failure has an open row that counts them. -/
def ArpCounted (rows : List Neighbour) (unanswered failed4 : List (_root_.Link.Bytes × Nat)) : Prop :=
  ∀ address : U32, arpAttempts unanswered failed4 (bytes4 address) = [] ∨
    ∃ row ∈ rows, RowCounts row address (arpAttempts unanswered failed4 (bytes4 address))

variable {rows next : List Neighbour} {unanswered failed4 unanswered' failed4' : List (_root_.Link.Bytes × Nat)}

/-- It lasts where each address has no more on record than it had, and the row that counts for it stays. -/
theorem ArpCounted.kept (counted : ArpCounted rows unanswered failed4)
    (step : ∀ address : U32, arpAttempts unanswered' failed4' (bytes4 address) = [] ∨
      (arpAttempts unanswered' failed4' (bytes4 address)).Sublist (arpAttempts unanswered failed4 (bytes4 address)) ∧
        ∀ row ∈ rows, row.kept = .Unresolved → row.address = address →
          ∃ after ∈ next, after.kept = row.kept ∧ after.address = row.address ∧ after.sent = row.sent ∧
            after.asked = row.asked) :
    ArpCounted next unanswered' failed4' := by
  intro address
  rcases step address with none_ | ⟨fewer, stays⟩
  · exact .inl none_
  · rcases counted address with none_ | ⟨row, member, counts⟩
    · exact .inl (List.sublist_nil.mp (none_ ▸ fewer))
    · obtain ⟨after, there, kept, named, sent, asked⟩ := stays row member counts.unresolved counts.named
      exact .inr ⟨after, there, {
        unresolved := kept.trans counts.unresolved
        named := named.trans counts.named
        enough := sent ▸ fewer.length_le.trans counts.enough
        latest := fun x found => asked ▸ counts.latest x (fewer.subset found) }⟩

/-- One row written: an unresolved one is written only as one that counts the same. -/
theorem ArpCounted.set (counted : ArpCounted rows unanswered failed4) {i : Nat} {old new : Neighbour}
    (here : rows[i]? = some old) (same : old.kept = .Unresolved → new.kept = old.kept ∧ new.address = old.address ∧
      new.sent = old.sent ∧ new.asked = old.asked) : ArpCounted (rows.set i new) unanswered failed4 := by
  refine counted.kept fun _ => .inr ⟨.refl _, fun row member unresolved _ => ?_⟩
  obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem member
  by_cases this : j = i
  · subst this
    obtain rfl := Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans here)
    exact ⟨new, List.mem_set inside new, same unresolved⟩
  · exact ⟨rows[j], List.mem_of_getElem? ((List.getElem?_set_ne (Ne.symm this)).trans (List.getElem?_eq_getElem inside)),
      rfl, rfl, rfl, rfl⟩

/-- A failure is remembered for no more than `hold` after `now`; and once a lookup in the same place has asked, for no
more than `hold` after its first request, for its requests are a second apart. -/
def HoldEnds (now hold : Nat) (row : Neighbour) : Prop :=
  row.failed.until.val ≤ now + hold ∧ (LinkEffect.isPending row.kept → 0 < row.sent.val → ∀ last : U64,
    row.asked = .At last → row.failed.until.val + (row.sent.val - 1) * 1000 ≤ last.val + hold)

end LinkLayerState

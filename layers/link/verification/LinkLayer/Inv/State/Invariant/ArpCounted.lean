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

theorem arpAttempts_nil {hop : _root_.Link.Bytes} (none_ : ∀ e ∈ unanswered, e.1 ≠ hop) :
    arpAttempts unanswered failed4 hop = [] :=
  List.filter_eq_nil_iff.mpr fun e member counted => none_ e member (of_decide_eq_true counted).1

/-- It lasts where each address has none on record any more, or as many as before and the row that counts them. -/
theorem ArpCounted.kept (counted : ArpCounted rows unanswered failed4)
    (step : ∀ address : U32, arpAttempts unanswered' failed4' (bytes4 address) = [] ∨
      arpAttempts unanswered' failed4' (bytes4 address) = arpAttempts unanswered failed4 (bytes4 address) ∧
        ∀ row ∈ rows, row.kept = .Unresolved → row.address = address →
          ∃ after ∈ next, after.kept = row.kept ∧ after.address = row.address ∧ after.sent = row.sent ∧
            after.asked = row.asked) :
    ArpCounted next unanswered' failed4' := by
  intro address
  rcases step address with none_ | ⟨same, stays⟩
  · exact .inl none_
  · rw [same]
    refine (counted address).imp_right fun ⟨row, member, counts⟩ => ?_
    obtain ⟨after, there, kept, named, sent, asked⟩ := stays row member counts.unresolved counts.named
    exact ⟨after, there, {
      unresolved := kept.trans counts.unresolved
      named := named.trans counts.named
      enough := sent ▸ counts.enough
      latest := asked ▸ counts.latest }⟩

/-- One row written: an unresolved one is written only as one that counts the same. -/
theorem ArpCounted.set (counted : ArpCounted rows unanswered failed4) {i : Nat} {old new : Neighbour}
    (here : rows[i]? = some old) (same : old.kept = .Unresolved → new.kept = old.kept ∧ new.address = old.address ∧
      new.sent = old.sent ∧ new.asked = old.asked) : ArpCounted (rows.set i new) unanswered failed4 := by
  refine counted.kept fun _ => .inr ⟨rfl, fun row member unresolved _ => ?_⟩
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

/-- One row written with the failure its place remembers, and with no request that the row before did not count. -/
theorem HoldEnds.set {now hold : Nat} (ends : ∀ row ∈ rows, HoldEnds now hold row) {i : Nat} {old new : Neighbour}
    (here : rows[i]? = some old) (failed : new.failed = old.failed)
    (same : LinkEffect.isPending new.kept → 0 < new.sent.val →
      LinkEffect.isPending old.kept ∧ new.sent = old.sent ∧ new.asked = old.asked) :
    ∀ row ∈ rows.set i new, HoldEnds now hold row := by
  intro row member
  rcases List.mem_or_eq_of_mem_set member with prior | rfl
  · exact ends row prior
  · obtain ⟨soon, spaced⟩ := ends old (List.mem_of_getElem? here)
    refine ⟨failed ▸ soon, fun pending counted => ?_⟩
    obtain ⟨was, sent, asked⟩ := same pending counted
    rw [failed, sent, asked]
    exact spaced was (sent ▸ counted)

end LinkLayerState

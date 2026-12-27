import LinkLayer.Effect.ForgetNeighbourHint
import LinkLayer.Effect.SetIpv4Broadcasts
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.ResCap.Helpers

/-! # The visits of `Link::set_ipv4_broadcasts`, one ARP row after the other

A visit writes one row, `visited`: the failure it remembers goes when its address became a broadcast, and
so does what the row holds when its own address did. The hint goes with the row. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkEffect

set_option autoImplicit false

namespace LinkLayerBroadcasts

open scoped Classical in
/-- What a visit leaves of `row`. -/
noncomputable def visited (cur : ArrayLink) (row : Neighbour) : Neighbour :=
  let remembers :=
    if Link.broadcast_hop4 Mem cur row.failed.address = ok true then { row with failed := NO_NEIGHBOUR.failed } else row
  if Link.broadcast_hop4 Mem cur row.address = ok true then clearedRow remembers cur.now else remembers

/-- The failure goes with its address, and only so. -/
theorem visited_failed (cur : ArrayLink) (row : Neighbour) :
    (Link.broadcast_hop4 Mem cur row.failed.address = ok true ∧ (visited cur row).failed = NO_NEIGHBOUR.failed) ∨
      (Link.broadcast_hop4 Mem cur row.failed.address ≠ ok true ∧ (visited cur row).failed = row.failed) := by
  unfold visited clearedRow
  by_cases failed : Link.broadcast_hop4 Mem cur row.failed.address = ok true
  · refine .inl ⟨failed, ?_⟩
    simp only [failed, ↓reduceIte]
    split
    · split <;> rfl
    · rfl
  · refine .inr ⟨failed, ?_⟩
    simp only [failed, ↓reduceIte]
    split
    · split <;> rfl
    · rfl

/-- The three forms of a visited row, but for the failure it remembers. -/
theorem visited_cases (cur : ArrayLink) (row : Neighbour) :
    (Link.broadcast_hop4 Mem cur row.address ≠ ok true ∧
      visited cur row = { row with failed := (visited cur row).failed }) ∨
    (Link.broadcast_hop4 Mem cur row.address = ok true ∧ (∀ t : U64, row.asked = .At t → t.val + 1000 ≤ cur.now.val) ∧
      visited cur row = emptiedRow { row with failed := (visited cur row).failed }) ∨
    (Link.broadcast_hop4 Mem cur row.address = ok true ∧ (∃ t : U64, row.asked = .At t ∧ cur.now.val < t.val + 1000) ∧
      visited cur row =
        { row with kept := .Resolved, «until» := cur.now, want := .No, failed := (visited cur row).failed }) := by
  classical
  have whole : ∃ failed, visited cur row =
      if Link.broadcast_hop4 Mem cur row.address = ok true then clearedRow { row with failed } cur.now
      else { row with failed } := by
    unfold visited
    by_cases gone : Link.broadcast_hop4 Mem cur row.failed.address = ok true
    · exact ⟨NO_NEIGHBOUR.failed, by simp only [gone, ↓reduceIte]⟩
    · exact ⟨row.failed, by simp only [gone, ↓reduceIte]⟩
  obtain ⟨failed, whole⟩ := whole
  by_cases struck : Link.broadcast_hop4 Mem cur row.address = ok true
  · rw [ite_eq_left struck] at whole
    rcases clearedRow_cases { row with failed } cur.now with ⟨is, late⟩ | ⟨is, young⟩
    · exact .inr (.inl ⟨struck, late, by rw [whole, is]; rfl⟩)
    · exact .inr (.inr ⟨struck, young, by rw [whole, is]⟩)
  · rw [ite_eq_right struck] at whole
    exact .inl ⟨struck, by rw [whole]⟩

open scoped Classical in
/-- The rows from `at_` on, visited one after the other. -/
inductive Visits : ArrayLink → Usize → ArrayLink → Prop
  | done {cur : ArrayLink} {at_ : Usize} (last : ¬ at_ < cur.neighbours_used) : Visits cur at_ cur
  | step {cur final : ArrayLink} {at_ next : Usize} {row : Neighbour} {rows : Std.Array Neighbour 8#usize}
      (inside : at_ < cur.neighbours_used) (here : cur.neighbours.val[at_.val]? = some row)
      (add : at_ + 1#usize = ok next) (wrote : rows.val = cur.neighbours.val.set at_.val (visited cur row))
      (rest : Visits { cur with
        neighbours := rows
        neighbour_hint := if Link.broadcast_hop4 Mem cur row.address = ok true then forgottenHint cur.neighbour_hint at_
          else cur.neighbour_hint } next final) : Visits cur at_ final

open scoped Classical in
/-- What is a broadcast address does not depend on the clock. -/
private theorem visited_at (cur : ArrayLink) (now : U64) (row : Neighbour) :
    visited { cur with now } row =
      if Link.broadcast_hop4 Mem cur row.address = ok true then
        clearedRow (if Link.broadcast_hop4 Mem cur row.failed.address = ok true then { row with failed := NO_NEIGHBOUR.failed }
          else row) now
      else if Link.broadcast_hop4 Mem cur row.failed.address = ok true then { row with failed := NO_NEIGHBOUR.failed }
      else row := rfl

private theorem forgotten_row {cur start : ArrayLink} {at_ : Usize} (forgot : FailureForgotten Mem cur at_ start) :
    ∃ row, cur.neighbours.val[at_.val]? = some row ∧ ∃ failed rows,
      start = { cur with neighbours := rows } ∧
      rows.val = cur.neighbours.val.set at_.val { row with failed } ∧
      ∀ now, visited { cur with now } row =
        open scoped Classical in if Link.broadcast_hop4 Mem cur row.address = ok true then
          clearedRow { row with failed } now else { row with failed } := by
  cases forgot with
  | @kept s entry asRef read other =>
    rw [mem_nb_ref, ok.injEq] at asRef
    subst asRef
    obtain ⟨inside, here⟩ := LinkLayerResCap.slice_index_ok_bounds cur.neighbours at_ entry read
    refine ⟨entry, here, entry.failed, cur.neighbours, rfl, ?_, fun now => ?_⟩
    · obtain ⟨_, value⟩ := List.getElem?_eq_some_iff.mp here
      have whole : cur.neighbours.val.set at_.val (cur.neighbours.val[at_.val]'inside) = cur.neighbours.val :=
        List.set_getElem_self ..
      rw [value] at whole
      exact whole.symm
    · have unnamed : ¬ Link.broadcast_hop4 Mem cur entry.failed.address = ok true := by rw [other]; simp
      rw [visited_at, ite_eq_right unnamed]
  | @cleared s sMut back entry row put asRef read named asMut write =>
    rw [mem_nb_ref, ok.injEq] at asRef
    subst asRef
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨_, here⟩ := LinkLayerResCap.slice_index_ok_bounds cur.neighbours at_ entry read
    obtain ⟨_, here', wrote⟩ := LinkLayerResCap.slice_index_mut_ok_bounds cur.neighbours at_ row put write
    obtain rfl := Option.some.inj (here.symm.trans here')
    refine ⟨entry, here, NO_NEIGHBOUR.failed, _, rfl, wrote _, fun now => ?_⟩
    rw [visited_at, ite_eq_left named]

/-- The loop is these visits. -/
theorem visits_of_run {cur final : ArrayLink} {at_ : Usize} (run : SetIpv4BroadcastsLoopRun Mem cur at_ final) :
    Visits cur at_ final := by
  classical
  induction run with
  | done last => exact .done last
  | @clear cur start mid final at_ next s sMut back entry row put inside forgot asRef read broadcast forget asMut write add _ ih =>
    obtain ⟨old, here, failed, rows, rfl, wrote, left⟩ := forgotten_row forgot
    rw [forget_neighbour_hint_eq, ok.injEq] at forget
    subst forget
    rw [mem_nb_ref, ok.injEq] at asRef
    subst asRef
    change Mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut rows = ok (sMut, back) at asMut
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    have low : at_.val < cur.neighbours.val.length := (List.getElem?_eq_some_iff.mp here).1
    have now_ : rows.val[at_.val]? = some { old with failed } := by rw [wrote, List.getElem?_set_self low]
    obtain rfl := Option.some.inj ((LinkLayerResCap.slice_index_ok_bounds rows at_ entry read).2.symm.trans now_)
    obtain ⟨_, there, wrote'⟩ := LinkLayerResCap.slice_index_mut_ok_bounds rows at_ row put write
    obtain rfl := Option.some.inj (there.symm.trans now_)
    have broadcast : Link.broadcast_hop4 Mem cur old.address = ok true := broadcast
    refine .step inside here add (rows := arrayMutBack rows (put (clearedRow { old with failed } cur.now))) ?_ ?_
    · rw [wrote', wrote, List.set_set]
      have is := left cur.now
      rw [ite_eq_left broadcast] at is
      exact congrArg _ is.symm
    · rw [ite_eq_left broadcast]
      exact ih
  | @keep cur start final at_ next s entry inside forgot asRef read broadcast add _ ih =>
    obtain ⟨old, here, failed, rows, rfl, wrote, left⟩ := forgotten_row forgot
    rw [mem_nb_ref, ok.injEq] at asRef
    subst asRef
    have low : at_.val < cur.neighbours.val.length := (List.getElem?_eq_some_iff.mp here).1
    have now_ : rows.val[at_.val]? = some { old with failed } := by rw [wrote, List.getElem?_set_self low]
    obtain rfl := Option.some.inj ((LinkLayerResCap.slice_index_ok_bounds rows at_ entry read).2.symm.trans now_)
    have other : Link.broadcast_hop4 Mem cur old.address ≠ ok true := by
      have broadcast : Link.broadcast_hop4 Mem cur old.address = ok false := broadcast
      rw [broadcast]; simp
    refine .step inside here add (rows := rows) ?_ ?_
    · have is := left cur.now
      rw [ite_eq_right other] at is
      rw [wrote]
      exact congrArg _ is.symm
    · rw [ite_eq_right other]
      exact ih

end LinkLayerBroadcasts

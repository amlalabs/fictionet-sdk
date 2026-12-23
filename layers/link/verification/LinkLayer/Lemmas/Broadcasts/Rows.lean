import LinkLayer.Effect.ForgetNeighbourHint
import LinkLayer.Effect.SetIpv4Broadcasts
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.ResCap.Helpers

/-! # The ARP rows the loop of `Link::set_ipv4_broadcasts` leaves -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkEffect

set_option autoImplicit false

namespace LinkLayerBroadcasts

open scoped Classical in
/-- What the loop leaves of `row` at place `j`, from place `at_` on. -/
noncomputable def left (cur : ArrayLink) (at_ : Nat) (j : Nat) (row : Neighbour) : Neighbour :=
  if at_ ≤ j ∧ j < cur.neighbours_used.val ∧ Link.broadcast_hop4 Mem cur row.address = ok true
  then clearedRow row cur.now else row

private theorem step_val {at_ next used : Usize} (inside : at_ < used) (add : at_ + 1#usize = ok next) :
    next.val = at_.val + 1 := by
  obtain ⟨v, run, value⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
  cases Library.ok_inj (run.symm.trans add)
  scalar_tac

private theorem read_row {rows : Std.Array Neighbour 8#usize} {at_ : Usize} {row : Neighbour}
    (read : Slice.index_usize rows.to_slice at_ = ok row) : rows.val[at_.val]? = some row := by
  unfold Slice.index_usize at read
  cases found : rows.val[at_.val]? with
  | none => simp [Array.val_to_slice, found] at read
  | some _ => simpa [Array.val_to_slice, found] using read

/-- The loop leaves the list as it is, and each row as `left` says. -/
theorem loop_rows {cur final : ArrayLink} {at_ : Usize} (run : SetIpv4BroadcastsLoopRun Mem cur at_ final) :
    final.ipv4_broadcasts = cur.ipv4_broadcasts ∧ final.broadcasts_len = cur.broadcasts_len ∧
    ∀ (j : Nat) (row : Neighbour), cur.neighbours.val[j]? = some row →
      final.neighbours.val[j]? = some (left cur at_.val j row) := by
  classical
  induction run with
  | @done cur at_ last =>
    refine ⟨rfl, rfl, fun j row here => ?_⟩
    have : cur.neighbours_used.val ≤ at_.val := Nat.le_of_not_lt last
    rw [left, ite_eq_right (fun h => absurd h.2.1 (by omega)), here]
  | @clear cur mid final at_ next s sMut back entry row put used asRef read broadcast forget asMut write add _ ih =>
    rw [forget_neighbour_hint_eq, ok.injEq] at forget
    subst forget
    rw [mem_nb_ref, ok.injEq] at asRef
    subst asRef
    change Mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut cur.neighbours = ok (sMut, back) at asMut
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨inside, here, wrote⟩ := LinkLayerResCap.slice_index_mut_ok_bounds cur.neighbours at_ row put write
    obtain rfl := Option.some.inj ((read_row read).symm.trans here)
    obtain ⟨list, count, rows⟩ := ih
    have nextVal := step_val used add
    refine ⟨list, count, fun j old at_j => ?_⟩
    by_cases same : at_.val = j
    · subst same
      obtain rfl := Option.some.inj (here.symm.trans at_j)
      rw [rows at_.val (clearedRow entry cur.now) (by
        change (arrayMutBack cur.neighbours (put _)).val[at_.val]? = _
        rw [wrote, List.getElem?_set_self inside]; rfl)]
      rw [left, ite_eq_right (fun h => absurd h.1 (by omega)), left, ite_eq_left ⟨Nat.le_refl _, used, broadcast⟩]
    · rw [rows j old (by
        change (arrayMutBack cur.neighbours (put _)).val[j]? = _
        rw [wrote, List.getElem?_set_ne same]; exact at_j)]
      have from_ : next.val ≤ j ↔ at_.val ≤ j := by omega
      exact congrArg some (if_congr (and_congr from_ Iff.rfl) rfl rfl)
  | @keep cur final at_ next s entry used asRef read broadcast add _ ih =>
    rw [mem_nb_ref, ok.injEq] at asRef
    subst asRef
    obtain ⟨list, count, rows⟩ := ih
    have nextVal := step_val used add
    refine ⟨list, count, fun j row at_j => ?_⟩
    rw [rows j row at_j]
    by_cases same : at_.val = j
    · subst same
      obtain rfl := Option.some.inj ((read_row read).symm.trans at_j)
      rw [left, ite_eq_right (fun h => absurd h.1 (by omega)), left, ite_eq_right (by rw [broadcast]; simp)]
    · have from_ : next.val ≤ j ↔ at_.val ≤ j := by omega
      exact congrArg some (if_congr (and_congr from_ Iff.rfl) rfl rfl)

end LinkLayerBroadcasts

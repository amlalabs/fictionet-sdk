import LinkLayer.Effect.ForgetNeighbourHint
import LinkLayer.Effect.SetIpv4Broadcasts
import LinkLayer.Effect.TrimNeighbours
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.ResCap.Helpers
import LinkLayer.Lemmas.StationSend

/-! # The two loops of `Link::set_ipv4_broadcasts`

The visit of the rows: what it leaves alone, what becomes of the hint, and that it ends. The cut of
the empty rows at the end of the table: what it cuts, where it stops, and that it ends. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkEffect

set_option autoImplicit false

namespace LinkLayerBroadcasts

/-- The visit writes rows and the hint, and nothing else. -/
theorem loop_frame {cur final : ArrayLink} {at_ : Usize} (run : SetIpv4BroadcastsLoopRun Mem cur at_ final) :
    final = { cur with neighbours := final.neighbours, neighbour_hint := final.neighbour_hint } := by
  induction run with
  | done => rfl
  | clear _ _ _ _ forget _ _ _ _ ih =>
    rw [forget_neighbour_hint_eq, ok.injEq] at forget
    subst forget
    exact ih
  | keep _ _ _ _ _ _ ih => exact ih

/-- A hint still live after the visit is the one before it, and so is the row it names. -/
theorem loop_hint {cur final : ArrayLink} {at_ : Usize} (run : SetIpv4BroadcastsLoopRun Mem cur at_ final)
    (live : final.neighbour_hint.«until» ≠ 0#u64) :
    final.neighbour_hint = cur.neighbour_hint ∧
      final.neighbours.val[cur.neighbour_hint.at.val]? = cur.neighbours.val[cur.neighbour_hint.at.val]? := by
  induction run with
  | done => exact ⟨rfl, rfl⟩
  | @clear cur mid final at_ _ _ _ _ _ row put _ _ _ _ forget asMut write _ _ ih =>
    rw [forget_neighbour_hint_eq, ok.injEq] at forget
    subst forget
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨_, _, wrote⟩ := LinkLayerResCap.slice_index_mut_ok_bounds cur.neighbours at_ row put write
    obtain ⟨hint, same⟩ := ih live
    have hint : final.neighbour_hint = forgottenHint cur.neighbour_hint at_ := hint
    by_cases named : cur.neighbour_hint.at = at_
    · exact absurd (by rw [hint]; simp [forgottenHint, named]) live
    · have kept : forgottenHint cur.neighbour_hint at_ = cur.neighbour_hint := by simp [forgottenHint, named]
      have same : final.neighbours.val[(forgottenHint cur.neighbour_hint at_).at.val]? =
          (arrayMutBack cur.neighbours (put (clearedRow row cur.now))).val[
            (forgottenHint cur.neighbour_hint at_).at.val]? := same
      rw [kept, wrote, List.getElem?_set_ne fun eq => named (UScalar.eq_of_val_eq eq.symm)] at same
      exact ⟨hint.trans kept, same⟩
  | keep _ _ _ _ _ _ ih => exact ih live

/-- The visit ends. -/
theorem loop_returns : ∀ (fuel : Nat) (cur : ArrayLink) (at_ : Usize), cur.neighbours_used.val ≤ 8 →
    cur.neighbours_used.val - at_.val ≤ fuel → ∃ final, SetIpv4BroadcastsLoopRun Mem cur at_ final := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur at_ _ rest
    exact ⟨cur, .done fun inside => by have : at_.val < cur.neighbours_used.val := inside; omega⟩
  | succ fuel ih =>
    intro cur at_ small rest
    by_cases inside : at_ < cur.neighbours_used
    · have inside' : at_.val < cur.neighbours_used.val := inside
      have at8 : at_.val < 8 := by omega
      obtain ⟨entry, read, _⟩ := Library.ok_of_spec
        (Slice.index_usize_spec cur.neighbours.to_slice at_
          (by simp [Array.val_to_slice, cur.neighbours.property]; exact at8))
      obtain ⟨broadcast, test, _⟩ := LinkStationSend.ok_of_spec
        (LinkStationSend.broadcast_hop4_spec Mem cur cur.ipv4_broadcasts.to_slice rfl entry.address)
      obtain ⟨next, add, value⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      have value : next.val = at_.val + 1 := by scalar_tac
      cases broadcast with
      | true =>
        obtain ⟨⟨row, put⟩, write, _⟩ := Library.ok_of_spec
          (Slice.index_mut_usize_spec (forgottenHintLink cur at_).neighbours.to_slice at_
            (by simp [forgottenHintLink, Array.val_to_slice, cur.neighbours.property]; exact at8))
        obtain ⟨final, last⟩ := ih { forgottenHintLink cur at_ with
          neighbours := arrayMutBack cur.neighbours (put (clearedRow row cur.now)) } next small
          (by change cur.neighbours_used.val - next.val ≤ fuel; omega)
        exact ⟨final, .clear inside rfl read test (forget_neighbour_hint_eq Mem cur at_) rfl write add last⟩
      | false =>
        obtain ⟨final, last⟩ := ih cur next small (by omega)
        exact ⟨final, .keep inside rfl read test add last⟩
    · exact ⟨cur, .done inside⟩

private theorem sub_one {i before : Usize} (some_ : i ≠ 0#usize) (sub : i - 1#usize = ok before) :
    before.val + 1 = i.val := by
  have positive : 0 < i.val := Nat.pos_of_ne_zero fun zero => some_ (UScalar.eq_of_val_eq zero)
  obtain ⟨v, run, value⟩ := Library.ok_of_spec (Usize.sub_spec (x := i) (y := 1#usize) (by scalar_tac))
  cases Library.ok_inj (run.symm.trans sub)
  scalar_tac

private theorem read_slice {rows : Slice Neighbour} {at_ : Usize} {row : Neighbour}
    (read : Slice.index_usize rows at_ = ok row) : rows.val[at_.val]? = some row := by
  unfold Slice.index_usize at read
  cases found : rows.val[at_.val]? with
  | none => simp [found] at read
  | some _ => simpa [found] using read

/-- The cut takes free rows with no time, and stops at the first row that is not one. -/
theorem trim_loop {rows : Slice Neighbour} {i final : Usize} (run : TrimNeighboursLoopRun rows i final) :
    final.val ≤ i.val ∧
    (∀ (place : Nat) (row : Neighbour), final.val ≤ place → place < i.val → rows.val[place]? = some row →
      row.kept = .Empty ∧ row.«until» = 0#u64) ∧
    (∀ (place : Nat) (row : Neighbour), final.val = place + 1 → rows.val[place]? = some row →
      row.kept ≠ .Empty ∨ row.«until» ≠ 0#u64) := by
  induction run with
  | zero => exact ⟨Nat.le_refl _, fun _ _ _ below => absurd below (by simp), fun _ _ eq => by simp at eq⟩
  | stopNonEmpty some_ sub read full =>
    refine ⟨Nat.le_refl _, fun _ _ from_ below => by omega, fun place row last here => .inl ?_⟩
    have before := sub_one some_ sub
    obtain rfl : _ = place := Nat.succ.inj (before.trans last)
    exact Option.some.inj ((read_slice read).symm.trans here) ▸ full
  | stopCooldown some_ sub read _ dated =>
    refine ⟨Nat.le_refl _, fun _ _ from_ below => by omega, fun place row last here => .inr ?_⟩
    have before := sub_one some_ sub
    obtain rfl : _ = place := Nat.succ.inj (before.trans last)
    exact Option.some.inj ((read_slice read).symm.trans here) ▸ dated
  | @step i before final last some_ sub read empty zero _ ih =>
    have one := sub_one some_ sub
    obtain ⟨le, blank, stop⟩ := ih
    refine ⟨by omega, fun place row from_ below here => ?_, stop⟩
    by_cases earlier : place < before.val
    · exact blank place row from_ earlier here
    · obtain rfl : before.val = place := by omega
      exact Option.some.inj ((read_slice read).symm.trans here) ▸ ⟨empty, zero⟩

/-- The cut ends. -/
theorem trim_returns (rows : Slice Neighbour) (length : rows.val.length = 8) :
    ∀ (fuel : Nat) (i : Usize), i.val ≤ 8 → i.val ≤ fuel → ∃ final, TrimNeighboursLoopRun rows i final := by
  intro fuel
  induction fuel with
  | zero =>
    intro i _ none_
    obtain rfl : i = 0#usize := UScalar.eq_of_val_eq (Nat.le_zero.mp none_)
    exact ⟨0#usize, .zero⟩
  | succ fuel ih =>
    intro i small rest
    by_cases zero : i = 0#usize
    · subst zero; exact ⟨0#usize, .zero⟩
    · have positive : 0 < i.val := Nat.pos_of_ne_zero fun eq => zero (UScalar.eq_of_val_eq eq)
      obtain ⟨before, sub, value⟩ := Library.ok_of_spec (Usize.sub_spec (x := i) (y := 1#usize) (by scalar_tac))
      obtain ⟨last, read, _⟩ := Library.ok_of_spec
        (Slice.index_usize_spec rows before (by rw [Slice.length, length]; scalar_tac))
      by_cases empty : last.kept = .Empty
      · by_cases undated : last.«until» = 0#u64
        · obtain ⟨final, tail⟩ := ih before (by scalar_tac) (by scalar_tac)
          exact ⟨final, .step zero sub read empty undated tail⟩
        · exact ⟨i, .stopCooldown zero sub read empty undated⟩
      · exact ⟨i, .stopNonEmpty zero sub read empty⟩

end LinkLayerBroadcasts

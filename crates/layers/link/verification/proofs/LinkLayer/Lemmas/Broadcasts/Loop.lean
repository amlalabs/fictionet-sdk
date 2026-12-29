import LinkLayer.Effect.ForgetNeighbourHint
import LinkLayer.Effect.SetIpv4Broadcasts
import LinkLayer.Effect.TrimNeighbours
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.ResCap.Helpers
import LinkLayer.Lemmas.StationSend
import LinkLayer.Lemmas.Broadcasts.Visit

/-! # The two loops of `Link::set_ipv4_broadcasts`

The visit of the rows: what it leaves alone, what becomes of the hint, and that it ends. The cut of
the empty rows at the end of the table: what it cuts, where it stops, and that it ends. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkEffect

set_option autoImplicit false

namespace LinkLayerBroadcasts

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The visit writes rows and the hint, and nothing else. -/
theorem loop_frame {cur final : lm.State} {at_ : Usize} (run : SetIpv4BroadcastsLoopRun lm.mem cur at_ final) :
    final = { cur with neighbours := final.neighbours, neighbour_hint := final.neighbour_hint } := by
  induction run with
  | done => rfl
  | clear _ forgot _ _ _ forget _ _ _ _ ih =>
    rw [forget_neighbour_hint_eq, ok.injEq] at forget
    subst forget
    rw [forgot.frame] at ih
    exact ih
  | keep _ forgot _ _ _ _ _ ih =>
    rw [forgot.frame] at ih
    exact ih

/-- A hint still live after the visit is the one before it, and so is the row it names, but for the
failure that row remembers. -/
theorem loop_hint {cur final : lm.State} {at_ : Usize} (run : SetIpv4BroadcastsLoopRun lm.mem cur at_ final)
    (live : final.neighbour_hint.«until» ≠ 0#u64) :
    final.neighbour_hint = cur.neighbour_hint ∧
      ∀ row, cur.neighbours.val[cur.neighbour_hint.at.val]? = some row →
        ∃ new, final.neighbours.val[cur.neighbour_hint.at.val]? = some new ∧ new = { row with failed := new.failed } := by
  classical
  have visits := visits_of_run run
  clear run
  induction visits with
  | done => exact ⟨rfl, fun row here => ⟨row, here, rfl⟩⟩
  | @step cur final at_ next old rows _ there _ wrote _ ih =>
    obtain ⟨hint, same⟩ := ih live
    dsimp only at hint same wrote
    have below := (List.getElem?_eq_some_iff.mp there).1
    by_cases broadcast : Link.broadcast_hop4 lm.mem cur old.address = ok true
    · rw [ite_eq_left broadcast] at hint same
      by_cases named : cur.neighbour_hint.at = at_
      · exact absurd (by rw [hint]; simp [forgottenHint, named]) live
      · have kept : forgottenHint cur.neighbour_hint at_ = cur.neighbour_hint := by simp [forgottenHint, named]
        rw [kept] at hint same
        rw [wrote, List.getElem?_set_ne fun eq => named (UScalar.eq_of_val_eq eq.symm)] at same
        exact ⟨hint, same⟩
    · rw [ite_eq_right broadcast] at hint same
      refine ⟨hint, fun row here => ?_⟩
      by_cases named : at_.val = cur.neighbour_hint.at.val
      · rw [named] at there below
        obtain rfl := Option.some.inj (here.symm.trans there)
        have is : visited cur row = { row with failed := (visited cur row).failed } := by
          rcases visited_cases cur row with ⟨_, is⟩ | ⟨bad, _⟩ | ⟨bad, _⟩
          · exact is
          · exact absurd bad broadcast
          · exact absurd bad broadcast
        obtain ⟨new, read, eq⟩ := same (visited cur row) (by rw [wrote, named, List.getElem?_set_self below])
        refine ⟨new, read, eq.trans ?_⟩
        rw [is]
      · exact same row (by rw [wrote, List.getElem?_set_ne named]; exact here)

/-- The first half of a visit ends. -/
private theorem forgot_returns (cur : lm.State) {at_ : Usize} (at8 : at_.val < cur.neighbours.val.length) :
    ∃ start, FailureForgotten lm.mem cur at_ start := by
  have small : at_.val < cur.neighbours.to_slice.length := by
    simpa using at8
  obtain ⟨entry, read, _⟩ := Library.ok_of_spec (Slice.index_usize_spec cur.neighbours.to_slice at_ small)
  obtain ⟨broadcast, test, _⟩ := LinkStationSend.ok_of_spec
    (LinkStationSend.broadcast_hop4_spec lm.mem cur cur.ipv4_broadcasts.to_slice rfl entry.failed.address)
  cases broadcast with
  | false => exact ⟨cur, .kept (mem_nb_ref _) read test⟩
  | true =>
    obtain ⟨⟨row, put⟩, write, _⟩ := Library.ok_of_spec (Slice.index_mut_usize_spec cur.neighbours.to_slice at_ small)
    exact ⟨_, .cleared (mem_nb_ref _) read test (mem_nb_mut _) write⟩

/-- The visit ends. -/
theorem loop_returns : ∀ (fuel : Nat) (cur : lm.State) (at_ : Usize), cur.neighbours_used.val ≤ cur.neighbours.val.length →
    cur.neighbours_used.val - at_.val ≤ fuel → ∃ final, SetIpv4BroadcastsLoopRun lm.mem cur at_ final := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur at_ _ rest
    exact ⟨cur, .done fun inside => by have : at_.val < cur.neighbours_used.val := inside; omega⟩
  | succ fuel ih =>
    intro cur at_ small rest
    by_cases inside : at_ < cur.neighbours_used
    · have inside' : at_.val < cur.neighbours_used.val := inside
      have at8 : at_.val < cur.neighbours.val.length := by omega
      obtain ⟨start, forgot⟩ := forgot_returns cur at8
      have used : start.neighbours_used = cur.neighbours_used := by rw [forgot.frame]
      have size : start.neighbours.val.length = cur.neighbours.val.length := by
        obtain ⟨_, _, _, _, rfl, wrote, _⟩ := forgotten_row forgot
        exact (congrArg List.length wrote).trans List.length_set
      have low : at_.val < start.neighbours.to_slice.length := by simpa [size] using at8
      obtain ⟨entry, read, _⟩ := Library.ok_of_spec (Slice.index_usize_spec start.neighbours.to_slice at_ low)
      obtain ⟨broadcast, test, _⟩ := LinkStationSend.ok_of_spec
        (LinkStationSend.broadcast_hop4_spec lm.mem start start.ipv4_broadcasts.to_slice rfl entry.address)
      obtain ⟨next, add, value⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      have value : next.val = at_.val + 1 := by scalar_tac
      cases broadcast with
      | true =>
        obtain ⟨⟨row, put⟩, write, _⟩ := Library.ok_of_spec
          (Slice.index_mut_usize_spec (forgottenHintLink start at_).neighbours.to_slice at_ low)
        obtain ⟨final, last⟩ := ih { forgottenHintLink start at_ with
          neighbours := start.neighbours.back (put (clearedRow row start.now)) } next
          (by
            change start.neighbours_used.val ≤ (start.neighbours.back (put (clearedRow row start.now))).val.length
            rw [(nb_index_mut_bounds start.neighbours at_ row put write).2.2, List.length_set, used, size]
            exact small)
          (by change start.neighbours_used.val - next.val ≤ fuel; rw [used]; omega)
        exact ⟨final, .clear inside forgot (mem_nb_ref _) read test (forget_neighbour_hint_eq lm.mem start at_) (mem_nb_mut _)
          write add last⟩
      | false =>
        obtain ⟨final, last⟩ := ih start next (by rw [used, size]; exact small) (by rw [used]; omega)
        exact ⟨final, .keep inside forgot (mem_nb_ref _) read test add last⟩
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

/-- The cut takes empty rows that remember no failure, and stops at the first row that is not one. -/
theorem trim_loop {rows : Slice Neighbour} {i final : Usize} (run : TrimNeighboursLoopRun rows i final) :
    final.val ≤ i.val ∧
    (∀ (place : Nat) (row : Neighbour), final.val ≤ place → place < i.val → rows.val[place]? = some row →
      row.kept = .Empty ∧ row.failed.«until» = 0#u64) ∧
    (∀ (place : Nat) (row : Neighbour), final.val = place + 1 → rows.val[place]? = some row →
      row.kept ≠ .Empty ∨ row.failed.«until» ≠ 0#u64) := by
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
theorem trim_returns (rows : Slice Neighbour) :
    ∀ (fuel : Nat) (i : Usize), i.val ≤ rows.val.length → i.val ≤ fuel → ∃ final, TrimNeighboursLoopRun rows i final := by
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
        (Slice.index_usize_spec rows before (by simp only [Slice.length]; scalar_tac))
      by_cases empty : last.kept = .Empty
      · by_cases undated : last.failed.«until» = 0#u64
        · obtain ⟨final, tail⟩ := ih before (by scalar_tac) (by scalar_tac)
          exact ⟨final, .step zero sub read empty undated tail⟩
        · exact ⟨i, .stopCooldown zero sub read empty undated⟩
      · exact ⟨i, .stopNonEmpty zero sub read empty⟩

end LinkLayerBroadcasts

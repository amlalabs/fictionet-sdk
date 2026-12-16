import StackProofs.Top.Glue.PollPublicReassemblyTimeoutReachedModel
import CoreProofs.Lemmas.Loop.Admissible

/-! # The identification row a send without Don't Fragment writes

The row holds for the lifetime this send is given, or until its older end if that is later. It goes
to another tuple only after its end. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip

set_option autoImplicit false

namespace StackGlue.Poll

abbrev IdentRows := Std.Array id4.Entry 64#usize

/-- `row` may be written for `tuple` at `now`: unused, the tuple's own, or past its end. -/
def RowFree (tuple : id4.Tuple) (now : U64) (row : id4.Entry) : Prop :=
  row.issued.val = 0 ∨ IpLayerId4.key row.tuple = IpLayerId4.key tuple ∨ ident4End row ≤ now.val

theorem entry_deadline {row : id4.Entry} {d : U64} (ran : id4.Entry.deadline row = ok d) :
    d.val = ident4End row := by
  cases Library.ok_inj ran
  rw [Library.u64_saturating_add_val, Nat.min_comm]; rfl

theorem tuple_matches_iff {a b : id4.Tuple} {r : Bool} (ran : id4.Tuple.matches a b = ok r) :
    r = true ↔ IpLayerId4.key a = IpLayerId4.key b := by
  cases Library.ok_inj ran
  simp only [IpLayerId4.key, Prod.mk.injEq, Bool.and_eq_true, decide_eq_true_eq, UScalar.eq_equiv,
    and_assoc]

theorem row_read {rows : IdentRows} {i : Usize} {row : id4.Entry}
    (ran : Array.index_usize rows i = ok row) : rows.val[i.val]? = some row := by
  unfold Array.index_usize at ran
  split at ran
  · simp at ran
  · rename_i found
    cases Library.ok_inj ran
    simpa using found

theorem identification_slot_free {table : id4.Identifications} {tuple : id4.Tuple} {now : U64}
    {i : Usize} (ran : id4.Identifications.slot table tuple now = ok (.Ok i)) :
    ∃ row, table.entries.val[i.val]? = some row ∧ RowFree tuple now row := by
  unfold id4.Identifications.slot at ran
  obtain ⟨start, _, ran⟩ := Library.bind_ok_inv ran
  have loop : ∀ (probe available : Usize) (wake : U64) res,
      id4.Identifications.slot_loop table tuple now start probe available wake = ok res →
      (available ≠ id4.SLOTS → ∃ row, table.entries.val[available.val]? = some row ∧ RowFree tuple now row) →
      ∀ i, res = .Ok i → ∃ row, table.entries.val[i.val]? = some row ∧ RowFree tuple now row := by
    apply id4.Identifications.slot_loop.fixpoint_induct table tuple now start
      (motive := fun f => ∀ (probe available : Usize) (wake : U64) res, f probe available wake = ok res →
        (available ≠ id4.SLOTS → ∃ row, table.entries.val[available.val]? = some row ∧ RowFree tuple now row) →
        ∀ i, res = .Ok i → ∃ row, table.entries.val[i.val]? = some row ∧ RowFree tuple now row)
    · exact Loop.answers_admissible3 _
    · intro f ih probe available wake res run good i same
      dsimp only at run
      split at run
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨place, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨entry, read, run⟩ := Library.bind_ok_inv run
        obtain ⟨deadline, ends, run⟩ := Library.bind_ok_inv run
        have here := row_read read
        have value := entry_deadline ends
        have next : ∀ {available1 : Usize}, (if entry.issued = 0#u32 then
              if available = id4.SLOTS then ok place else ok available
            else if now >= deadline then if available = id4.SLOTS then ok place else ok available
              else ok available) = ok available1 → available1 ≠ id4.SLOTS →
            ∃ row, table.entries.val[available1.val]? = some row ∧ RowFree tuple now row := by
          intro available1 pick used
          split at pick
          · rename_i empty
            split at pick
            · cases Library.ok_inj pick; exact ⟨entry, here, .inl (by rw [empty]; rfl)⟩
            · cases Library.ok_inj pick; exact good used
          · split at pick
            · rename_i late
              have late : deadline.val ≤ now.val := late
              split at pick
              · cases Library.ok_inj pick; exact ⟨entry, here, .inr (.inr (value ▸ late))⟩
              · cases Library.ok_inj pick; exact good used
            · cases Library.ok_inj pick; exact good used
        split at run
        · obtain ⟨b, matched, run⟩ := Library.bind_ok_inv run
          split at run
          · rename_i hit
            have mine := (tuple_matches_iff matched).mp hit
            split at run
            · cases Library.ok_inj run; cases same; exact ⟨entry, here, .inr (.inl mine)⟩
            · split at run
              · cases Library.ok_inj run; cases same; exact ⟨entry, here, .inr (.inl mine)⟩
              · cases Library.ok_inj run; cases same
          · obtain ⟨_, pick, run⟩ := Library.bind_ok_inv run
            iterate 2 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            exact ih _ _ _ _ run (next pick) i same
        · obtain ⟨_, pick, run⟩ := Library.bind_ok_inv run
          iterate 2 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          exact ih _ _ _ _ run (next pick) i same
      · split at run
        · cases Library.ok_inj run; cases same
        · rename_i used
          cases Library.ok_inj run; cases same; exact good used
  exact loop _ _ _ _ ran (fun h => absurd rfl h) i rfl

/-- The whole write of one identification. -/
theorem identification_take_row {table after : id4.Identifications} {tuple : id4.Tuple}
    {now lifetime : U64} {id : U16}
    (ran : id4.Identifications.take table tuple now lifetime = ok (some id, after)) :
    ∃ (i : Usize) (prior row : id4.Entry), table.entries.val[i.val]? = some prior ∧
      after.entries.val = table.entries.val.set i.val row ∧ row.tuple = tuple ∧ row.last_at = now ∧
      row.issued.val ≠ 0 ∧
      row.hold_for.val = max lifetime.val
        (if prior.issued.val ≠ 0 ∧ IpLayerId4.key prior.tuple = IpLayerId4.key tuple
          then ident4End prior - now.val else 0) ∧
      RowFree tuple now prior := by
  unfold id4.Identifications.take at ran
  obtain ⟨r, slot, ran⟩ := Library.bind_ok_inv ran
  cases r with
  | Err _ => cases (Library.ok_pair_inj ran).1
  | Ok i =>
    obtain ⟨prior, read, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨d, ends, ran⟩ := Library.bind_ok_inv ran
    simp only [lift, Std.bind_ok] at ran
    obtain ⟨⟨issued, hold⟩, pick, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    obtain ⟨rows, write, ran⟩ := Library.bind_ok_inv ran
    cases (Library.ok_pair_inj ran).2
    have here := row_read read
    have value := entry_deadline ends
    obtain ⟨row, rowRead, free⟩ := identification_slot_free slot
    rw [here] at rowRead; cases rowRead
    have left : (core.num.U64.saturating_sub d now).val = ident4End prior - now.val := by
      rw [← value, Library.u64_saturating_sub_val]
    have written : rows.val = table.entries.val.set i.val ⟨now, hold, tuple, issued⟩ := by
      obtain ⟨_, update, same⟩ := Library.ok_of_spec (Array.update_spec table.entries i
        (⟨now, hold, tuple, issued⟩ : id4.Entry)
        (by simpa using (List.getElem?_eq_some_iff.mp here).1))
      cases Library.ok_inj (update.symm.trans write)
      rw [same, Array.set_val_eq]
    have numbers : issued.val ≠ 0 ∧ hold.val = max lifetime.val
        (if prior.issued.val ≠ 0 ∧ IpLayerId4.key prior.tuple = IpLayerId4.key tuple
          then ident4End prior - now.val else 0) := by
      have fresh : ∀ {none_ : ¬ (prior.issued.val ≠ 0 ∧
          IpLayerId4.key prior.tuple = IpLayerId4.key tuple) ∨ ident4End prior - now.val = 0},
          ok (1#u32, lifetime) = ok (issued, hold) → issued.val ≠ 0 ∧ hold.val = max lifetime.val
            (if prior.issued.val ≠ 0 ∧ IpLayerId4.key prior.tuple = IpLayerId4.key tuple
              then ident4End prior - now.val else 0) := by
        intro none_ same
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj same
        refine ⟨by decide, ?_⟩
        rcases none_ with other | zero
        · rw [ite_eq_right other]; omega
        · rw [zero]; split <;> omega
      split at pick
      · rename_i occupied
        obtain ⟨b, matched, pick⟩ := Library.bind_ok_inv pick
        have mine := tuple_matches_iff matched
        split at pick
        · rename_i hit
          split at pick
          · rename_i some_
            obtain ⟨held, choose, pick⟩ := Library.bind_ok_inv pick
            obtain ⟨next, add, pick⟩ := Library.bind_ok_inv pick
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj pick
            have used : prior.issued.val ≠ 0 := by
              intro zero
              simp [zero] at occupied
            refine ⟨?_, ?_⟩
            · have total := UScalar.add_equiv prior.issued 1#u32
              rw [add] at total
              obtain ⟨_, total, _⟩ := total
              rw [total]; simp
            · rw [ite_eq_left ⟨used, mine.mp hit⟩, ← left]
              split at choose <;> rename_i order <;> cases Library.ok_inj choose
              · have : (core.num.U64.saturating_sub d now).val < lifetime.val := order
                omega
              · have : ¬ (core.num.U64.saturating_sub d now).val < lifetime.val := order
                omega
          · rename_i zero
            refine fresh (none_ := .inr ?_) pick
            rw [← left]; simpa using zero
        · rename_i miss
          exact fresh (none_ := .inl fun both => miss (mine.mpr both.2)) pick
      · rename_i empty
        exact fresh (none_ := .inl fun both => both.1 (by simpa using empty)) pick
    exact ⟨i, prior, ⟨now, hold, tuple, issued⟩, here, written, rfl, rfl, numbers.1, numbers.2, free⟩

end StackGlue.Poll

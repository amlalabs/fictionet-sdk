import IpLayer.Top.Configure6.Table

/-! # `Ip::configure6`'s loop makes the configured table (`ConfiguredTable`) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerSend IpLayerHost

set_option autoImplicit false

namespace IpLayerSix

private theorem reported_loop_run (six : Configured6) (address : U128) (small : six.len.val ≤ 8) :
    ∀ (fuel : Nat) («at» : Usize), six.len.val - «at».val ≤ fuel → «at».val ≤ six.len.val →
      ∃ refused, Configured6.reported_loop six address «at» =
        (let marks := (((placesOf six).drop «at».val).find?
          (fun place => decide (place.1.address = address))).map (·.2) |>.getD (false, false, false)
        ok (marks.1, marks.2.1, refused, marks.2.2)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i rest _
    have past : ¬ (i < six.len) := by scalar_tac
    have none : (placesOf six).drop i.val = [] :=
      List.drop_eq_nil_of_le (by rw [placesOf_length six small]; omega)
    exact ⟨false, by rw [Configured6.reported_loop]; simp [past, none]⟩
  | succ fuel ih =>
    intro i rest _
    by_cases inside : i < six.len
    · have within : i.val < six.len.val := inside
      have hA : six.addresses.val.length = 8 := six.addresses.property
      have hB : six.assigned.val.length = 8 := six.assigned.property
      have hD : six.deprecated.val.length = 8 := six.deprecated.property
      have hU : six.duplicate.val.length = 8 := six.duplicate.property
      obtain ⟨c, hc, hcv⟩ := ok_of_spec (Array.index_usize_spec six.addresses i (by scalar_tac))
      obtain ⟨b, hb, hbv⟩ := ok_of_spec (Array.index_usize_spec six.assigned i (by scalar_tac))
      obtain ⟨d, hd, hdv⟩ := ok_of_spec (Array.index_usize_spec six.deprecated i (by scalar_tac))
      obtain ⟨r, hr, -⟩ := ok_of_spec (Array.index_usize_spec six.refused i (by scalar_tac))
      obtain ⟨u, hu, huv⟩ := ok_of_spec (Array.index_usize_spec six.duplicate i (by scalar_tac))
      obtain ⟨next, hnext, hnextv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have after : next.val = i.val + 1 := by simpa using hnextv
      have place : (placesOf six).drop i.val = (c, b, d, u) :: (placesOf six).drop next.val := by
        rw [List.drop_eq_getElem_cons (by rw [placesOf_length six small]; exact within), after]
        congr 1
        simp [placesOf, hcv, hbv, hdv, huv]
      rw [Configured6.reported_loop]
      simp only [inside, ↓reduceIte, hc, bind_ok, place]
      by_cases same : c.address = address
      · exact ⟨r, by simp [same, hb, hd, hr, hu]⟩
      · simp only [same, ↓reduceIte, hnext, bind_ok, List.find?_cons, decide_false]
        exact ih next (by omega) (by omega)
    · have none : (placesOf six).drop i.val = [] :=
        List.drop_eq_nil_of_le (by rw [placesOf_length six small]; exact Nat.le_of_not_lt inside)
      exact ⟨false, by rw [Configured6.reported_loop]; simp [inside, none]⟩

/-- `Configured6::reported` answers with `reportedSix`, and with whether the link refused the address. -/
theorem reported_run (six : Configured6) (address : U128) (small : six.len.val ≤ 8) :
    ∃ refused, Configured6.reported six address =
      ok ((reportedSix six address).1, (reportedSix six address).2.1, refused, (reportedSix six address).2.2) := by
  have run := reported_loop_run six address small six.len.val 0#usize (by simp) (Nat.zero_le _)
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at run
  exact run

private theorem configured_places : CONFIGURED6 = ok 8#usize := by
  unfold CONFIGURED6 fictionet_layer_ip.ADDRESSES
  obtain ⟨v, hv, hval⟩ := ok_of_spec (Usize.mul_spec (x := 2#usize) (y := 4#usize) (by scalar_tac))
  rw [hv, ok.injEq]; exact UScalar.eq_of_val_eq (by simpa using hval)

private theorem configure6_loop_from (addrs6 : Slice Cidr6) (old : Configured6) (small : old.len.val ≤ 8) :
    ∀ (k : Nat) (six : Configured6) (idx : Usize),
      min addrs6.length 8 - idx.val = k → idx.val ≤ min addrs6.length 8 →
      ConfiguredTable addrs6 old six idx →
      ∃ six' count, Ip.configure6_loop addrs6 old six idx = ok (six', count) ∧
        count.val = min addrs6.length 8 ∧ six'.router = six.router ∧ six'.changes = six.changes ∧
        ConfiguredTable addrs6 old six' count := by
  intro k; induction k with
  | zero =>
    intro six idx hk hle table
    have hge : ¬ ((idx < Slice.len addrs6) && (idx < 8#usize)) = true := fun h => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have h1 : idx.val < addrs6.length := h.1; have h2 : idx.val < 8 := h.2; omega
    refine ⟨six, idx, ?_, by omega, rfl, rfl, table⟩
    rw [Ip.configure6_loop, configured_places, bind_ok]
    simp only [hge, Bool.false_eq_true, ↓reduceIte]
  | succ k ih =>
    intro six idx hk hle table
    have hltA : idx.val < addrs6.length := by omega
    have hlt8 : idx.val < 8 := by omega
    obtain ⟨c, hc, hcv⟩ := ok_of_spec (Slice.index_usize_spec addrs6 idx hltA)
    obtain ⟨a', ha', ha'v⟩ := ok_of_spec (Array.update_spec six.addresses idx c (by scalar_tac))
    obtain ⟨as', has', has'v⟩ := ok_of_spec
      (Array.update_spec six.assigned idx (reportedSix old c.address).1 (by scalar_tac))
    obtain ⟨dp', hdp', hdp'v⟩ := ok_of_spec
      (Array.update_spec six.deprecated idx (reportedSix old c.address).2.1 (by scalar_tac))
    obtain ⟨refused, hreported⟩ := reported_run old c.address small
    obtain ⟨rf', hrf', -⟩ := ok_of_spec (Array.update_spec six.refused idx refused (by scalar_tac))
    obtain ⟨du', hdu', hdu'v⟩ := ok_of_spec
      (Array.update_spec six.duplicate idx (reportedSix old c.address).2.2 (by scalar_tac))
    obtain ⟨idx1, hidx1, hidx1v⟩ := ok_of_spec (Usize.add_spec (x := idx) (y := 1#usize) (by scalar_tac))
    have h1 : idx1.val = idx.val + 1 := by simpa using hidx1v
    have hlenA : six.addresses.val.length = 8 := six.addresses.property
    have hlenAs : six.assigned.val.length = 8 := six.assigned.property
    have hlenDp : six.deprecated.val.length = 8 := six.deprecated.property
    have hlenDu : six.duplicate.val.length = 8 := six.duplicate.property
    have asked : addrs6.val.take (idx.val + 1) = addrs6.val.take idx.val ++ [c] := by
      rw [List.take_succ_eq_append_getElem hltA, hcv]
    have next : ConfiguredTable addrs6 old
        { six with addresses := a', assigned := as', deprecated := dp', refused := rf', duplicate := du' } idx1 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · show a'.val.take idx1.val = _
        rw [h1, ha'v, Array.set_val_eq, take_set_succ _ _ _ (by omega), table.addresses, asked]
      · show as'.val.take idx1.val = _
        rw [h1, has'v, Array.set_val_eq, take_set_succ _ _ _ (by omega), table.assigned, asked]
        simp
      · show dp'.val.take idx1.val = _
        rw [h1, hdp'v, Array.set_val_eq, take_set_succ _ _ _ (by omega), table.deprecated, asked]
        simp
      · show du'.val.take idx1.val = _
        rw [h1, hdu'v, Array.set_val_eq, take_set_succ _ _ _ (by omega), table.duplicate, asked]
        simp
    obtain ⟨six', count, run, rest⟩ := ih _ idx1 (by omega) (by omega) next
    refine ⟨six', count, ?_, rest⟩
    rw [Ip.configure6_loop, configured_places, bind_ok]
    have hcond : ((idx < Slice.len addrs6) && (idx < 8#usize)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by show idx.val < addrs6.length; omega, by show idx.val < 8; omega⟩
    simp only [hcond, ↓reduceIte, hc, hreported, ha', has', hdp', hrf', hdu', hidx1, bind_ok,
      Std.uncurry_apply_pair]
    exact run

/-- `Ip::configure6`'s loop answers with that table and keeps the router and the count of changes. -/
theorem configure6_loop_table (addrs6 : Slice Cidr6) (old : Configured6) (small : old.len.val ≤ 8) :
    ∃ six count, Ip.configure6_loop addrs6 old old 0#usize = ok (six, count) ∧
      count.val = min addrs6.length 8 ∧ six.router = old.router ∧ six.changes = old.changes ∧
      ConfiguredTable addrs6 old six count :=
  configure6_loop_from addrs6 old small _ old 0#usize rfl (Nat.zero_le _) ⟨rfl, rfl, rfl, rfl⟩

end IpLayerSix

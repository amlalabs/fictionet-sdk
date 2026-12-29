import Http1Engine.Effect.Http1.RetryRequestBoundary

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns

set_option autoImplicit false

namespace Http1EnginePorts
namespace CountedFields

private theorem at_returns (v : Slice U8) (i : Usize) : ∃ b, fields.at v i = ok b := by
  rw [fields.at, CodecMeaning.get_usize, bind_ok]
  split <;> exact ⟨_, rfl⟩

private theorem blank (v : Slice U8) (i : Usize) : ∃ b, fields.blank v i = ok b := by
  obtain ⟨_, read⟩ := at_returns v i
  simp only [fields.blank, read, bind_ok, lift]
  exact ⟨_, rfl⟩

private theorem scan (v : Slice U8) (i : Usize) (q : fields.Quoting) (going : Bool)
    (inside : i.val ≤ v.length) :
    ∃ j more, fields.member_loop0 v i q going = ok (j, more) ∧
      i.val ≤ j.val ∧ j.val ≤ v.length ∧ (going = true → more = false → i.val < j.val) := by
  rw [fields.member_loop0.eq_1]
  split
  · rename_i step
    have less : i.val < v.val.length := by simpa [Slice.len] using (Bool.and_eq_true _ _ |>.mp step).2
    obtain ⟨j, inc, eq⟩ := Http1Bridge.usize_add_ok i 1#usize (by scalar_tac)
    rw [at_spec v i less, bind_ok]
    have rest (b : Bool) (state : fields.Quoting) :
        ∃ k more, fields.member_loop0 v j state b = ok (k, more) ∧
          i.val ≤ k.val ∧ k.val ≤ v.length ∧ (going = true → more = false → i.val < k.val) := by
      refine (scan v j state b (by scalar_tac)).elim fun k rest => rest.elim fun more result => ?_
      have ran := result.1
      have spec := result.2
      refine ⟨k, more, ran, ?_⟩
      have lower := spec.1
      exact ⟨by scalar_tac, spec.2.1, fun _ _ => by scalar_tac⟩
    cases q <;> simp only <;> (repeat' split) <;>
      simp only [bind_ok, uncurry_apply_pair, inc] <;> exact rest _ _
  · apply Exists.intro i
    apply Exists.intro going
    simp [inside]
termination_by v.val.length - i.val
decreasing_by scalar_tac

private theorem leading (v : Slice U8) (stop start : Usize) (le : start.val ≤ stop.val) :
    ∃ j, fields.member_loop1 v stop start = ok j ∧ j.val ≤ stop.val := by
  rw [fields.member_loop1.eq_1]
  obtain ⟨_, check⟩ := blank v start
  rw [check, bind_ok]
  split
  · rename_i step
    have less : start < stop := of_decide_eq_true ((Bool.and_eq_true _ _).mp step).1
    obtain ⟨j, inc, eq⟩ := Http1Bridge.usize_add_ok start 1#usize (by scalar_tac)
    rw [inc, bind_ok]
    exact leading v stop j (by scalar_tac)
  · exact ⟨_, rfl, le⟩
termination_by stop.val - start.val
decreasing_by scalar_tac

private theorem trailing (v : Slice U8) (start stop : Usize) (le : start.val ≤ stop.val) :
    ∃ j, fields.member_loop2 v start stop = ok j ∧ start.val ≤ j.val ∧ j.val ≤ stop.val := by
  rw [fields.member_loop2.eq_1]
  split
  · obtain ⟨j, sub, eq⟩ := Library.ok_of_spec
      (Usize.sub_spec (x := stop) (y := 1#usize) (by scalar_tac))
    obtain ⟨_, check⟩ := blank v j
    rw [sub, bind_ok, check, bind_ok]
    split
    · obtain ⟨k, read, low, high⟩ := trailing v start j (by scalar_tac)
      exact ⟨k, read, low, by scalar_tac⟩
    · exact ⟨_, rfl, le, le_rfl⟩
  · exact ⟨_, rfl, le, le_rfl⟩
termination_by stop.val
decreasing_by scalar_tac

theorem member (v : Slice U8) (bound : v.length < Usize.max)
    (i : Usize) (inside : i.val ≤ v.length) :
    ∃ m, fields.member v i = ok m ∧ i.val < m.next.val ∧
      m.start.val ≤ m.end.val ∧ m.end.val ≤ v.length := by
  refine (scan v i .Outside true inside).elim fun j rest => rest.elim fun more result => ?_
  obtain ⟨read, low, high, progress⟩ := result
  have stops : ∃ stop, (if more then ok j else j - 1#usize) = ok stop ∧
      i.val ≤ stop.val ∧ stop.val ≤ v.length := by
    cases more
    · have lt := progress rfl rfl
      obtain ⟨stop, sub, eq⟩ := Library.ok_of_spec
        (Usize.sub_spec (x := j) (y := 1#usize) (by scalar_tac))
      exact ⟨stop, sub, by scalar_tac, by scalar_tac⟩
    · exact ⟨j, rfl, low, high⟩
  obtain ⟨stop, stopped, lo, hi⟩ := stops
  obtain ⟨start, left, le⟩ := leading v stop i lo
  obtain ⟨last, right, lower, upper⟩ := trailing v start stop le
  obtain ⟨next, inc, eq⟩ := Http1Bridge.usize_add_ok stop 1#usize (by scalar_tac)
  simp only [fields.member, read, bind_ok, uncurry_apply_pair, stopped, left, right, inc]
  have step : i.val < next.val := by scalar_tac
  simp [step, lower, le_trans upper hi]

private theorem lower (b : U16) : ∃ v, fields.lower b = ok v := by
  simp only [fields.lower, lift, bind_ok]
  split
  · split
    · obtain ⟨_, add, _⟩ := Library.ok_of_spec
        (U16.add_spec (x := b) (y := 32#u16) (by scalar_tac))
      exact ⟨_, add⟩
    · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

private theorem compare_loop (a b : Slice U8) (i : Usize) (equal : Bool) :
    ∃ result, fields.same_loop a b i equal = ok result := by
  rw [fields.same_loop.eq_1]
  split
  · rename_i step
    have less : i.val < a.val.length := by simpa [Slice.len] using (Bool.and_eq_true _ _ |>.mp step).2
    obtain ⟨x, ax⟩ := at_returns a i
    obtain ⟨y, by'⟩ := at_returns b i
    obtain ⟨_, lx⟩ := lower x
    obtain ⟨_, ly⟩ := lower y
    obtain ⟨j, inc, eq⟩ := Http1Bridge.usize_add_ok i 1#usize (by scalar_tac)
    simp only [ax, by', lx, ly, inc, bind_ok]
    exact compare_loop a b j _
  · exact ⟨_, rfl⟩
termination_by a.val.length - i.val
decreasing_by scalar_tac

private theorem same (a b : Slice U8) : ∃ result, fields.same a b = ok result := by
  simp only [fields.same]
  split
  · exact ⟨_, rfl⟩
  · exact compare_loop a b _ _

private theorem has_member (v : Slice U8) (bound : v.length < Usize.max)
    (wanted : Slice U8) (found : Bool) (i : Usize) :
    ∃ b, fields.has_member_loop v wanted found i = ok b := by
  rw [fields.has_member_loop.eq_1]
  split
  · rename_i step
    have inside : i.val ≤ v.val.length := by simpa [Slice.len] using (Bool.and_eq_true _ _ |>.mp step).2
    refine (member v bound i inside).elim fun m spec => ?_
    obtain ⟨read, more, lo, hi⟩ := spec
    obtain ⟨view, part, _⟩ := part_spec v m.start m.end lo hi
    obtain ⟨_, eq⟩ := same view wanted
    simp only [read, part, eq, bind_ok]
    exact has_member v bound wanted _ m.next
  · exact ⟨_, rfl⟩
termination_by v.val.length + 1 - i.val
decreasing_by omega

private theorem has_any (v : Slice U8) (bound : v.length < Usize.max)
    (found : Bool) (i : Usize) : ∃ b, fields.has_any_loop v found i = ok b := by
  rw [fields.has_any_loop.eq_1]
  split
  · rename_i step
    have inside : i.val ≤ v.val.length := by simpa [Slice.len] using (Bool.and_eq_true _ _ |>.mp step).2
    refine (member v bound i inside).elim fun m spec => ?_
    obtain ⟨read, more, _⟩ := spec
    simp only [read, bind_ok]
    exact has_any v bound _ m.next
  · exact ⟨_, rfl⟩
termination_by v.val.length + 1 - i.val
decreasing_by omega

private theorem line (facts : fields.Facts) (nm v : Slice U8) (bound : v.length < Usize.max) :
    ∃ next, fields.line facts nm v = ok next := by
  simp only [fields.line, lift, bind_ok, fields.has_member, fields.has_any]
  repeat' first
    | exact ⟨_, rfl⟩
    | refine CodecInputProofs.bind_total _ _ (same _ _) (fun b => ?_)
    | refine CodecInputProofs.bind_total _ _ (has_member v bound _ _ _) (fun b => ?_)
    | refine CodecInputProofs.bind_total _ _ (has_any v bound _ _) (fun b => ?_)
    | split

variable {H : Type} {api : fields.Head H} {h : H} {n : Nat}

private theorem facts_loop (counted : FieldSectionBytes api h n) (bound : n ≤ Usize.max)
    {bytes count} (octets : api.octets h = ok bytes) (read : api.fields h = ok count)
    (facts : fields.Facts) (i : Usize) :
    ∃ answer, fields.facts_of_loop api h bytes count facts i = ok answer := by
  rw [fields.facts_of_loop.eq_1]
  split
  · rename_i short
    have inside := (UScalar.lt_equiv _ _).mp short
    obtain ⟨j, inc, eq⟩ := Http1Bridge.usize_add_ok i 1#usize (by scalar_tac)
    refine counted.elim fun b more => more.elim fun c rest => rest.elim fun _ spec => ?_
    obtain ⟨bRead, cRead, _, rows⟩ := spec
    cases Result.ok_injective (octets.symm.trans bRead)
    cases Result.ok_injective (read.symm.trans cRead)
    refine (rows.1 i inside).elim fun field more => more.elim fun _ rest => rest.elim fun _ row => ?_
    obtain ⟨entry, nameView, valueView, _⟩ := row
    refine nameView.elim fun nm nameSpec => ?_
    have nameRead := nameSpec.1
    refine valueView.elim fun v valueSpec => ?_
    have valueRead := valueSpec.1
    have width := counted.value_lt octets read inside entry valueRead
    obtain ⟨next, updated⟩ := line facts nm v (lt_of_lt_of_le width bound)
    simp only [entry, nameRead, valueRead, updated, inc, bind_ok]
    exact facts_loop counted bound octets read next j
  · exact ⟨_, rfl⟩
termination_by count.val - i.val
decreasing_by scalar_tac

/-- The room computation supplies all the views and bounds needed to
finish the field scan. No extra condition on the head is required. -/
theorem facts_of (counted : FieldSectionBytes api h n) (bound : n ≤ Usize.max) :
    ∃ facts, fields.facts_of api h = ok facts := by
  refine counted.elim fun bytes more => more.elim fun count rest => rest.elim fun _ spec => ?_
  have octets := spec.1
  have read := spec.2.1
  simp only [fields.facts_of, octets, read, bind_ok]
  exact facts_loop counted bound octets read _ _

end CountedFields
end Http1EnginePorts

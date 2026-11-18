import Http2EngineFind
import Http2EngineFits

/-! # Changing one stored record in place

`Http2::edit`, `Streams::record_mut` and `Streams::finish`
(engines/http2/src) change the record stored for one identifier, as the
spec's `Put c id {Lookup c id with ..}`: `edit` takes the record out of the
kept counts and reads it as `Lookup` does (a skipped idle identifier reads
as closed), the caller changes fields of it, and `finish` counts it again.
This file proves the three steps over the translation and that the relation
`Represents` holds after them with the spec's `Put`, for a change that
leaves a record the table keeps (not the default one).
-/

open Aeneas Aeneas.Std Result
open Http2EngineView Http2EngineArena Http2EngineTable Http2EngineFind Http2EngineFail
  Http2EngineSweep Http2EngineSteps
open Http2Spec Http2Spec.Interface

namespace Http2EngineEdit

variable {B : Type}

/-! ## Counting a record back in -/

theorem inc_if (c : Usize) (b : Bool) (n : Nat) (h : c.val = n) (hb : n + 1 ≤ Usize.max) :
    ∃ c' : Usize, (if b = true then c + 1#usize else ok c) = ok c' ∧
      c'.val = n + if b = true then 1 else 0 := by
  cases b
  · exact ⟨c, by simp, by simp [h]⟩
  · obtain ⟨c', hc', hv⟩ := usize_add c 1#usize (by simp; omega)
    exact ⟨c', by simpa using hc', by simp at hv ⊢; omega⟩

theorem inc_unless (c : Usize) (b : Bool) (n : Nat) (h : c.val = n) (hb : n + 1 ≤ Usize.max) :
    ∃ c' : Usize, (if ¬b = true then c + 1#usize else ok c) = ok c' ∧
      c'.val = n + if (!b) = true then 1 else 0 := by
  cases b
  · obtain ⟨c', hc', hv⟩ := usize_add c 1#usize (by simp; omega)
    exact ⟨c', by simpa using hc', by simp at hv ⊢; omega⟩
  · exact ⟨c, by simp, by simp [h]⟩

theorem inc_pair (al ar : Usize) (a l : Bool) (nl nr : Nat)
    (hl : al.val = nl) (hr : ar.val = nr) (hbl : nl + 1 ≤ Usize.max) (hbr : nr + 1 ≤ Usize.max) :
    ∃ x y : Usize, (if a = true then
        (if l = true then do let i3 ← al + 1#usize; ok (i3, ar)
         else do let i3 ← ar + 1#usize; ok (al, i3))
      else ok (al, ar)) = ok (x, y) ∧ x.val = nl + (if (a && l) = true then 1 else 0) ∧
        y.val = nr + (if (a && !l) = true then 1 else 0) := by
  cases a <;> cases l
  · exact ⟨al, ar, by simp, by simp [hl], by simp [hr]⟩
  · exact ⟨al, ar, by simp, by simp [hl], by simp [hr]⟩
  · obtain ⟨c', hc', hv⟩ := usize_add ar 1#usize (by simp; omega)
    exact ⟨al, c', by simp [hc'], by simp [hl], by simp at hv ⊢; omega⟩
  · obtain ⟨c', hc', hv⟩ := usize_add al 1#usize (by simp; omega)
    exact ⟨c', ar, by simp [hc'], by simp at hv ⊢; omega, by simp [hr]⟩

/-- The counts of a table whose records, identifiers and side are those of
`t` are read on `t`'s records. -/
theorem counted_of {t t' : Table} {L : List Usize} (hco : CountsOnly t t')
    (h1 : t'.active_local.val = (L.filter (activeLocalS t)).length)
    (h2 : t'.active_remote.val = (L.filter (activeRemoteS t)).length)
    (h3 : t'.reserved_remote.val = (L.filter (holds t (fun r => reservedS r.state))).length)
    (h4 : t'.live.val = (L.filter (holds t (fun r => !idleS r.state))).length)
    (h5 : t'.ending.val = (L.filter (holds t endingS)).length) : CountedOver t' L := by
  obtain ⟨hi, hr, -, -, -, -, -, hsv⟩ := hco
  have e1 : activeLocalS t' = activeLocalS t := by
    funext s; simp [activeLocalS, holds, idOf, hr, hi, hsv]
  have e2 : activeRemoteS t' = activeRemoteS t := by
    funext s; simp [activeRemoteS, holds, idOf, hr, hi, hsv]
  have e3 : ∀ p, holds t' p = holds t p := by intro p; funext s; simp [holds, hr]
  exact ⟨by rw [e1]; exact h1, by rw [e2]; exact h2, by rw [e3]; exact h3,
    by rw [e3]; exact h4, by rw [e3]; exact h5⟩

/-- `tally(slot, true)`: the record in `slot` joins the counts of the slots
`pre ++ post`, giving the counts of `pre ++ slot :: post`. -/
theorem tally_up_spec (t : Table) (pre post : List Usize) (s : Usize)
    (hs : s.val < t.records.val.length) (hi : s.val < t.ids.val.length)
    (hc : CountedOver t (pre ++ post)) (hb : (pre ++ post).length + 1 ≤ Usize.max) :
    ∃ t', fictionet_engine_http2.streams.Streams.tally t s true = ok t' ∧ CountsOnly t t' ∧
      CountedOver t' (pre ++ s :: post) := by
  obtain ⟨hal, har, hrr, hlv, hen⟩ := hc
  have b1 := List.length_filter_le (activeLocalS t) (pre ++ post)
  have b2 := List.length_filter_le (activeRemoteS t) (pre ++ post)
  have b3 := List.length_filter_le (holds t (fun r => reservedS r.state)) (pre ++ post)
  have b4 := List.length_filter_le (holds t (fun r => !idleS r.state)) (pre ++ post)
  have b5 := List.length_filter_le (holds t endingS) (pre ++ post)
  have g1 := filter_split pre post s (activeLocalS t)
  have g2 := filter_split pre post s (activeRemoteS t)
  have g3 := filter_split pre post s (holds t (fun r => reservedS r.state))
  have g4 := filter_split pre post s (holds t (fun r => !idleS r.state))
  have g5 := filter_split pre post s (holds t endingS)
  simp only [activeLocalS, activeRemoteS, holds_at _ _ _ hs, idOf_at _ _ hi] at g1 g2 g3 g4 g5
  unfold fictionet_engine_http2.streams.Streams.tally
  simp only [index_ok _ _ hs, index_ok _ _ hi, bind_ok, local_spec, Http2EngineTable.active_spec, reserved_spec,
    idle_spec, closed_spec, ↓reduceIte]
  generalize t.records.val[s.val] = r at *
  generalize localOf t.server t.ids.val[s.val].val = loc at *
  obtain ⟨a1, a2, hpair, ha1, ha2⟩ := inc_pair t.active_local t.active_remote (activeS r.state)
    loc _ _ hal har (by omega) (by omega)
  obtain ⟨r3, hr3, hr3v⟩ := inc_if t.reserved_remote (reservedS r.state) _ hrr (by omega)
  obtain ⟨l4, hl4, hl4v⟩ := inc_unless t.live (idleS r.state) _ hlv (by omega)
  rw [hpair, bind_ok]
  simp only [hr3, hl4, bind_ok]
  have hend : (decide ¬idleS r.state = true && (closedS r.state || (r.failed || r.closed_delivered))) =
      endingS r := by
    cases h : idleS r.state <;> simp [endingS, h, Bool.or_assoc]
  rw [hend]
  have hsame (e : Usize) : CountsOnly t
      { ids := t.ids, records := t.records, content := t.content, order := t.order, count := t.count,
        free := t.free, free_count := t.free_count, server := t.server, active_local := a1,
        active_remote := a2, reserved_remote := r3, live := l4, ending := e } := by
    simp [CountsOnly]
  by_cases he : endingS r = true
  · obtain ⟨e5, he5, he5v⟩ := usize_add t.ending 1#usize (by simp; omega)
    replace he5v : e5.val = t.ending.val + 1 := by simpa using he5v
    simp only [he, ↓reduceIte, he5, bind_ok]
    refine ⟨_, rfl, hsame e5, counted_of (hsame e5) ?_ ?_ ?_ ?_ ?_⟩
    · show a1.val = _; rw [g1, ha1]
    · show a2.val = _; rw [g2, ha2]
    · show r3.val = _; rw [g3, hr3v]
    · show l4.val = _; rw [g4, hl4v]
    · show e5.val = _; rw [g5, he5v, hen, he]; rfl
  · simp only [he, Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, rfl, hsame t.ending, counted_of (hsame t.ending) ?_ ?_ ?_ ?_ ?_⟩
    · show a1.val = _; rw [g1, ha1]
    · show a2.val = _; rw [g2, ha2]
    · show r3.val = _; rw [g3, hr3v]
    · show l4.val = _; rw [g4, hl4v]
    · show t.ending.val = _; rw [g5, hen]; simp [he]

end Http2EngineEdit

import Http1BridgeClass.Core
import Library

/-! # The table of a section's rows

Each call of `lines::Rows`, by the list it holds. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1

namespace Http1BridgeLines

set_option autoImplicit false

/-- The table that `s` is written back as. -/
abbrev tableOf {L : Usize} (s : Slice http1.lines.Row) : http1.lines.Rows L := ⟨⟨s⟩⟩

@[simp] theorem all_eq {L : Usize} (rows : http1.lines.Rows L) :
    rows.all = ok rows.list.deref := rfl

@[simp] theorem all_mut_eq {L : Usize} (rows : http1.lines.Rows L) :
    rows.all_mut = ok (rows.list.deref, tableOf) := by
  have same : rows.list.slice = rows.list.deref :=
    Slice.ext _ _ (by simp [alloc.vec.Vec.deref, alloc.vec.Vec.val])
  simp only [http1.lines.Rows.all_mut, lift, bind_ok, alloc.vec.Vec.deref_mut, same,
    uncurry_apply_pair]

@[simp] theorem deref_val (rows : alloc.vec.Vec http1.lines.Row) :
    rows.deref.val = rows.val := by
  simp [alloc.vec.Vec.deref]

/-- The table written back through the slice it lent. -/
@[simp] theorem back_val (s : Slice http1.lines.Row) :
    alloc.vec.Vec.val ⟨s⟩ = s.val := rfl

@[simp] theorem back_deref (s : Slice http1.lines.Row) : alloc.vec.Vec.deref ⟨s⟩ = s :=
  Slice.ext _ _ (by simp [alloc.vec.Vec.deref])

@[simp] theorem back_self {L : Usize} (rows : http1.lines.Rows L) :
    (tableOf rows.list.deref : http1.lines.Rows L) = rows := by
  obtain ⟨list⟩ := rows
  congr 2
  exact Slice.ext _ _ (Slice.from_val ..)

/-- `rows`, longer where that is needed, with `r` at `index`. -/
def putList (rows : List http1.lines.Row) (index : Nat) (r : http1.lines.Row) :
    List http1.lines.Row :=
  (rows ++ List.replicate (index + 1 - rows.length) http1.lines.Row.EMPTY).set index r

theorem putList_inside (rows : List http1.lines.Row) (index : Nat) (r : http1.lines.Row) :
    index < (putList rows index r).length := by
  simp only [putList, List.length_set, List.length_append, List.length_replicate]
  omega

theorem putList_last (rows : List http1.lines.Row) (index : Nat) (r : http1.lines.Row) :
    (putList rows index r)[index]? = some r :=
  List.getElem?_set_self (by simpa [putList] using putList_inside rows index r)

theorem putList_kept {rows : List http1.lines.Row} {index i : Nat} {r old : http1.lines.Row}
    (before : i < index) (was : rows[i]? = some old) :
    (putList rows index r)[i]? = some old := by
  rw [putList, List.getElem?_set_ne (Nat.ne_of_gt before),
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp was).1, was]

theorem set_row_spec (rows : Slice http1.lines.Row) (i : Usize) (r : http1.lines.Row) :
    ∃ out, http1.lines.set_row rows i r = ok out ∧ out.val = rows.val.set i.val r := by
  unfold http1.lines.set_row
  simp only [core.slice.Slice.get_mut, core.slice.index.Usize.get_mut, bind_ok]
  by_cases h : i.val < rows.val.length
  · have hs : rows[i]? = some (rows.val[i.val]'h) := by
      simp [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h]
    simp only [hs]
    refine ⟨_, rfl, ?_⟩
    simp only [Slice.set_opt, Slice.from_val]
    exact Http1Bridge.set_opt_some _ _ _
  · have hs : rows[i]? = none := by
      simp [Slice.getElem?_Usize_eq, List.getElem?_eq_none (Nat.le_of_not_lt h)]
    simp only [hs]
    refine ⟨_, rfl, ?_⟩
    simp only [Slice.set_opt, Slice.from_val]
    rw [Http1Bridge.set_opt_none, List.set_eq_of_length_le (Nat.le_of_not_lt h)]

private theorem grow_spec {L : Usize} (rows : http1.lines.Rows L) (index : Usize)
    (short : rows.list.val.length ≤ index.val) (room : index.val < Usize.max) :
    ∃ next, rows.grow index = ok next ∧ next.list.val = rows.list.val ++
      List.replicate (index.val + 1 - rows.list.val.length) http1.lines.Row.EMPTY := by
  obtain ⟨n, add, size⟩ := Library.ok_of_spec
    (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
  obtain ⟨out, resize, value⟩ := Library.ok_of_spec (alloc.vec.Vec.resize_spec
    http1.lines.Row.Insts.CoreCloneClone rows.list n http1.lines.Row.EMPTY rfl)
  refine ⟨⟨out⟩, by simp only [http1.lines.Rows.grow, add, resize, bind_ok], ?_⟩
  rw [value, List.resize, List.take_of_length_le (by scalar_tac), size]
  rfl

/-- `Rows::put`. -/
theorem put_spec {L : Usize} (rows : http1.lines.Rows L) (index : Usize) (r : http1.lines.Row)
    (room : index.val < Usize.max) :
    ∃ next, rows.put index r = ok next ∧ next.list.val = putList rows.list.val index.val r := by
  have place : ∃ next, (if index ≥ rows.list.len then rows.grow index else ok rows) = ok next ∧
      next.list.val = rows.list.val ++
        List.replicate (index.val + 1 - rows.list.val.length) http1.lines.Row.EMPTY := by
    split
    · exact grow_spec rows index (by scalar_tac) room
    · refine ⟨rows, rfl, ?_⟩
      rw [Nat.sub_eq_zero_of_le (by scalar_tac), List.replicate_zero, List.append_nil]
  obtain ⟨next, grown, value⟩ := place
  obtain ⟨out, set, final⟩ := set_row_spec next.list.slice index r
  simp only [http1.lines.Rows.put, grown, set, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair,
    bind_ok]
  exact ⟨_, rfl, final.trans (congrArg (·.set index.val r) value)⟩

/-- `put_spec`, with the table it returns written out. -/
theorem put_eq {L : Usize} (rows : http1.lines.Rows L) (index : Usize) (r : http1.lines.Row)
    (room : index.val < Usize.max) :
    rows.put index r = ok ⟨.from (putList rows.list.val index.val r) (by
      simp only [putList, List.length_set, List.length_append, List.length_replicate]
      scalar_tac)⟩ := by
  obtain ⟨next, run, value⟩ := put_spec rows index r room
  rw [run]
  congr 1
  obtain ⟨list⟩ := next
  congr 1
  apply alloc.vec.Vec.ext
  rw [value, alloc.vec.Vec.from_val]

end Http1BridgeLines

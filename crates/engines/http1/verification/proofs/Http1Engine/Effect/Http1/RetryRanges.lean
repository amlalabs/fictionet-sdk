import Http1Engine.Effect.Http1.RetrySingleRow

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1Bridge http1.send

set_option autoImplicit false

namespace Http1EnginePorts.Sender.Ranges

/-- The length of the recorded spans, counting a comma after each. -/
def cost (rs : List http1.send.Range) :=
  (rs.map (fun r => r.end.val - r.start.val + 1)).sum

private theorem length_le (rs : List http1.send.Range) : rs.length ≤ cost rs := by
  induction rs with
  | nil => exact le_rfl
  | cons r rs ih =>
    simp only [cost, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

theorem record (rs : alloc.vec.Vec http1.send.Range) (start stop : Usize)
    (room : cost rs.val ≤ start.val) (progress : start.val < stop.val) :
    ∃ next, alloc.vec.Vec.push rs (http1.send.Range.mk start stop) = ok next ∧
      cost next.val ≤ stop.val + 1 := by
  have fit : rs.val.length < Usize.max :=
    lt_of_lt_of_le (lt_of_le_of_lt ((length_le _).trans room) progress) (by scalar_tac)
  obtain ⟨_, add, data⟩ := Library.ok_of_spec
    (alloc.vec.Vec.push_spec rs (http1.send.Range.mk start stop) fit)
  refine ⟨_, add, ?_⟩
  simp only [cost, data, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_singleton] at *
  omega

theorem get (rs : Slice http1.send.Range) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice http1.send.Range) rs i =
      ok rs.val[i.val]? := by
  simp [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq]

theorem step (rs : Slice http1.send.Range) (i : Usize) (lt : i < rs.len) :
    ∃ j, i + 1#usize = ok j ∧ j.val = i.val + 1 ∧
      rs.val[i.val]? = some (rs.val[i.val]'(by simpa using lt)) := by
  obtain ⟨j, add, size⟩ := usize_add_ok i 1#usize (by scalar_tac)
  exact ⟨j, add, by simpa using size, List.getElem?_eq_getElem (by simpa using lt)⟩

end Http1EnginePorts.Sender.Ranges

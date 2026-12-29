import Http1Engine.Effect.Http1.RetryRanges
import Http1Engine.Effect.Http1.RetryAppend

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1Bridge http1.send

set_option autoImplicit false

namespace Http1EnginePorts.Sender.Protocol

/-- The range cost counts one more comma than the output needs.
After the first range the next comma goes before the next span. -/
private theorem write (bytes : Slice U8) (rs : Slice http1.send.Range) (out : alloc.vec.Vec U8)
    (i : Usize) (budget : out.val.length + (if i != 0#usize then 1 else 0) +
      Ranges.cost (rs.val.drop i.val) ≤ Usize.max + 1) :
    ∃ next, http1.send.canonical_protocols_loop bytes rs out i = ok next := by
  rw [http1.send.canonical_protocols_loop.eq_1]
  split
  · rename_i lt
    obtain ⟨j, inc, step, entry⟩ := Ranges.step rs i lt
    have inside : i.val < rs.val.length := by simpa using lt
    let r := rs.val[i.val]
    have cost : Ranges.cost (rs.val.drop i.val) =
        r.end.val - r.start.val + 1 + Ranges.cost (rs.val.drop j.val) := by
      rw [List.drop_eq_getElem_cons inside, step]
      simp only [Ranges.cost, r, List.map_cons, List.sum_cons]
    rw [cost] at budget
    obtain ⟨sep, push, low⟩ := comma out (i != 0#usize) (by
      intro yes
      rw [ite_eq_left yes] at budget
      omega)
    obtain ⟨v, view, data⟩ := part_spec bytes r.start r.end
    have len : v.val.length ≤ r.end.val - r.start.val := by
      rw [data, Http1Bridge.range]
      split
      · rw [List.length_drop, List.length_take]; omega
      · exact Nat.zero_le _
    obtain ⟨next, add, size⟩ := append sep v (by change sep.val.length + v.val.length ≤ _; omega)
    dsimp only [r] at view
    simp only [Ranges.get, entry, push, view, add, inc, bind_ok]
    exact write bytes rs next j (by rw [size, List.length_append]; split <;> omega)
  · exact ⟨_, rfl⟩
termination_by rs.val.length - i.val
decreasing_by scalar_tac

theorem canonical (bytes : Slice U8) (rs : alloc.vec.Vec http1.send.Range)
    (size : Ranges.cost rs.val ≤ Usize.max + 1) :
    ∃ out, http1.send.canonical_protocols bytes (alloc.vec.Vec.deref rs) = ok out := by
  apply write
  simpa [alloc.vec.Vec.new, alloc.vec.Vec.deref] using size

end Http1EnginePorts.Sender.Protocol

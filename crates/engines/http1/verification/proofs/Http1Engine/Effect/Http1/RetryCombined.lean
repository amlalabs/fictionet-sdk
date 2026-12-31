import Http1Engine.Effect.Http1.RetryAppend

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1Bridge http1.send Http1Rfc.SendHead

set_option autoImplicit false

namespace Http1EnginePorts.Sender

variable {h : Headers} {src : Slice http1.lines.Row} {fs : List Http1Spec.Field}

private def remaining (fs : List Http1Spec.Field) (i : Nat) :=
  ((fs.drop i).map (fun f => f.value.length + 1)).sum

/-- Reserve a comma for each row still to visit. Even the first
matching row and those skipped by the name test fit this bound. -/
private theorem combine (chain : Chained h src fs) (count : h.count.val = fs.length)
    (nm : Slice U8) (out : alloc.vec.Vec U8) (found : Bool) (i : Usize)
    (room : out.val.length + remaining fs i.val ≤ Usize.max) :
    ∃ result, Headers.combined_loop h.bytes h.rows h.count h.section nm out found i = ok result := by
  rw [Headers.combined_loop.eq_1]
  split
  · have inside : i.val < fs.length := by scalar_tac
    obtain ⟨_, read⟩ := name_returns h i
    obtain ⟨v, value, data⟩ := chain.value i inside
    have len : v.val.length = fs[i.val].value.length := by rw [← data, sb, Http1ChunkLine.specBytes_length]
    obtain ⟨j, inc, step⟩ := usize_add_ok i 1#usize (by scalar_tac)
    have budget : remaining fs i.val = v.val.length + 1 + remaining fs j.val := by
      simp only [remaining, List.drop_eq_getElem_cons inside, List.map_cons, List.sum_cons, len, step]
      rfl
    rw [budget] at room
    obtain ⟨sep, push, low⟩ := comma out found (by intros; omega)
    have one : sep.val.length ≤ out.val.length + 1 := by split at low <;> omega
    obtain ⟨next, add, size⟩ := append sep v (by change sep.val.length + v.val.length ≤ _; omega)
    have skip := combine chain count nm out found j (by omega)
    have more := combine chain count nm next true j (by rw [size, List.length_append]; omega)
    cases h
    simp only [read, send_same_spec, push, value, add, inc, bind_ok]
    split <;> simp only [bind_ok, uncurry_apply_pair]
    · exact more
    · exact skip
  · exact ⟨_, rfl⟩
termination_by h.count.val - i.val
decreasing_by all_goals scalar_tac

theorem combined_value (chain : Chained h src fs) (count : h.count.val = fs.length)
    (nm : Slice U8) : ∃ value, Headers.combined h nm = ok value := by
  obtain ⟨⟨_, _⟩, run⟩ := combine chain count nm (alloc.vec.Vec.new U8) false 0#usize (by
    change 0 + remaining fs 0 ≤ Usize.max
    simpa [remaining] using chain.size)
  simp only [Headers.combined, run, bind_ok, uncurry_apply_pair]
  split <;> exact ⟨_, rfl⟩

theorem combined (chain : Chained h src fs) (count : h.count.val = fs.length)
    (key : U8) (nm : Slice U8) :
    ∃ value, Headers.combined_known h key nm = ok value := by
  simp only [Headers.combined_known, Headers.lines, Head.lines_of_spec, bind_ok]
  split
  · exact ⟨_, rfl⟩
  · exact combined_value chain count nm

end Http1EnginePorts.Sender

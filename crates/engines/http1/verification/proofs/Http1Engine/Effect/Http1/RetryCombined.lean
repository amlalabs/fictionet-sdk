import Http1Engine.Effect.Http1.RetryTe

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1Bridge http1.send Http1Rfc.SendHead

set_option autoImplicit false

namespace Http1EnginePorts.Sender

variable {h : Headers} {src : Slice http1.lines.Row} {fs : List Http1Spec.Field}

private theorem value_length (chain : Chained h src fs) (i : Usize) (inside : i.val < fs.length) :
    ∃ v, Headers.value h i = ok v ∧ v.val.length = fs[i.val].value.length := by
  obtain ⟨r, read, eq, _⟩ := chain.rows.read i.val inside
  simp only [Headers.value, Http1BridgeLines.row_spec, read, Option.getD_some, lift, bind_ok]
  obtain ⟨v, partRead, data⟩ := part_spec h.bytes (UScalar.cast .Usize r.value_start)
    (UScalar.cast .Usize r.value_end)
  refine ⟨_, partRead, ?_⟩
  have same : sb v = fs[i.val].value := by
    rw [sb, data, Head.cast32, Head.cast32, eq]
    exact chain.lines.value _ inside
  rw [← same, sb, Http1ChunkLine.specBytes_length]

private theorem comma (out : alloc.vec.Vec U8) (found : Bool) (room : out.val.length < Usize.max) :
    ∃ next, (if found then alloc.vec.Vec.push out 44#u8 else ok out) = ok next ∧
      next.val.length ≤ out.val.length + 1 := by
  split
  · obtain ⟨_, run, eq⟩ := Library.ok_of_spec (alloc.vec.Vec.push_spec out 44#u8 room)
    exact ⟨_, run, by simp [eq]⟩
  · exact ⟨_, rfl, by omega⟩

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
    obtain ⟨v, value, len⟩ := value_length chain i inside
    obtain ⟨j, inc, step⟩ := usize_add_ok i 1#usize (by scalar_tac)
    have budget : remaining fs i.val = v.val.length + 1 + remaining fs j.val := by
      simp only [remaining, List.drop_eq_getElem_cons inside, List.map_cons, List.sum_cons, len, step]
      rfl
    rw [budget] at room
    obtain ⟨sep, push, low⟩ := comma out found (by omega)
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

theorem combined (chain : Chained h src fs) (count : h.count.val = fs.length)
    (key : U8) (nm : Slice U8) :
    ∃ value, Headers.combined_known h key nm = ok value := by
  obtain ⟨⟨_, _⟩, run⟩ := combine chain count nm (alloc.vec.Vec.new U8) false 0#usize (by
    change 0 + remaining fs 0 ≤ Usize.max
    simpa [remaining] using chain.size)
  simp only [Headers.combined_known, Headers.lines, Head.lines_of_spec, Headers.combined,
    run, bind_ok, uncurry_apply_pair]
  repeat' first | exact ⟨_, rfl⟩ | split

end Http1EnginePorts.Sender

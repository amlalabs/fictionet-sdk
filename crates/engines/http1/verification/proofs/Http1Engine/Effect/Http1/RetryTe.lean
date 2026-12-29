import Http1Engine.Effect.Http1.RetryTeMember

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1Bridge http1.send

set_option autoImplicit false

namespace Http1EnginePorts.Sender

theorem append (out : alloc.vec.Vec U8) (bytes : Slice U8)
    (fits : out.length + bytes.length ≤ Usize.max) :
    ∃ next, http1.send.append out bytes = ok next ∧ next.val = out.val ++ bytes.val := by
  obtain ⟨_, copy, eq, _⟩ := Http1ChunkLine.of_spec
    (Std.List.clone_spec (clone := core.clone.CloneU8.clone) (l := bytes.val) (fun _ _ => rfl))
  simp only [http1.send.append, alloc.vec.Vec.extend_from_slice, fits, ↓reduceDIte, copy, bind_tc_ok]
  exact ⟨_, rfl, by simp [eq]⟩

namespace Te

private theorem ows (bytes : Slice U8) (c : http1.field.Cursor) :
    ∃ space i, http1.field.Cursor.ows c bytes = ok (space, { c with «at» := i }) ∧
      c.at.val ≤ i.val := by
  obtain ⟨line, view⟩ := part bytes 0#usize c.end
  obtain ⟨n, count, size⟩ := spaces_spec line c.at
  have fits : c.at.val + n.val ≤ Usize.max := by
    have bound := CodecInputProofs.cnt_le wsByte (line.val.drop c.at.val)
    rw [List.length_drop] at bound
    scalar_tac
  simp only [http1.field.Cursor.ows, view, count, lift, bind_ok]
  exact ⟨_, _, rfl, by rw [wadd_val _ _ fits]; omega⟩

/-- A TE list uses just one row. Its member parser reads the whole
slice, so measure progress by the cursor even if it passes the row end. -/
private theorem loop (bytes : Slice U8) (rows : Slice http1.lines.Row) (m : TeMembers)
    (sender : Bool) (c : http1.field.Cursor) (last : c.next = 0#usize)
    (valid first open_ bound going : Bool) :
    ∃ result, http1.field.list_loop inst bytes rows m sender c valid first open_ bound going =
      ok result := by
  cases going with
  | false => exact ⟨_, Field.list_loop_stop ..⟩
  | true =>
    obtain ⟨space, i, skip, le⟩ := ows bytes c
    rw [Field.list_loop_eq _ _ _ _ _ _ _ _ _ _ _ _ skip]
    simp only [http1.field.Cursor.peek,
      show (c.next != 0#usize) = false by simp [last], Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i inside
      obtain ⟨b, read, _⟩ := at_spec bytes i
      rw [read, bind_ok]
      split
      · exact ⟨_, Field.list_loop_stop ..⟩
      rename_i more
      have fit : i.val < bytes.val.length := by
        by_contra outside
        apply more
        rw [Field.end_eq]
        exact Result.ok_injective (read.symm.trans (at_ge bytes i (by omega)))
      split
      · simp only [http1.field.Cursor.bump, inside, ↓reduceIte, lift, bind_ok]
        have step := wadd_val i 1#usize (by scalar_tac)
        exact loop bytes rows m sender { c with «at» := core.num.Usize.wrapping_add i 1#usize }
          last _ _ _ _ _
      split
      · refine (Te.read bytes m rows { c with «at» := i } fit.le).elim fun result spec => ?_
        obtain ⟨ran, after⟩ := spec
        obtain ⟨okMember, next, pos⟩ := result
        dsimp only at ran
        simp only [ran, bind_ok, uncurry_apply_pair]
        cases okMember with
        | false => exact ⟨_, Field.list_loop_stop ..⟩
        | true =>
          obtain ⟨gt, same⟩ := after rfl
          dsimp only at gt same
          exact loop bytes rows next sender pos (same.trans last) true false false true true
      · exact ⟨_, Field.list_loop_stop ..⟩
    · rw [bind_ok, ite_eq_left rfl]
      exact ⟨_, Field.list_loop_stop ..⟩
termination_by Usize.max - c.at.val
decreasing_by all_goals scalar_tac

theorem returns (bytes : Slice U8) (recipient : Bool) (coding : Slice U8) :
    ∃ result, http1.send.te bytes recipient coding = ok result := by
  obtain ⟨_, add, _⟩ := append (alloc.vec.Vec.new U8) coding (by
    change 0 + coding.length ≤ Usize.max
    scalar_tac)
  simp only [http1.send.te, add, http1.send.single_row, lift, http1.field.list,
    http1.field.Cursor.new, http1.field.Cursor.line, Http1BridgeLines.row_spec,
    bind_ok, show ¬ (1#usize : Usize) = 0#usize by decide, ↓reduceIte]
  refine CodecInputProofs.bind_total _ _ (loop bytes _ _ _ _ ?_ _ _ _ _ _) ?_
  · apply UScalar.eq_of_val_eq
    dsimp only
    rw [Head.cast32, wsub_val _ _ (by decide), Http1BridgeLines.row_EMPTY_eq]
    rfl
  · rintro ⟨_, _⟩
    exact ⟨_, rfl⟩

end Te
end Http1EnginePorts.Sender

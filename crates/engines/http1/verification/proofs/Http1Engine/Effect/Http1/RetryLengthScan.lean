import Http1Engine.Effect.Http1.RetryLengthValue

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1Bridge Http1Rfc.Cl

set_option autoImplicit false

namespace Http1EnginePorts.Sender.Length

private theorem decimal (line : Slice U8) (i : Usize) (fit : i.val ≤ line.val.length) :
    ∃ result, http1.field.decimal line i = ok result ∧
      ∀ stop d, result = some (stop, d) → i.val < stop.val := by
  refine (Field.decimal_spec line i fit).elim fun stop rest => rest.elim fun digits spec => ?_
  have size := spec.2.1
  refine ⟨_, spec.1, ?_⟩
  split
  · simp
  · rename_i nonempty
    simp only [List.isEmpty_iff_length_eq_zero] at nonempty
    intro j d eq
    cases Option.some.inj eq
    omega

private theorem same (bytes : Slice U8) (a b : http1.field.Digits) :
    ∃ yes, http1.field.same_value bytes a b = ok yes := by
  obtain ⟨_, left, _⟩ := part_spec bytes a.start a.end
  obtain ⟨_, right, _⟩ := part_spec bytes b.start b.end
  simp only [http1.field.same_value, left, right, exact_spec, bind_ok]
  exact ⟨_, rfl⟩

/-- In a combined value, whitespace can run right up to the end of
the row. Each continuing step consumes a comma or at least one digit. -/
theorem scan (bytes : Slice U8) (start stop : Usize) (line : Slice U8)
    (len : line.val.length = stop.val) (i members : Usize) (equal whole : Bool)
    (kept : http1.field.Digits) (open_ bound : Bool) :
    ∃ result, http1.field.content_length_loop0_loop0 bytes members true equal whole kept
      open_ bound start stop line i = ok result := by
  rw [http1.field.content_length_loop0_loop0.eq_1]
  split
  · rename_i inside
    simp at inside
    obtain ⟨gap, spaces, size⟩ := spaces_spec line i
    let pos := core.num.Usize.wrapping_add i gap
    have room : i.val + gap.val ≤ line.val.length := by
      have := CodecInputProofs.cnt_le wsByte (line.val.drop i.val)
      rw [List.length_drop] at this
      scalar_tac
    have step : pos.val = i.val + gap.val := wadd_val _ _ (by scalar_tac)
    obtain ⟨x, byte, value⟩ := at_spec line pos
    simp only [spaces, lift, bind_ok, pos] at byte ⊢
    rw [byte, bind_ok]
    split
    · rename_i comma
      have hit : pos.val < line.val.length := by
        apply (atVal_lt_iff _ _).mp
        rw [← value, comma]
        decide
      have next := wadd_val pos 1#usize (by scalar_tac)
      exact scan bytes start stop line len (core.num.Usize.wrapping_add pos 1#usize) members
        equal whole kept true false
    split
    · obtain ⟨result, run, progress⟩ := decimal line pos (by omega)
      rw [run, bind_ok]
      cases result with
      | none => exact ⟨_, inner_invalid ..⟩
      | some p =>
        obtain ⟨j, d⟩ := p
        have gt := progress j d rfl
        obtain ⟨_, check⟩ := same bytes kept d
        have more := scan bytes start stop line len j (core.num.Usize.wrapping_add members 1#usize)
        simp only [check, bind_ok, uncurry_apply_pair]
        split <;> simp only [bind_ok, uncurry_apply_pair] <;> exact more _ _ _ false true
    · exact ⟨_, inner_invalid ..⟩
  · exact ⟨_, rfl⟩
termination_by stop.val - i.val
decreasing_by all_goals scalar_tac

end Http1EnginePorts.Sender.Length

import Http1Engine.Effect.Http1.RetryWritten

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1Bridge

set_option autoImplicit false

namespace Http1EnginePorts.Sender

private theorem read_value (bytes : Slice U8) (kept : http1.field.Digits) (most : U64) :
    ∃ value, http1.field.value bytes kept most = ok value := by
  refine (Http1ChunkLine.of_spec (Http1Numeral.new_spec most)).elim fun st spec => ?_
  obtain ⟨start, _, _, initial⟩ := spec
  obtain ⟨digits, view, _⟩ := part_spec bytes kept.start kept.end
  refine (Http1ChunkLine.of_spec (Http1Numeral.decimal_spec st 0 digits initial)).elim
    fun result data => data.elim fun run info => ?_
  obtain ⟨_, _, _, holds⟩ := info
  obtain ⟨_, next⟩ := result
  obtain ⟨a, amount, _⟩ := Http1ChunkLine.of_spec (Http1Numeral.amount_spec next _ holds)
  simp only [http1.field.value, start, view, run, amount, bind_ok, uncurry_apply_pair]
  cases a <;> exact ⟨_, rfl⟩

/-- The final numeral read returns for any retained span, including
one selected by the single row used for a combined value. -/
theorem finish_length {bytes rows next most lines members valid equal whole kept}
    (run : http1.field.content_length_loop0 bytes rows next 0#usize 0#usize true true false
      (http1.field.Digits.mk 0#usize 0#usize) true = ok (lines, members, valid, equal, whole, kept)) :
    ∃ length, http1.field.content_length bytes rows next most = ok length := by
  simp only [http1.field.content_length, run, bind_ok, uncurry_apply_pair]
  repeat' first
    | exact ⟨_, rfl⟩
    | refine CodecInputProofs.bind_total _ _ (read_value _ _ _) (fun _ => ?_)
    | split

end Http1EnginePorts.Sender

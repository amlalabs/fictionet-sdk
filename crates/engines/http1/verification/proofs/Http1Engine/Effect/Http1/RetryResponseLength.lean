import Http1Engine.Effect.Http1.RetryCombined
import Http1Engine.Effect.Http1.RetryLengthScan
import Http1Engine.Effect.Http1.RetrySingleRow

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1Bridge Http1Rfc http1.send

set_option autoImplicit false

namespace Http1EnginePorts.Sender

private theorem single_length (bytes : Slice U8) (most : U64) :
    ∃ length, http1.field.content_length bytes (SingleRow.table bytes).to_slice 1#usize most =
      ok length := by
  let row := SendTokenList.oneRow bytes
  let stop := UScalar.cast .Usize row.value_end
  have fit : stop.val ≤ bytes.val.length := by
    dsimp only [stop, row, SendTokenList.oneRow]
    rw [Head.cast32, UScalar.cast_val_eq, Slice.len_val]
    exact Nat.mod_le _ _
  obtain ⟨line, view, data⟩ := part_spec bytes 0#usize stop
  have len : line.val.length = stop.val := by simp [data, Http1Bridge.range, fit]
  let start := UScalar.cast .Usize row.value_start
  refine (Length.scan bytes start stop line len start 0#usize true false
    (http1.field.Digits.mk 0#usize 0#usize) true true).elim fun result loop => ?_
  dsimp only [start, stop, row] at view loop
  have run : ∃ result, http1.field.content_length_loop0 bytes (SingleRow.table bytes).to_slice
      1#usize 0#usize 0#usize true true false (http1.field.Digits.mk 0#usize 0#usize) true =
        ok result := by
    rw [http1.field.content_length_loop0.eq_1]
    simp only [show (1#usize != 0#usize) = true by decide, Bool.and_self, ↓reduceIte, lift,
      SingleRow.read_row, SingleRow.last_row, view, loop, bind_ok]
    have done (members valid equal whole kept) :
        ∃ result, http1.field.content_length_loop0 bytes (SingleRow.table bytes).to_slice
          0#usize (core.num.Usize.wrapping_add 0#usize 1#usize) members valid equal whole kept
          false = ok result := by
      rw [http1.field.content_length_loop0.eq_1]
      simp
    exact done _ _ _ _ _
  obtain ⟨_, ran⟩ := run
  exact finish_length ran

variable {h : Headers} {src : Slice http1.lines.Row} {fs : List Http1Spec.Field}

theorem response_length (chain : Chained h src fs) (count : h.count.val = fs.length)
    (ctx : http1.send.ServerSendCtx) (status : U16) :
    ∃ b, http1.send.response_length ctx h status = ok b := by
  simp only [http1.send.response_length, lift, exact_spec, Headers.lines, Head.lines_of_spec,
    SingleRow.make, bind_ok]
  repeat' first
    | exact ⟨_, rfl⟩
    | refine CodecInputProofs.bind_total _ _ (combined_value chain count _) (fun _ => ?_)
    | refine CodecInputProofs.bind_total _ _ (single_length _ _) (fun _ => ?_)
    | split

end Http1EnginePorts.Sender

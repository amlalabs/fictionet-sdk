import Http1BridgeEncoderBody

/-! # Bridge: `encoder.rs`, the encoder between messages

`Encoder::new` is an encoder between messages with nothing written, and
`Encoder::cancel_pending` drops an unpublished head (back to between
messages) or trailer section (back to between chunks), leaving every other
state as it is. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec

namespace Http1Bridge.Encoder

variable {K : Type} {LINES : Usize}

/-- `Encoder::new`: between messages, nothing written, no field lines, and
the facts of the last head cleared. -/
theorem new_spec (inst : http1.send.Knowledge K) (k : K) :
    ∃ enc, http1.encoder.Encoder.new LINES inst k = ok enc ∧
      enc.knowledge = k ∧ enc.state = .Idle ∧ enc.filled.val = 0 ∧ enc.count.val = 0 ∧
      enc.rows = Std.Array.repeat LINES http1.lines.Row.EMPTY ∧
      enc.allow_content = false ∧ enc.need_content = false ∧ enc.saw_content = false ∧
      enc.trace = false ∧ enc.has_clock = false ∧
      enc.accepted.bytes.val = [] ∧ enc.accepted.rows.val = [] ∧ enc.accepted.count.val = 0 := by
  unfold http1.encoder.Encoder.new http1.send.Headers.new http1.send.append
  simp only [lift, bind_ok]
  rw [http1.send.append_loop, http1.send.Headers.new_loop]
  simp [Slice.len, Std.Array.to_slice, Std.Array.empty]

/-- `Encoder::cancel_pending`. -/
theorem cancel_pending_spec (inst : http1.send.Knowledge K) (e : http1.encoder.Encoder K LINES) :
    http1.encoder.Encoder.cancel_pending inst e =
      ok (match e.state with
        | .Head => { e with state := .Idle, filled := 0#usize, count := 0#usize }
        | .Trailers => { e with state := .Chunked, filled := 0#usize, count := 0#usize }
        | _ => e) := by
  unfold http1.encoder.Encoder.cancel_pending
  cases e.state <;> rfl

#print axioms new_spec
#print axioms cancel_pending_spec

end Http1Bridge.Encoder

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

/-- `Encoder::new`: between messages, nothing written, no field lines, the
facts of the last head cleared (no head kept for trailers), and the limits it
was given as its own. -/
theorem new_spec (inst : http1.send.Knowledge K) (k : K) (lim : http1.head.Limits) :
    ∃ enc, http1.encoder.Encoder.new LINES inst k lim = ok enc ∧
      enc.knowledge = k ∧ enc.limits = lim ∧ enc.state = .Idle ∧ enc.filled.val = 0 ∧ enc.count.val = 0 ∧
      enc.rows = ⟨alloc.vec.Vec.new http1.lines.Row⟩ ∧
      enc.allow_content = false ∧ enc.need_content = false ∧ enc.saw_content = false ∧
      enc.trace = false ∧ enc.has_clock = false ∧
      enc.accepted.bytes.val = [] ∧ enc.accepted.rows.val = [] ∧ enc.accepted.count.val = 0 := by
  unfold http1.encoder.Encoder.new http1.send.Kept.empty http1.send.Names.new http1.lines.Rows.new
  simp [alloc.vec.Vec.new]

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

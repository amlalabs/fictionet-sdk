import Http1Engine.Effect.Overrun.Limits

/-! # A refused call on the encoder leaves its state

So the engine takes a refused head or section back with `cancel_pending`. -/

open Aeneas Aeneas.Std Result fictionet_proto_http1 fictionet_engine_http1
open Http1Bridge.Encoder Http1Rfc.SendBody http1.encoder

set_option autoImplicit false

namespace Http1EnginePorts

variable {K H : Type} {L : Usize} (api : http1.send.Knowledge K)
  {e next : Encoder K L} {out buf : Slice U8} {err : Refused}

/-- Walk every path of a call, from every state, down to its refusal. -/
local macro "each_refusal " run:ident : tactic => `(tactic|
  cases state : e.state <;> rw [state] at $run:ident <;> each_answer $run)

theorem request_line_refused {m t v}
    (run : Encoder.request_line api e out m t v = ok (.Err err, next, buf)) :
    next.state = e.state := by
  unfold Encoder.request_line at run; each_refusal run

theorem status_line_refused {v s reason}
    (run : Encoder.status_line api e out v s reason = ok (.Err err, next, buf)) :
    next.state = e.state := by
  unfold Encoder.status_line at run; each_refusal run

theorem head_refused {ctx kind}
    (run : Encoder.head api e out ctx kind = ok (.Err err, next, buf)) :
    next.state = e.state := by
  unfold Encoder.head at run; each_refusal run

theorem content_refused {n} (run : Encoder.content api e n out = ok (.Err err, next, buf)) :
    next.state = e.state := by
  unfold Encoder.content at run; each_refusal run

theorem last_refused (run : Encoder.last_chunk api e out = ok (.Err err, next, buf)) :
    next.state = e.state := by
  unfold Encoder.last_chunk at run; each_refusal run

theorem finish_refused (run : Encoder.finish api e out = ok (.Err err, next, buf)) :
    next.state = e.state := by
  unfold Encoder.finish at run; each_refusal run

theorem fields_state (head : fields.Head H) {h good}
    (run : rules.write_fields head api e out h = ok (good, next, buf)) :
    next.state = e.state :=
  (fields_keep (P := fun n => n.state = e.state) (W := fun _ _ => True) api head
    (fun run held => (field_frame api run).1.trans held) (fun _ => id) rfl run).1

/-- The state that `cancel_pending` goes back to. -/
def rest : http1.encoder.Sending → http1.encoder.Sending
  | .Head => .Idle
  | .Trailers => .Chunked
  | state => state

theorem cancel_state (run : Encoder.cancel_pending api e = ok next) :
    next.state = rest e.state := by
  rw [cancel_pending_spec, ok.injEq] at run
  subst next
  cases st : e.state <;> simp [rest, st]

end Http1EnginePorts

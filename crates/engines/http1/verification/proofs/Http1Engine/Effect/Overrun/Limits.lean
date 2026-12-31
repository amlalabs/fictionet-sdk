import Http1Engine.Effect.Http1.RetryEncoderSafe

/-! # No call on the encoder changes its limits -/

open Aeneas Aeneas.Std Result fictionet_proto_http1 fictionet_engine_http1
open Http1Bridge.Encoder Http1Rfc.SendBody http1.encoder

set_option autoImplicit false

namespace Http1EnginePorts

variable {K H : Type} {L : Usize} (api : http1.send.Knowledge K)
  {e next : Encoder K L} {out buf : Slice U8}

/-- Walk every path of a call down to its answer. -/
macro "each_answer " run:ident : tactic => `(tactic|
  repeat' first
    | (cases ($run).1; done)
    | (have same := ($run).2.1; subst same; first | rfl | assumption)
    | simp only [lift, bind_ok, uncurry_apply_pair, refuse_eq, Array.to_slice_mut, ok.injEq,
        Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte] at $run:ident
    | (rw [bind_ok_iff] at $run:ident; obtain ⟨⟨_, _⟩, _, $run:ident⟩ := $run)
    | (rw [bind_ok_iff] at $run:ident; obtain ⟨_, _, $run:ident⟩ := $run)
    | split at $run:ident)

theorem cancel_limits (run : Encoder.cancel_pending api e = ok next) :
    next.limits = e.limits := by
  rw [cancel_pending_spec, ok.injEq] at run
  subst next; split <;> rfl

theorem content_limits {n r} (run : Encoder.content api e n out = ok (r, next, buf)) :
    next.limits = e.limits := by
  unfold Encoder.content at run; each_answer run

theorem content_end_limits {r} (run : Encoder.content_end api e out = ok (r, next, buf)) :
    next.limits = e.limits := by
  unfold Encoder.content_end at run; each_answer run

theorem last_limits {r} (run : Encoder.last_chunk api e out = ok (r, next, buf)) :
    next.limits = e.limits := by
  unfold Encoder.last_chunk at run; each_answer run

theorem finish_limits {r} (run : Encoder.finish api e out = ok (r, next, buf)) :
    next.limits = e.limits := by
  unfold Encoder.finish at run; each_answer run

theorem field_limits {r nm v} (run : Encoder.field api e out nm v = ok (r, next, buf)) :
    next.limits = e.limits :=
  (field_frame api run).2.2.2

theorem fields_limits (head : fields.Head H) {h good}
    (run : rules.write_fields head api e out h = ok (good, next, buf)) :
    next.limits = e.limits :=
  (fields_keep (P := fun n => n.limits = e.limits) (W := fun _ _ => True) api head
    (fun run held => (field_limits api run).trans held) (fun _ => id) rfl run).1

theorem request_line_limits {m t v r}
    (run : Encoder.request_line api e out m t v = ok (r, next, buf)) :
    next.limits = e.limits := by
  unfold Encoder.request_line at run; each_answer run

theorem status_line_limits {v s reason r}
    (run : Encoder.status_line api e out v s reason = ok (r, next, buf)) :
    next.limits = e.limits := by
  unfold Encoder.status_line at run; each_answer run

theorem head_limits {ctx kind r} (run : Encoder.head api e out ctx kind = ok (r, next, buf)) :
    next.limits = e.limits := by
  unfold Encoder.head at run; each_answer run

end Http1EnginePorts

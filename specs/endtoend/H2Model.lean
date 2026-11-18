import H2Hpack

/-! # Evaluating the model engine

`Http2Spec.Interface.Satisfiable.model` meets every field of the engine's
`Interface.Obligations` (`model_obligations`). Its block decoder is a
classical choice. `readChecked` and `stepChecked` compute the same results
through `decodeCheck`; when they return a value, it is exactly the model's
(`read_of_checked`, `step_of_checked`). The control therefore runs the model
engine itself. -/

namespace EndToEnd.Http2
open Hpack (Ctx Limits)
open Http2Spec.Interface Http2Spec.Interface.Satisfiable

def decodeResultChecked (L : Limits) (c : Ctx) (s : State) (f : Frame) :
    Option (Option (List Field) × Ctx) :=
  if s.engine.failure.isSome || s.engine.transportClosed then some (none, c)
  else if Layers.completesBlock f then
    (decodeCheck L c (Layers.blockBytes s f)).map fun q => (some (q.1.map (·.field)), q.2)
  else some (none, c)

theorem decodeResult_of_checked {L : Limits} {c : Ctx} {s : State} {f : Frame} {r}
    (ok : decodeResultChecked L c s f = some r) : decodeResult L c s f = r := by
  unfold decodeResultChecked at ok
  unfold decodeResult
  split
  · rename_i closed; simp only [closed, ↓reduceIte, Option.some.injEq] at ok; exact ok
  · rename_i live
    simp only [live, Bool.false_eq_true, ↓reduceIte] at ok
    split
    · rename_i complete
      simp only [complete, ↓reduceIte] at ok
      cases checked : decodeCheck L c (Layers.blockBytes s f) with
      | none => simp [checked] at ok
      | some q =>
        simp only [checked, Option.map_some, Option.some.injEq] at ok
        subst ok
        exact decodeBlock_of_check checked
    · rename_i partial_
      simp only [partial_, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at ok
      exact ok

/-- The model's `receiveInput`, decoded through the checked decoder. -/
def receiveChecked (mo : Model) (f : Frame) : Option Input :=
  (decodeResultChecked mo.limits mo.dec mo.view f).map fun r =>
    if r.1.any (fun fs => mo.view.blockLimit < fieldBytes fs) then .decoderError .enhanceYourCalm
    else .receive f r.1

theorem receive_of_checked {mo : Model} {f : Frame} {i : Input} (ok : receiveChecked mo f = some i) :
    mo.receiveInput f = i := by
  unfold receiveChecked at ok
  cases checked : decodeResultChecked mo.limits mo.dec mo.view f with
  | none => simp [checked] at ok
  | some r =>
    simp only [checked, Option.map_some, Option.some.injEq] at ok
    subst ok
    simp only [Model.receiveInput, decodeResult_of_checked checked]

/-- The model's `read`, with an outer `none` when the checked decoder cannot
evaluate the frame's block. -/
def readChecked (mo : Model) (bs : Bytes) : Option (Option (Input × Nat)) :=
  if MagicRejected mo.view bs then
    some (some (.decoderError .protocolError, min bs.length Http2.clientMagic.length))
  else match Http2.splitFrame (bs.drop (magicLength mo.view)) with
    | none => some none
    | some (h, p, _) =>
      match decodeAt (Http2Spec.ReceiveLimits mo.view.engine).maxFrameSize h p with
      | .ok f => (receiveChecked mo f).map fun i => some (i, magicLength mo.view + 9 + h.length)
      | .error v => some (some (violationInput h v, magicLength mo.view + 9 + h.length))

theorem read_of_checked {mo : Model} {bs : Bytes} {r} (ok : readChecked mo bs = some r) :
    model.read mo bs = r := by
  change Model.read mo bs = r
  unfold readChecked at ok
  unfold Model.read
  by_cases rej : MagicRejected mo.view bs = true
  · simp only [rej, ↓reduceIte, Option.some.injEq] at ok ⊢; exact ok
  · simp only [rej, Bool.false_eq_true, ↓reduceIte] at ok ⊢
    cases sp : Http2.splitFrame (bs.drop (magicLength mo.view)) with
    | none => simp only [sp, Option.some.injEq] at ok ⊢; exact ok
    | some x =>
      obtain ⟨h, p, rest⟩ := x
      simp only [sp] at ok ⊢
      cases dec : decodeAt (Http2Spec.ReceiveLimits mo.view.engine).maxFrameSize h p with
      | ok f =>
        simp only [dec] at ok ⊢
        cases checked : receiveChecked mo f with
        | none => simp [checked] at ok
        | some i =>
          simp only [checked, Option.map_some, Option.some.injEq] at ok
          subst ok
          rw [receive_of_checked checked]
      | error v => simp only [dec, Option.some.injEq] at ok ⊢; exact ok

/-- The decoding context after a step, through the checked decoder. -/
noncomputable def decoderChecked (mo : Model) (input : Input) : Option Ctx :=
  let notes := newNotices mo.view (advance {} mo.view input) input
  match input with
  | .receive f _ => (decodeResultChecked mo.limits mo.dec mo.view f).map fun r =>
      notes.foldl Layers.decoderAfter r.2
  | _ => some (notes.foldl Layers.decoderAfter mo.dec)

noncomputable def stepChecked (mo : Model) (input : Input) : Option (Bool × Model) :=
  let r := model.step mo input
  (decoderChecked mo input).map fun dec => (r.1, { r.2 with dec := dec })

theorem step_of_checked {mo : Model} {input : Input} {r} (ok : stepChecked mo input = some r) :
    model.step mo input = r := by
  unfold stepChecked at ok
  cases checked : decoderChecked mo input with
  | none => simp [checked] at ok
  | some dec =>
    simp only [checked, Option.map_some, Option.some.injEq] at ok
    subst ok
    have same : (model.step mo input).2.dec = dec := by
      change (Model.step mo input).2.dec = dec
      unfold decoderChecked at checked
      unfold Model.step
      cases input with
      | receive f d =>
        cases result : decodeResultChecked mo.limits mo.dec mo.view f with
        | none => simp [result] at checked
        | some q =>
          simp only [result, Option.map_some, Option.some.injEq] at checked
          simp only [decodeResult_of_checked result, ← checked]
      | _ => simpa using checked
    rw [← same]

end EndToEnd.Http2

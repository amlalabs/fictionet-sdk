import SshEngine.Effect.Queue
import SshEngine.Effect.Disconnect

/-! # Generic commands and automatic replies before NEWKEYS -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

set_option autoImplicit false

namespace SshEngine.StrictRun

variable {B W A N M : Type}
variable {read : B → Slice U8} {peer own msg : types.KexInit B}
  {chosen first : Option (types.KexInit B)} {sent outs xs : List (types.Msg B N)}
  {s next : engine.Server B W A N M} {buf : world.Bytes B} {w : world.World W B N M}
  {a : world.Accounts A B}


open ReceiveBufferProofs (bind_ok_inv)

variable (hr : ∀ b, buf.coreconvertAsRefSelfSliceU8Inst.as_ref b = ok (read b))

include hr in
theorem Talking.sending {x : engine.Exchange B N M}
    (state : Talking read peer own (view s) first sent xs x) (strict : Strict read peer own)
    (w : world.World W B N M) (a : world.Accounts A B) :
    engine.Server.strict_sending buf w a s = ok true := by
  by_cases waiting : first = none
  · have lists : Strict read peer x.own := by unfold Strict; rw [state.same]; exact strict
    have pendingNow : SshEngine.pending s x.own := by
      have hx : s.exchange = some x := state.current
      rw [SshEngine.pending, hx]
      exact ⟨state.client.trans waiting, rfl⟩
    exact before_peer buf w a s read hr state.plain _ pendingNow _ lists
  have on_ : s.strict = .On := state.strict waiting strict
  rw [after_peer buf w a s state.plain x state.current (by rwa [state.client]), on_]

include hr in
theorem Seen.generic (h : Seen read peer chosen first s outs)
    {m : types.Msg B N} {added q} (id : s.identification_sent = true)
    (allowed : engine.Server.strict_sending buf w a s = ok false)
    (other : Other m) (push : ring.Ring.push s.transport_ready m = ok (added, q)) :
    Seen read peer chosen first {s with transport_ready := q} outs := by
  obtain ⟨sent, out, stage⟩ := h
  refine ⟨sent, out.frame rfl rfl, ?_⟩
  cases stage with
  | cold _ no =>
    have : s.identification_sent = false := no
    simp [id] at this
  | stopped closed safe => exact .stopped closed safe
  | free safe => exact .free safe
  | @lists offer _ _ _ live _ plain fresh idle fixed holds order =>
    have pendingNow : pending s offer := by
      have none : s.exchange = none := idle
      rw [pending, none]
      exact fixed
    have quiet : ¬ Strict read peer offer := by
      intro strict
      rw [before_peer buf w a s read hr plain _ pendingNow _ strict] at allowed
      cases Result.ok.injEq.mp allowed
    obtain ⟨_, after, kept⟩ := order.other quiet other holds push
    exact .lists live id plain fresh idle fixed after kept
  | @talking offer _ _ _ _ _ holds state =>
    have quiet : ¬ Strict read peer offer := by
      intro strict
      rw [state.sending hr strict w a] at allowed
      cases Result.ok.injEq.mp allowed
    cases state.flight with
    | waiting unkeyed noKeys order =>
      obtain ⟨_, after, kept⟩ := order.other quiet other holds push
      exact .talking after {state with flight := .waiting unkeyed noKeys kept}
    | sent strict | answered strict | replied strict => exact absurd strict quiet

include hr in
theorem Seen.send_generic (h : Seen read peer chosen first s outs) {m answer}
    (run : step.Server.on_send_generic buf w a s m = ok (answer, next)) :
    Seen read peer chosen first next outs := by
  rw [step.Server.on_send_generic] at run
  split at run
  · cases (Prod.mk.inj (Result.ok.injEq.mp run)).2
    exact h
  split at run
  case isFalse =>
    cases (Prod.mk.inj (Result.ok.injEq.mp run)).2
    exact h
  rename_i id
  obtain ⟨generic, kind, run⟩ := bind_ok_inv run
  cases generic with
  | false => cases (Prod.mk.inj (Result.ok.injEq.mp run)).2; exact h
  | true =>
    obtain ⟨strict, guard, run⟩ := bind_ok_inv run
    cases strict with
    | true => cases (Prod.mk.inj (Result.ok.injEq.mp run)).2; exact h
    | false =>
      obtain ⟨fits, -, run⟩ := bind_ok_inv run
      cases fits with
      | false => cases (Prod.mk.inj (Result.ok.injEq.mp run)).2; exact h
      | true =>
        obtain ⟨⟨added, q⟩, push, done⟩ := bind_ok_inv run
        cases (Prod.mk.inj (Result.ok.injEq.mp done)).2
        have other : Other m := by cases m <;> simp [Other, step.is_generic] at kind ⊢
        exact h.generic hr id guard other push

end SshEngine.StrictRun

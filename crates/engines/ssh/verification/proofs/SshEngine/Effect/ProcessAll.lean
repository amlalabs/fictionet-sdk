import SshEngine.Effect.Process

/-! # The input loop and a complete scheduler step -/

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
private theorem loop_preserves :
    ∀ s taken r, step.Server.process_all_loop buf w a s taken = ok r →
      Seen read peer chosen first s outs → Seen read peer chosen first r.2 outs := by
  apply step.Server.process_all_loop.fixpoint_induct buf w a
    (motive := fun f => ∀ s taken r, f s taken = ok r →
      Seen read peer chosen first s outs → Seen read peer chosen first r.2 outs)
  · exact Loop.answers_admissible2 (fun s _ (r : Usize × engine.Server B W A N M) =>
      Seen read peer chosen first s outs → Seen read peer chosen first r.2 outs)
  intro f ih before taken result run seen
  dsimp only at run
  obtain ⟨did, mid, one, rest⟩ := pair_ok run
  have after := seen.process_one hr one
  cases did with
  | true =>
    obtain ⟨_, -, tail⟩ := bind_ok_inv rest
    exact ih _ _ _ tail after
  | false =>
    cases Result.ok.injEq.mp rest
    exact after

include hr in
theorem Seen.process_all (h : Seen read peer chosen first s outs) {count}
    (run : step.Server.process_all buf w a s = ok (count, next)) :
    Seen read peer chosen first next outs :=
  loop_preserves (w := w) (a := a) hr s 0#usize (count, next) run h

include hr in
theorem Seen.step (h : Seen read peer chosen first s outs) {now progress}
    (run : step.Server.step buf w a s now = ok (progress, next)) :
    Seen read peer chosen first next outs := by
  rw [step.Server.step] at run
  split at run
  · cases (Prod.mk.inj (Result.ok.injEq.mp run)).2; exact h
  rename_i active
  obtain ⟨t, -, run⟩ := bind_ok_inv run
  obtain ⟨_, _, tick, run⟩ := pair_ok run
  obtain ⟨_, _, process, run⟩ := pair_ok run
  obtain ⟨_, _, adjust, run⟩ := pair_ok run
  obtain ⟨_, _, flush, done⟩ := pair_ok run
  have start : Seen read peer chosen first {s with now := t} outs := h.frame rfl rfl rfl
  have clocked := start.tick (Bool.eq_false_iff.mpr active) tick
  have after := ((frame_adjust_window adjust).keep (clocked.process_all hr process)).flush flush
  local_frame done
  all_goals exact after

end SshEngine.StrictRun

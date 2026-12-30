import SshEngine.Run.State

/-! # The transcript at the cut through the output queue -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

set_option autoImplicit false

namespace SshEngine.StrictRun

variable {B W A N M : Type}
variable {read : B → Slice U8} {peer own msg : types.KexInit B}
  {chosen first : Option (types.KexInit B)} {sent outs xs : List (types.Msg B N)}
  {s next : engine.Ssh B W A N M} {buf : world.Bytes B} {w : world.World W B N M}
  {a : world.Accounts A B}


variable {v : View B N M}

theorem Stage.correct (h : Stage read peer v chosen first sent) :
    Correct read peer chosen sent := by
  cases h with
  | cold => exact fun _ _ _ => by trivial
  | lists _ _ _ _ _ _ _ order =>
    exact before_offer order.absent (fun h => (order.quiet h).1)
  | talking _ talk =>
    cases talk.flight with
    | waiting _ _ order => exact before_offer order.absent (fun h => (order.quiet h).1)
    | sent | answered | replied =>
      intro _ _ _
      simp [initial, afterOffer, afterReply, terminal]
  | stopped _ h => exact h
  | free h => exact h.correct

theorem Stage.disconnect (h : Stage read peer v chosen first sent)
    (live : v.closed = false) (n : U32) (text lang : B) :
    Correct read peer chosen (sent ++ [.Disconnect n text lang]) := by
  cases h with
  | cold => intro _ _ _; simp [initial, terminal]
  | lists _ _ _ _ _ _ _ order =>
    exact before_disconnect order.absent (fun h => (order.quiet h).1) n text lang
  | talking _ talk =>
    cases talk.flight with
    | waiting _ _ order =>
      exact before_disconnect order.absent (fun h => (order.quiet h).1) n text lang
    | sent | answered | replied =>
      intro _ _ _
      simp [initial, afterOffer, afterReply, terminal]
  | stopped closed _ => simp [live] at closed
  | free h => exact h _

theorem Seen.correct (h : Seen read peer chosen first s outs) :
    Correct read peer chosen outs := by
  obtain ⟨_, out, stage⟩ := h
  exact stage.correct.prefix out.isPrefix

theorem Seen.new {now settings services store}
    (run : engine.Ssh.new buf w a now settings services store = ok (some s)) :
    Seen read peer none none s [] := by
  have fresh := opening run
  obtain ⟨_, inbox⟩ := fresh.inbox
  obtain ⟨_, arrivals⟩ := fresh.arrivals
  exact ⟨[], fresh.output, .cold fresh.open_ fresh.unidentified
    (fun _ => ⟨inbox.count, arrivals.count⟩) fresh.unkeyed fresh.session fresh.inactive fresh.pending⟩

theorem Seen.frame (h : Seen read peer chosen first s outs)
    (same : view next = view s) (queue : next.output = s.output)
    (limit : next.settings.output_limit = s.settings.output_limit) :
    Seen read peer chosen first next outs := by
  obtain ⟨_, output, stage⟩ := h
  exact ⟨_, output.frame queue limit, same.symm ▸ stage⟩

theorem Seen.extend {nextFirst : Option (types.KexInit B)}
    (out : Output next outs sent) (safe : Free read peer own sent) :
    Seen read peer (some own) nextFirst next outs :=
  ⟨_, out, .free safe⟩

end SshEngine.StrictRun

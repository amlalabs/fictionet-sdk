import SshEngine.Run.Seen

/-! # Control output and polling preserve the transcript -/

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

theorem Seen.give_below (h : Seen read peer chosen first s outs)
    {out : Option (types.TransportOutput B N M)}
    (run : step.Server.give_below buf w a s = ok (out, next)) :
    Seen read peer chosen first next (outs ++ delivered out) := by
  obtain ⟨sent, output, stage⟩ := h
  refine ⟨sent, output.give run, ?_⟩
  rw [step.Server.give_below] at run
  obtain ⟨⟨_, _⟩, -, done⟩ := bind_ok_inv run
  cases (Prod.mk.inj (Result.ok.injEq.mp done)).2
  exact stage

theorem Seen.give_above (h : Seen read peer chosen first s outs)
    {out : Option (types.Notice B)}
    (run : step.Server.give_above buf w a s = ok (out, next)) :
    Seen read peer chosen first next outs := by
  rw [step.Server.give_above] at run
  obtain ⟨⟨_, _⟩, -, done⟩ := bind_ok_inv run
  cases (Prod.mk.inj (Result.ok.injEq.mp done)).2
  exact h.frame rfl rfl rfl

theorem Output.stop (h : Output s outs sent) {reason}
    (run : engine.Server.stop buf w a s reason = ok next) :
    Output next outs sent ∧ next.closed = true := by
  rw [engine.Server.stop] at run
  iterate 5 obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨⟨_, _⟩, push, run⟩ := bind_ok_inv run
  obtain ⟨⟨_, _⟩, -, done⟩ := bind_ok_inv run
  cases Result.ok.injEq.mp done
  exact ⟨h.control rfl push rfl, rfl⟩

theorem Seen.stop {after : Option (types.KexInit B)}
    (h : Seen read peer chosen first s outs) {reason}
    (run : engine.Server.stop buf w a s reason = ok next) :
    Seen read peer chosen after next outs := by
  obtain ⟨sent, output, stage⟩ := h
  obtain ⟨out, closed⟩ := output.stop run
  exact ⟨sent, out, .stopped closed stage.correct⟩

theorem Seen.lost (h : Seen read peer chosen first s outs)
    (run : step.Server.on_transport_lost buf w a s = ok next) :
    Seen read peer chosen first next outs := by
  have safe := h.correct
  obtain ⟨_, output, -⟩ := h
  rw [step.Server.on_transport_lost] at run
  obtain ⟨q, clear, run⟩ := bind_ok_inv run
  have cleared := output.lost clear
  split at run
  next closed =>
    obtain ⟨⟨_, _⟩, pushed, done⟩ := bind_ok_inv run
    cases Result.ok.injEq.mp done
    exact ⟨outs, cleared.control rfl pushed rfl, .stopped closed safe⟩
  next =>
    have out : Output {s with unaccounted := none, output := q} outs outs :=
      cleared.frame rfl rfl
    obtain ⟨after, closed⟩ := out.stop run
    exact ⟨outs, after, .stopped closed safe⟩

end SshEngine.StrictRun

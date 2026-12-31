import SshEngine.Effect.Control

/-! # Packet commitment and terminal disconnects -/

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

theorem disconnect_closed {reason} (run : engine.Server.disconnect buf w a s reason = ok next) :
    next.closed = true := by
  rw [engine.Server.disconnect] at run
  obtain ⟨_, -, stop⟩ := bind_ok_inv run
  rw [engine.Server.stop] at stop
  iterate 5 obtain ⟨_, -, stop⟩ := bind_ok_inv stop
  iterate 2 obtain ⟨⟨_, _⟩, -, stop⟩ := bind_ok_inv stop
  cases Result.ok.injEq.mp stop
  rfl

theorem Output.emit (h : Output s outs sent) {item}
    (run : engine.Server.emit buf w a s item = ok next) :
    view next = view s ∧ (Output next outs (sent ++ [item]) ∨
      (s.settings.outputs.val ≤ s.output.len.val ∧ Output next outs sent)) := by
  rw [engine.Server.emit] at run
  iterate 3 obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨⟨_, _⟩, pushed, done⟩ := bind_ok_inv run
  have eq := Result.ok.injEq.mp done
  have q := congrArg engine.Server.output eq
  have limit := congrArg (fun t => t.settings.outputs) eq
  have frame := congrArg view eq
  dsimp only at q
  rw [q] at pushed
  exact ⟨frame.symm, h.push limit.symm pushed⟩

theorem Output.committed (h : Output s outs sent) {item}
    (space : s.output.len.val < s.settings.outputs.val)
    (run : engine.Server.emit buf w a s item = ok next) :
    view next = view s ∧ Output next outs (sent ++ [item]) := by
  obtain ⟨same, result⟩ := h.emit run
  exact ⟨same, result.resolve_right fun full => Nat.not_lt_of_ge full.1 space⟩

theorem Stage.close {after : Option (types.KexInit B)} {v : View B N M}
    (stage : Stage read peer v chosen first sent) (live : v.closed = false)
    (output : Output s outs sent) {reason}
    (run : engine.Server.disconnect buf w a s reason = ok next) :
    Seen read peer chosen after next outs := by
  rw [engine.Server.disconnect] at run
  obtain ⟨mid, build, stop⟩ := bind_ok_inv run
  split at build
  · split at build
    · obtain ⟨text, -, packet⟩ := bind_ok_inv build
      rcases (output.emit packet).2 with added | ⟨_, full⟩
      · obtain ⟨out, closed⟩ := added.stop stop
        exact ⟨_, out, .stopped closed (stage.disconnect live reason text text)⟩
      · obtain ⟨out, closed⟩ := full.stop stop
        exact ⟨_, out, .stopped closed stage.correct⟩
    · cases Result.ok.injEq.mp build
      obtain ⟨out, closed⟩ := output.stop stop
      exact ⟨_, out, .stopped closed stage.correct⟩
  · cases Result.ok.injEq.mp build
    obtain ⟨out, closed⟩ := output.stop stop
    exact ⟨_, out, .stopped closed stage.correct⟩

theorem Seen.disconnect {after : Option (types.KexInit B)}
    (h : Seen read peer chosen first s outs) (live : s.closed = false) {reason}
    (run : engine.Server.disconnect buf w a s reason = ok next) :
    Seen read peer chosen after next outs := by
  obtain ⟨sent, output, stage⟩ := h
  exact stage.close live output run

end SshEngine.StrictRun

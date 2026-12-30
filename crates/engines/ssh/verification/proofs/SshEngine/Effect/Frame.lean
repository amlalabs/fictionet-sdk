import CoreProofs.Lemmas.Loop.Admissible
import SshEngine.Effect.Generic

/-! # Fields preserved by application and service operations -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

set_option autoImplicit false

namespace SshEngine.StrictRun

variable {B W A N M : Type}
variable {read : B → Slice U8} {peer own msg : types.KexInit B}
  {chosen first : Option (types.KexInit B)} {sent outs xs : List (types.Msg B N)}
  {s next : engine.Ssh B W A N M} {buf : world.Bytes B} {w : world.World W B N M}
  {a : world.Accounts A B}


open ReceiveBufferProofs (bind_ok_inv)

abbrev Frame (s next : engine.Ssh B W A N M) : Prop :=
  view next = view s ∧ next.output = s.output ∧ next.settings.output_limit = s.settings.output_limit

theorem Frame.keep (frame : Frame s next) (h : Seen read peer chosen first s outs) :
    Seen read peer chosen first next outs :=
  h.frame frame.1 frame.2.1 frame.2.2

/-- Follow a successful call through its local branches. Leave any
state returned by a nested call for that call's frame lemma. -/
theorem pair_ok {α β γ : Type} {x : Result (α × β)} {f : α × β → Result γ} {r : γ}
    (h : Aeneas.Std.bind x f = ok r) :
    ∃ p q, x = ok (p, q) ∧ f (p, q) = ok r := by
  obtain ⟨⟨p, q⟩, hx, hf⟩ := bind_ok_inv h
  exact ⟨p, q, hx, hf⟩

macro "local_frame " h:ident : tactic =>
  `(tactic|
      repeat' first
        | with_reducible first
          | cases (Prod.mk.inj (Result.ok.injEq.mp $h)).2
            clear $h:ident
            try exact ⟨rfl, rfl, rfl⟩
          | cases Result.ok.injEq.mp $h
            clear $h:ident
            try exact ⟨rfl, rfl, rfl⟩
        | (with_reducible apply pair_ok at $h:ident); obtain ⟨_, _, _, $h⟩ := $h
        | (with_reducible apply bind_ok_inv at $h:ident); obtain ⟨_, _, $h⟩ := $h
        | dsimp only [Aeneas.Std.uncurry] at $h:ident
        | split at $h:ident)

theorem frame_hold {m} (h : engine.Ssh.hold buf w a s m = ok next) : Frame s next := by
  rw [engine.Ssh.hold] at h
  local_frame h

theorem frame_end_output {id d}
    (h : step.Ssh.on_end_output buf w a s id = ok (d, next)) : Frame s next := by
  rw [step.Ssh.on_end_output] at h
  local_frame h

theorem frame_read {id n d}
    (h : step.Ssh.on_read buf w a s id n = ok (d, next)) : Frame s next := by
  rw [step.Ssh.on_read] at h
  local_frame h

theorem frame_channel_storage {d}
    (h : connection.Ssh.channel_storage buf w a s = ok (d, next)) : Frame s next := by
  rw [connection.Ssh.channel_storage] at h
  local_frame h

theorem frame_apply_request {pos req}
    (h : connection.Ssh.apply_request buf w a s pos req = ok next) : Frame s next := by
  rw [connection.Ssh.apply_request] at h
  local_frame h

theorem frame_close_channel {pos}
    (h : connection.Ssh.close_channel buf w a s pos = ok next) : Frame s next := by
  rw [connection.Ssh.close_channel] at h
  local_frame h

theorem frame_channel_at {key ch back}
    (h : engine.Ssh.channel_at buf w a s key = ok (ch, back)) (val) : Frame s (back val) := by
  rw [engine.Ssh.channel_at.eq_def] at h
  local_frame h

theorem frame_spend_x11 {kind localSession}
    (h : connection.Ssh.spend_x11 buf w a s kind localSession = ok next) : Frame s next := by
  rw [connection.Ssh.spend_x11.eq_def] at h
  local_frame h
  all_goals
    rename_i hback
    exact frame_channel_at hback _

theorem frame_recycle {ch}
    (h : connection.Ssh.recycle buf w a s ch = ok next) : Frame s next := by
  rw [connection.Ssh.recycle] at h
  local_frame h


theorem frame_drop {port address}
    (h : connection.Ssh.drop_local_forwards buf w a s address port = ok next) : Frame s next := by
  revert s next
  apply connection.Ssh.drop_local_forwards_loop.fixpoint_induct buf w a port address
    (motive := fun f => ∀ s next, f s = ok next → Frame s next)
  · exact Loop.answers_admissible1 (fun s next => Frame s next)
  · intro f ih s next h
    dsimp only at h
    local_frame h
    have kept := ih _ _ h
    exact kept

theorem frame_new_channel {o peer window maxPacket d}
    (h : connection.Ssh.new_channel buf w a s o peer window maxPacket = ok (d, next)) : Frame s next := by
  rw [connection.Ssh.new_channel] at h
  local_frame h
  exact frame_channel_storage (by assumption)

theorem frame_forward_result {q accepted alloc d}
    (h : connection.Ssh.forward_result buf w a s q accepted alloc = ok (d, next)) : Frame s next := by
  rw [connection.Ssh.forward_result] at h
  local_frame h
  exact frame_drop (by assumption)

end SshEngine.StrictRun

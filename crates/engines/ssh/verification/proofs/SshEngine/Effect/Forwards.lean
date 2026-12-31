import SshEngine.Effect.Authentication

/-! # Channel close and cancellation preserve the transport queues -/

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

/-- The translation returns the fields separately from this loop. -/
private def fields (s : engine.Server B W A N M) :=
  (s.closed, s.identification_sent, s.send_sequence, s.receive_sequence,
   s.unaccounted, s.send_epoch, s.receive_epoch, s.transmitted, s.sent_under_keys,
   s.receive_keys_at, s.first_offer, s.strict, s.ext_info, s.login_ends, s.now,
   s.key_since, s.random_index, s.output, s.ready, s.held, s.transport_ready,
   s.inbox, s.arrivals, s.kept_before, s.inbox_payload, s.notices, s.channels,
   s.send_material, s.receive_material, s.exchange, s.session_id, s.peer_identification,
   s.service, s.auth, s.openings, s.local_forwards, s.remote_forwards, s.global_in,
   s.global_out, s.spare, s.settings, s.world, s.accounts)

private theorem drop_loop (address : B) (port : U32) :
    ∀ s pos r, connection.Server.drop_remote_forwards_loop buf w a s address port pos = ok r →
      ∃ kept, r = fields { s with remote_forwards := kept } := by
  apply connection.Server.drop_remote_forwards_loop.fixpoint_induct buf w a address port
    (motive := fun f => ∀ s pos r, f s pos = ok r → ∃ kept, r = fields { s with remote_forwards := kept })
  · exact Loop.answers_admissible2 (fun (s : engine.Server B W A N M) _ r => ∃ kept, r = fields { s with remote_forwards := kept })
  intro f ih s pos r run
  dsimp only at run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  split at run
  · obtain ⟨_, -, run⟩ := bind_ok_inv run
    split at run
    · obtain ⟨_, _, -, run⟩ := pair_ok run
      have kept := ih _ _ _ run
      exact kept
    · obtain ⟨_, -, run⟩ := bind_ok_inv run
      exact ih _ _ _ run
  · cases Result.ok.injEq.mp run
    exact ⟨_, rfl⟩

theorem drops_remote {address port}
    (h : connection.Server.drop_remote_forwards buf w a s address port = ok next) :
    ∃ kept, next = { s with remote_forwards := kept } := by
  rw [connection.Server.drop_remote_forwards] at h
  obtain ⟨_, loop, done⟩ := bind_ok_inv h
  obtain ⟨kept, rfl⟩ := drop_loop _ _ _ _ _ loop
  exact ⟨kept, (Result.ok.injEq.mp done).symm⟩

theorem frame_remote {address port}
    (h : connection.Server.drop_remote_forwards buf w a s address port = ok next) : Frame s next := by
  obtain ⟨_, rfl⟩ := drops_remote h
  exact ⟨rfl, rfl, rfl⟩

private theorem close_loop (peer : U32) :
    ∀ s left t, connection.Server.receive_close_loop buf w a s peer left = ok t → Frame s t := by
  apply connection.Server.receive_close_loop.fixpoint_induct buf w a peer
    (motive := fun f => ∀ s left t, f s left = ok t → Frame s t)
  · exact Loop.answers_admissible2 (fun s _ t => Frame s t)
  intro f ih s left t run
  dsimp only at run
  split at run
  · obtain ⟨_, _, -, run⟩ := pair_ok run
    obtain ⟨mid, adjust, run⟩ := bind_ok_inv run
    obtain ⟨_, -, run⟩ := bind_ok_inv run
    have kept : Frame s mid := by
      local_frame adjust
      have before := frame_hold adjust
      exact before
    exact kept.then_keep (ih _ _ _ run)
  · cases Result.ok.injEq.mp run
    exact ⟨rfl, rfl, rfl⟩

theorem frame_receive_close {pos}
    (h : connection.Server.receive_close buf w a s pos = ok next) : Frame s next := by
  rw [connection.Server.receive_close] at h
  obtain ⟨ch, _, -, call⟩ := pair_ok h
  cases ch with
  | none => cases Result.ok.injEq.mp call; exact ⟨rfl, rfl, rfl⟩
  | some _ =>
    obtain ⟨_, -, call⟩ := bind_ok_inv call
    obtain ⟨_, loop, call⟩ := bind_ok_inv call
    obtain ⟨_, close, tell⟩ := bind_ok_inv call
    have kept := close_loop _ _ _ _ loop
    exact (kept.then_keep (frame_close_channel close)).then_keep (frame_announce tell)

theorem frame_drop_newest_remote_forward {addr port}
    (h : connection.Server.drop_newest_remote_forward buf w a s addr port = ok next) : Frame s next := by
  rw [connection.Server.drop_newest_remote_forward] at h
  local_frame h

theorem frame_drop_openings {id}
    (h : connection.Server.drop_openings buf w a s id = ok next) : Frame s next := by
  rw [connection.Server.drop_openings] at h
  local_frame h

theorem frame_queue_global {reply req}
    (h : connection.Server.queue_global buf w a s reply req = ok next) : Frame s next := by
  rw [connection.Server.queue_global] at h
  local_frame h

theorem frame_open_failure {who reason}
    (h : connection.Server.open_failure buf w a s who reason = ok next) : Frame s next := by
  rw [connection.Server.open_failure] at h
  local_frame h

theorem frame_queue_channel_request {pos reply req}
    (h : connection.Server.queue_channel_request buf w a s pos reply req = ok next) : Frame s next := by
  rw [connection.Server.queue_channel_request] at h
  local_frame h

end SshEngine.StrictRun

import SshEngine.Effect.Below
import SshEngine.Effect.Transport

/-! # Output after the initial exchange is settled -/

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

theorem frame_ready {item}
    (h : engine.Server.take_ready buf w a s = ok (item, next)) : Frame s next := by
  rw [engine.Server.take_ready] at h
  local_frame h

theorem frame_sent_global {want req}
    (h : engine.Server.sent_global buf w a s want req = ok next) : Frame s next := by
  rw [engine.Server.sent_global.eq_def] at h
  obtain ⟨_, -, act⟩ := bind_ok_inv h
  obtain ⟨mid, update, call⟩ := bind_ok_inv act
  have invariant : Frame s mid := by local_frame update
  local_frame call
  all_goals exact invariant

theorem frame_sent_request {who want req}
    (h : engine.Server.sent_channel_request buf w a s who want req = ok next) : Frame s next := by
  rw [engine.Server.sent_channel_request.eq_def] at h
  obtain ⟨_, -, act⟩ := bind_ok_inv h
  obtain ⟨_, -, act⟩ := bind_ok_inv act
  obtain ⟨_, _, back, call⟩ := pair_ok act
  local_frame call
  all_goals exact frame_channel_at back _

theorem frame_confirm {who id}
    (h : engine.Server.sent_effects buf w a s (.ChannelOpenConfirmation who id) = ok next) :
    Frame s next := by
  rw [engine.Server.sent_effects] at h
  obtain ⟨_, -, act⟩ := bind_ok_inv h
  obtain ⟨_, _, back, act⟩ := pair_ok act
  obtain ⟨mid, _, change, call⟩ := pair_ok act
  have invariant : Frame s mid := by
    repeat' first
      | (with_reducible cases (Prod.mk.inj (Result.ok.injEq.mp change)).1)
        exact frame_channel_at back _
      | split at change
  local_frame call
  all_goals exact invariant

theorem sent_keys (out : Output s outs sent) (safe : Free read peer own sent)
    (run : engine.Server.sent_newkeys buf w a s = ok next) :
    Seen read peer (some own) first next outs := by
  rw [engine.Server.sent_newkeys] at run
  split at run
  · cases Result.ok.injEq.mp run; exact .extend out safe
  iterate 3 obtain ⟨_, -, run⟩ := bind_ok_inv run
  apply Seen.finish _ run
  exact .extend (out.frame rfl rfl) safe

theorem after_send (out : Output s outs sent) (safe : Free read peer own sent)
    {effect} (live : s.closed = false)
    (run : engine.Server.sent_effects buf w a s effect = ok next) :
    Seen read peer (some own) first next outs := by
  have before : Seen read peer (some own) first s outs := .extend out safe
  cases effect
  case ChannelOpenConfirmation => exact (frame_confirm run).keep before
  all_goals rw [engine.Server.sent_effects] at run
  case Kexinit =>
    obtain ⟨pending, o, -, act⟩ := pair_ok run
    have changed : Seen read peer (some own) first {s with exchange := o} outs :=
      .extend (out.frame rfl rfl) safe
    cases pending with
    | none => cases Result.ok.injEq.mp act; exact changed
    | some _ => exact changed.method live act
  case Newkeys => exact sent_keys out safe run
  case Disconnect => exact before.stop run
  case GlobalRequest => exact (frame_sent_global run).keep before
  case ChannelRequest => exact (frame_sent_request run).keep before
  case ChannelOpen => rw [engine.Server.mark_open_sent] at run
                      local_frame run
                      all_goals exact .extend (out.frame rfl rfl) safe
  case ChannelClose =>
    obtain ⟨_, -, act⟩ := bind_ok_inv run
    obtain ⟨_, _, back, call⟩ := pair_ok act
    local_frame call
    all_goals exact (frame_channel_at back _).keep before
  case UserauthFailure =>
    local_frame run
    case isFalse.isTrue =>
      apply Seen.disconnect (first := first) _ _ run
      · exact before.frame rfl rfl rfl
      · exact live
    all_goals exact .extend (out.frame rfl rfl) safe
  all_goals
    local_frame run
    all_goals exact .extend (out.frame rfl rfl) safe

theorem after_emit (out : Output s outs sent) (safe : Free read peer own sent)
    {m effect mid} (live : s.closed = false)
    (emit : engine.Server.emit buf w a s m = ok mid)
    (run : engine.Server.sent_effects buf w a mid effect = ok next) :
    Seen read peer (some own) first next outs := by
  obtain ⟨same, added⟩ := out.emit emit
  have active : mid.closed = false := (congrArg View.closed same).trans live
  rcases added with pushed | full
  · exact after_send pushed (safe.append _) active run
  · exact after_send full.2 safe active run

theorem after_service (out : Output s outs sent) (safe : Free read peer own sent)
    (live : s.closed = false) (run : engine.Server.flush_service buf w a s = ok next) :
    Seen read peer (some own) first next outs := by
  rw [engine.Server.flush_service] at run
  obtain ⟨item, mid, take, call⟩ := pair_ok run
  have kept := frame_ready take
  have ready := out.frame kept.2.1 kept.2.2
  cases item with
  | none =>
    cases Result.ok.injEq.mp call
    exact .extend ready safe
  | some _ =>
    obtain ⟨_, -, call⟩ := bind_ok_inv call
    obtain ⟨_, emit, done⟩ := bind_ok_inv call
    exact after_emit ready safe ((congrArg View.closed kept.1).trans live) emit done

end SshEngine.StrictRun

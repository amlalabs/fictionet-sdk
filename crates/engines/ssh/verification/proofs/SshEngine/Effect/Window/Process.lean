import FictionetEngineSsh.Groups.step_Server_process_all_loop
import SshEngine.Effect.Window.Arrive
import SshEngine.Effect.Window.Opens
import SshEngine.Effect.Window.Close

/-! # Packets of the client that the server processes -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh
open ReceiveBufferProofs (bind_ok_inv)
open SshEngine.StrictRun (pair_ok)

set_option autoImplicit false

namespace SshEngine.Window

variable {B W A N M : Type} {s next : engine.Server B W A N M} {buf : world.Bytes B}
  {w : world.World W B N M} {a : world.Accounts A B} {read : B → Slice U8}
  {done now ins outs : List (types.Msg B N)} {acc : Account} {n p : U32} {k : Usize}
  {m : types.Msg B N}

/-- `settle run` closes a call that says nothing about a channel. -/
local macro "settle " run:ident h:ident : tactic => `(tactic|
  exact Steady.skip (Quiet.steady (by local_frame $run; all_goals first | grind | (constructor <;> grind)) $h))

/-- Where the packet speaks of a channel's window or end, it names `n`. -/
def Names (n : U32) : types.Msg B N → Prop
  | .ChannelData r _ | .ChannelExtendedData r _ _ | .ChannelClose r => r = n
  | _ => True

theorem steady_receive_channel (h : Steady read [m] ins outs s)
    (view : ∀ b, buf.coreconvertAsRefSelfSliceU8Inst.as_ref b = ok (read b))
    (place : k.val = n.val) (names : Names n m)
    (run : connection.Server.receive_channel buf w a s k m = ok next) :
    Steady read [] ins outs next := by
  have h₀ := h
  obtain ⟨done, acc, sound, h⟩ := h
  rw [connection.Server.receive_channel] at run
  obtain ⟨o, back, get, run⟩ := pair_ok run
  cases o with
  | none => settle run h₀
  | some ch =>
    have quiet (quiet : Quiet s next) := (quiet.steady h₀).skip
    have changed {new} (same : chan new = chan ch) : Quiet s { s with channels := back (some new) } :=
      { Quiet.refl with channels := hides get (some new) (by rintro _ _ ⟨⟩ ⟨⟩; exact same) }
    have same := changed rfl
    dsimp only [Aeneas.Std.uncurry] at run
    split at run
    · exact quiet (same.trans (quiet_disconnect run))
    split at run
    case isFalse => exact quiet (same.trans (quiet_disconnect run))
    have account := (h.mutate place get).1
    have h := same.tie h
    have fresh (c) (held : acc.chans n.val = some c) : c.confirmed ∧ ¬ c.gone := by
      cases account.symm.trans held
      exact ⟨‹_›, ‹_›⟩
    cases m with
    | ChannelData _ data | ChannelExtendedData _ _ data =>
      cases names
      exact h.receive_data sound place (view data) rfl rfl (fun c held => (fresh c held).1) run
    | ChannelClose =>
      cases names
      exact h.receive_close sound place rfl rfl fresh run
    | ChannelWindowAdjust =>
      obtain ⟨more, -, run⟩ := bind_ok_inv run
      cases more with
      | none => exact quiet (same.trans (quiet_disconnect run))
      | some _ => cases Result.ok.injEq.mp run; exact quiet (changed rfl)
    | ChannelEof =>
      dsimp only at run
      split at run
      · exact quiet (same.trans (quiet_disconnect run))
      · exact quiet ((changed (new := { ch with received_eof := true }) rfl).trans
          (quiet_announce (buf := buf) (w := w) (a := a) run))
    | ChannelRequest =>
      dsimp only at run
      split at run
      · cases Result.ok.injEq.mp run; exact quiet same
      obtain ⟨_, -, run⟩ := bind_ok_inv run
      split at run
      · exact quiet (same.trans (quiet_channel_notice run))
      · exact quiet (same.trans (quiet_queue_channel_request run))
    | ChannelSuccess | ChannelFailure => exact quiet (same.trans (quiet_receive_request_reply run))
    | _ => exact quiet (same.trans (quiet_disconnect run))

theorem steady_connection_message (h : Steady read [m] ins outs s)
    (view : ∀ b, buf.coreconvertAsRefSelfSliceU8Inst.as_ref b = ok (read b))
    (run : connection.Server.connection_message buf w a s m = ok next) :
    Steady read [] ins outs next := by
  cases m
  case ChannelOpen => exact steady_receive_open h run
  case ChannelOpenConfirmation => exact steady_receive_confirmation h run
  case ChannelOpenFailure => exact steady_receive_open_failure h run
  all_goals
    simp only [connection.Server.connection_message] at run
    first
    | (obtain ⟨found, find, run⟩ := bind_ok_inv run
       cases found with
       | none => settle run h
       | some k => exact steady_receive_channel h view (find_channel find) (by simp [Names]) run)
    | settle run h

/-- A packet that waited for a service, whatever it is. -/
private theorem served {p : engine.Inbound B N} {number : U8}
    (h : Steady read [p.message] ins outs s)
    (view : ∀ b, buf.coreconvertAsRefSelfSliceU8Inst.as_ref b = ok (read b))
    (run : (if p.service_allowed then do
        let active ← engine.Server.connection_active buf w a s
        if active then connection.Server.connection_message buf w a s p.message
        else if number >= 80#u8 then do
          let service ← engine.Server.active_service buf w a s
          let (_, r) ← ring.Ring.push s.notices (.ServiceMessage service p.payload)
          ok { s with notices := r }
        else engine.Server.disconnect buf w a s engine.PROTOCOL_ERROR
      else engine.Server.disconnect buf w a s engine.PROTOCOL_ERROR) = ok next) :
    Steady read [] ins outs next := by
  split at run
  · obtain ⟨_, -, run⟩ := bind_ok_inv run
    split at run
    · exact steady_connection_message h view run
    · settle run h
  · settle run h

theorem steady_process_message {p : engine.Inbound B N} {number}
    (h : Steady read [p.message] ins outs s)
    (view : ∀ b, buf.coreconvertAsRefSelfSliceU8Inst.as_ref b = ok (read b))
    (run : auth.Server.process_message buf w a s p number = ok next) :
    Steady read [] ins outs next := by
  obtain ⟨m, _⟩ := p
  rw [auth.Server.process_message] at run
  cases m <;> first
    | exact served h view run
    | settle run h

/-- The server takes the oldest packet from the inbox. -/
theorem Steady.pop {p : engine.Inbound B N} {rest : ring.Ring (engine.Inbound B N)}
    (run : ring.Ring.pop s.inbox = ok (some p, rest)) :
    Steady read [] ins outs s → Steady read [p.message] ins outs { s with inbox := rest }
  | ⟨_, _, sound, h⟩ => by
    obtain ⟨kept, all, -⟩ := Queue.pop h.inbox run
    exact ⟨_, _, sound, { h with inbox := kept, less := by simpa [all] using h.less }⟩

theorem steady_process (h : Steady read [] ins outs s)
    (view : ∀ b, buf.coreconvertAsRefSelfSliceU8Inst.as_ref b = ok (read b))
    (run : auth.Server.process buf w a s = ok next) : Steady read [] ins outs next := by
  rw [auth.Server.process] at run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  split at run
  case isFalse => settle run h
  obtain ⟨o, _, pop, run⟩ := pair_ok run
  cases o with
  | none => settle run h
  | some p =>
    obtain ⟨_, taken, run⟩ := bind_ok_inv run
    have h := (quiet_kept_taken taken).steady (h.pop pop)
    obtain ⟨_, -, run⟩ := bind_ok_inv run
    obtain ⟨_, -, run⟩ := bind_ok_inv run
    split at run
    · exact ((quiet_disconnect run).steady h).skip
    split at run
    · split at run
      · split at run
        · cases Result.ok.injEq.mp run; exact h.skip
        · exact steady_process_message h view run
      · exact steady_process_message h view run
    · exact steady_process_message h view run

theorem steady_process_one {more : Bool} (h : Steady read [] ins outs s)
    (view : ∀ b, buf.coreconvertAsRefSelfSliceU8Inst.as_ref b = ok (read b))
    (run : step.Server.process_one buf w a s = ok (more, next)) : Steady read [] ins outs next := by
  rw [step.Server.process_one] at run
  obtain ⟨plan, -, run⟩ := bind_ok_inv run
  split at run
  · cases Result.ok.injEq.mp run; exact h
  split at run
  · obtain ⟨_, process, run⟩ := bind_ok_inv run
    cases Result.ok.injEq.mp run
    exact steady_process h view process
  · obtain ⟨_, rest, pop, run⟩ := pair_ok run
    obtain ⟨_, taken, run⟩ := bind_ok_inv run
    obtain ⟨_, stop, run⟩ := bind_ok_inv run
    cases Result.ok.injEq.mp run
    have popped : Quiet s { s with inbox := rest } :=
      { Quiet.refl with inbox := Gains.pop Same.refl pop }
    exact (popped.trans ((quiet_kept_taken taken).trans (quiet_disconnect stop))).steady h

theorem steady_process_all {count : Usize} (h : Steady read [] ins outs s)
    (view : ∀ b, buf.coreconvertAsRefSelfSliceU8Inst.as_ref b = ok (read b))
    (run : step.Server.process_all buf w a s = ok (count, next)) : Steady read [] ins outs next := by
  suffices ∀ s count (r : Usize × engine.Server B W A N M), step.Server.process_all_loop buf w a s count = ok r →
      Steady read [] ins outs s → Steady read [] ins outs r.2 from this _ _ _ run h
  apply step.Server.process_all_loop.fixpoint_induct buf w a (motive := fun f =>
    ∀ s count (r : Usize × engine.Server B W A N M), f s count = ok r → Steady read [] ins outs s → Steady read [] ins outs r.2)
  · exact Loop.answers_admissible2 (fun s _ (r : Usize × engine.Server B W A N M) =>
      Steady read [] ins outs s → Steady read [] ins outs r.2)
  intro f ih s count r run h
  dsimp only at run
  obtain ⟨_, _, one, run⟩ := pair_ok run
  have h := steady_process_one h view one
  dsimp only [Aeneas.Std.uncurry] at run
  split at run
  · obtain ⟨_, -, run⟩ := bind_ok_inv run
    exact ih _ _ _ run h
  · cases Result.ok.injEq.mp run
    exact h

end SshEngine.Window

import FictionetEngineSsh.Groups.engine_Server_flush_service
import FictionetEngineSsh.Groups.engine_Server_flush_transport
import SshEngine.Effect.Window.Close
import SshEngine.Effect.Window.QuietExchange

/-! # What the server notes about a packet that left -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh
open ReceiveBufferProofs (bind_ok_inv)
open SshEngine.StrictRun (pair_ok)

set_option autoImplicit false

namespace SshEngine.Window

variable {B W A N M : Type} {s next : engine.Server B W A N M} {buf : world.Bytes B}
  {w : world.World W B N M} {a : world.Accounts A B} {read : B → Slice U8}
  {done now ins outs : List (types.Msg B N)} {acc : Account} {n p : U32} {sent : engine.Sent B}

/-- These packets change what the server knows of a channel. -/
def Marks : engine.Sent B → Prop
  | .ChannelClose _ | .ChannelOpen _ | .ChannelOpenConfirmation _ _ => True
  | _ => False

theorem quiet_effects (plain : ¬ Marks sent)
    (run : engine.Server.sent_effects buf w a s sent = ok next) : Quiet s next := by
  cases sent
  case ChannelClose | ChannelOpen | ChannelOpenConfirmation => exact absurd trivial plain
  all_goals
    simp only [engine.Server.sent_effects] at run
    local_frame run
    all_goals (constructor <;> grind)

/-- The server's CLOSE left. -/
theorem closed_effects (h : Tie read done now ins outs s acc) (sound : acc.Sound)
    (run : engine.Server.sent_effects buf w a s (.ChannelClose p) = ok next) :
    Steady read now ins outs next := by
  simp only [engine.Server.sent_effects] at run
  obtain ⟨key, -, run⟩ := bind_ok_inv run
  obtain ⟨o, back, at_, run⟩ := pair_ok run
  cases key with
  | none =>
    obtain ⟨rfl, rfl⟩ := channel_at at_
    cases Result.ok.injEq.mp run
    exact ⟨done, acc, sound, h⟩
  | some k =>
    obtain ⟨back, get, rfl⟩ := channel_at at_
    cases o with
    | none =>
      cases Result.ok.injEq.mp run
      exact Quiet.steady (by constructor <;> grind) ⟨done, acc, sound, h⟩
    | some ch =>
      cases Result.ok.injEq.mp run
      have number : ch.id.val = k.val :=
        sound.chan_id k.val (chan ch) (by rw [h.chans, ← (Table.get_mut h.channels get).1]; rfl)
      obtain ⟨account, change⟩ := h.mutate number.symm get
      obtain ⟨channels, chans⟩ := change { ch with sent_close := true }
      exact ⟨done, _, sound.sent_close account, { h with channels, chans }⟩

/-- The server's own open left. -/
theorem opened_effects (h : Tie read done now ins outs s acc) {o : engine.Opening B}
    (held : item s.openings n.val = some o)
    (run : engine.Server.sent_effects buf w a s (.ChannelOpen n) = ok next) :
    Tie read done now ins outs next
      { acc with asks := put acc.asks n.val (some { ask o with sent := true }) } := by
  simp only [engine.Server.sent_effects, engine.Server.mark_open_sent, lift, bind_ok] at run
  obtain ⟨found, back, get, run⟩ := pair_ok run
  obtain ⟨rfl, after⟩ := Table.get_mut h.openings get
  rw [place_val] at run after
  simp only [held] at run after
  cases Result.ok.injEq.mp run
  obtain ⟨openings, items⟩ := after (some { o with sent := true })
  exact { h with openings, asks := items ▸ put_view h.asks n.val (some { o with sent := true }) }

/-- The confirmation of the client's open left. -/
theorem confirmed_effects (h : Tie read done now ins outs s acc) {ch : engine.Channel B}
    (held : item s.channels n.val = some ch) (peer : ch.peer = p)
    (run : engine.Server.sent_effects buf w a s (.ChannelOpenConfirmation p n) = ok next) :
    Tie read done now ins outs next
      { acc with chans := put acc.chans n.val (some { chan ch with confirmed := true }) } := by
  subst peer
  simp only [engine.Server.sent_effects] at run
  obtain ⟨found, find, run⟩ := bind_ok_inv run
  obtain ⟨o, back, at_, run⟩ := pair_ok run
  obtain _ | k := found
  · simp [no_channel find] at held
  obtain ⟨back, get, rfl⟩ := channel_at at_
  have place := find_channel find
  have same := (Table.get_mut h.channels get).1
  rw [place, held] at same
  subst same
  obtain ⟨-, change⟩ := h.mutate place get
  obtain ⟨channels, chans⟩ := change { ch with confirmed := true }
  obtain ⟨_, _, mark_, run⟩ := pair_ok run
  simp only [ite_true] at mark_
  cases Result.ok.injEq.mp mark_
  obtain ⟨_, _, -, run⟩ := pair_ok run
  cases Result.ok.injEq.mp run
  exact { h with channels, chans }

end SshEngine.Window

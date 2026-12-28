import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Read
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.ArmIdle
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Row.alive_Conn_delete_timed_out
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Row.alive_Conn_keep_alive_due
import FictionetLayerTcp.Groups.alive_Conn_owe_keep_alive
import FictionetLayerTcp.Groups.alive_Conn_idle_due

/-! # `alive.Conn.idle_due` keeps the path MSS

It neither reads nor writes `send_cold.path_mss` (native `crates/layers/tcp/src`):
run on a row with the path MSS set, it answers what it answers on the
original row, with the path MSS set.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

private theorem alive_Conn_undelivered_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)}
    {iM : core.convert.AsMut B (Slice U8)} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} {x y : conn.Conn B E}
    (h : ∃ pm, x = setPath pm y) :
    alive.Conn.undelivered iR iM eR eM x = alive.Conn.undelivered iR iM eR eM y := by
  obtain ⟨pm, rfl⟩ := h
  rfl

local macro_rules
  | `(tactic| path_read) =>
      `(tactic| ((with_reducible refine bind_eq (alive_Conn_undelivered_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

theorem alive_Conn_idle_due_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E) (now : U64) :
    alive.Conn.idle_due iR iM eR eM (setPath pm self) now =
      mapSnd (setPath pm) <$> alive.Conn.idle_due iR iM eR eM self now := by
  unfold alive.Conn.idle_due
  repeat any_goals (frame_sim pm)

theorem alive_Conn_idle_due_sm {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {pm : U64} {x y : conn.Conn B E} {now : U64} (h : x = setPath pm y) :
    alive.Conn.idle_due iR iM eR eM x now = mapSnd (setPath pm) <$> alive.Conn.idle_due iR iM eR eM y now := by
  subst h
  exact alive_Conn_idle_due_pf iR iM eR eM pm y now

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine alive_Conn_idle_due_sm ?_); exact rfl))

end TcpLayerSentFrame

import TcpLayer.Effect.Output.ProbeTimeout
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Read
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Row.output_Conn_timeout_counted
import FictionetLayerTcp.Groups.output_Conn_timeout_counted

/-! # `output.Conn.probe_timeout` keeps the path MSS

It neither reads nor writes `send_cold.path_mss` (native `layers/tcp/src`):
run on a row with the path MSS set, it answers what it answers on the
original row, with the path MSS set.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem output_Conn_probe_timeout_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E) (now : U64) :
    output.Conn.probe_timeout iR iM eR eM (setPath pm self) now =
      mapSnd (setPath pm) <$> output.Conn.probe_timeout iR iM eR eM self now := by
  rw [TcpEffect.probe_timeout_eq, TcpEffect.probe_timeout_eq]
  refine bind_sim (mapSnd (setPath pm))
    (ite_sim (fun _ => output_Conn_timeout_counted_pf iR iM eR eM pm self now false) (fun _ => ok_sim rfl)) (fun ⟨ended, row⟩ => ?_)
  refine uncurry_sim ?_
  cases ended <;> exact ok_sim rfl

theorem output_Conn_probe_timeout_sm {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {pm : U64} {x y : conn.Conn B E} {now : U64} (h : x = setPath pm y) :
    output.Conn.probe_timeout iR iM eR eM x now =
      mapSnd (setPath pm) <$> output.Conn.probe_timeout iR iM eR eM y now := by
  subst h
  exact output_Conn_probe_timeout_pf iR iM eR eM pm y now

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine output_Conn_probe_timeout_sm ?_); exact rfl))

end TcpLayerSentFrame

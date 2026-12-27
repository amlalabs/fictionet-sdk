import TcpLayer.Lemmas.Flight.Query
import TcpLayer.Effect.Arrive.Constants

/-! # What a path-retry plan is, for the planner's readers

`Conn::plan_open` plans an armed path repair (`plan_path_retry`) before new data. The
readers of `plan_open` need a few facts of such a plan beyond `plan_path_retry_some_pure`:
it goes only into an open send window (`window_pos`), its text fits `data_mss`
(`text_fits`), and it occupies sequence space: text, or a FIN (`occupies`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect

set_option autoImplicit false

namespace TcpLayerPathRetryPlan

variable {B E : Type}
  {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row : conn.Conn B E} {p : output.Plan}

/-- A path-retry plan goes only into an open send window. -/
theorem window_pos (h : output.Conn.plan_path_retry bR bM eR eM row = ok (some p)) :
    0 < row.incarnation.send.window.val := by
  obtain ⟨_, _, una, _, within, _, payload⟩ := TcpLayerFlight.plan_path_retry_some_pure h
  cases payload with
  | data positive _ _ => omega
  | fin _ _ _ _ _ _ opened _ => exact opened

/-- A path-retry plan carries text or a FIN, and nothing else that uses sequence space. -/
theorem occupies (h : output.Conn.plan_path_retry bR bM eR eM row = ok (some p)) :
    0 < p.text.val ∨
      ((p.flags &&& arrive.FIN) ≠ 0#u8 ∧ (p.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) := by
  obtain ⟨_, _, _, _, _, _, payload⟩ := TcpLayerFlight.plan_path_retry_some_pure h
  cases payload with
  | data positive _ _ => exact Or.inl positive
  | fin _ _ _ _ flags _ _ _ =>
    refine Or.inr ⟨?_, ?_⟩ <;> rw [flags, arrive.ACK_eq, arrive.FIN_eq] <;> try rw [arrive.SYN_eq]
    all_goals decide

/-- The text of a path-retry plan fits `data_mss`: the planner takes at most `data_mss`
octets of the hole (`min (min (end - start) held) data_mss`). -/
theorem text_fits (h : output.Conn.plan_path_retry bR bM eR eM row = ok (some p))
    (positive : 0 < p.text.val) :
    ∃ dm, output.Conn.data_mss bR bM eR eM row = ok dm ∧ p.text.val ≤ dm.val := by
  match (plan_path_retry_effect bR bM eR eM row (some p)).mp h with
  | .no_hole (fin_plan := selected) .. =>
    obtain ⟨_, _, rfl, _⟩ := TcpLayerFlight.path_retry_fin_only_some selected
    exact absurd positive (Nat.lt_irrefl 0)
  | .planned (avail := av) (dmss := dm) (text := tx) (data_mss_ok := hdm) (min_ok := hmin)
      (plan_ok := hpl) .. =>
    obtain ⟨_, htx⟩ := plan_again_fields bR bM eR eM hpl
    refine ⟨dm, hdm, ?_⟩
    have hminv : tx.val = min av.val dm.val := by
      rw [min64_eq, Result.ok.injEq] at hmin; rw [← hmin]; exact lesser_val av dm
    rw [TcpLayerFlight.path_retry_data_text, htx]
    omega

end TcpLayerPathRetryPlan

module

public import FictionetLayerTcp.Groups.output_Conn_data_mss
public import TcpLayer.Effect.Output.WithTimers
import all FictionetLayerTcp.Groups.output_Conn_data_mss
import all FictionetLayerTcp.Groups.output_Conn_data_mss_cold
import all FictionetLayerTcp.Groups.output_Conn_sack_blocks_cap

@[expose] public section

/-! # `Conn::data_mss`, the one place proofs read it

`data_mss` returns `send_mss` on the hot path (`cold_mask &&& COLD_TX = 0`) and
delegates to `data_mss_cold` otherwise.

`data_mss_effect` states both outcomes as `DataMssRun`. This is the only file
that unfolds `output.Conn.data_mss`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `data_mss` answers. -/
inductive DataMssRun (self : conn.Conn B E) : U64 → Prop
  | hot
      (clear : (self.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8) :
      DataMssRun self self.incarnation.agreed.send_mss
  | cold {out : U64}
      (set : (self.incarnation.cold_mask &&& conn.COLD_TX) ≠ 0#u8)
      (cold_ok : output.Conn.data_mss_cold iR iM eR eM self = ok out) :
      DataMssRun self out

/-- `DataMssRun` is deterministic. -/
theorem DataMssRun.det {self : conn.Conn B E} {r1 r2 : U64}
    (h1 : DataMssRun iR iM eR eM self r1) (h2 : DataMssRun iR iM eR eM self r2) : r1 = r2 := by
  match h1, h2 with
  | .hot (clear := _), .hot (clear := _) => rfl
  | .hot (clear := hc), .cold (set := hs) .. => exact absurd hc hs
  | .cold (set := hs) .., .hot (clear := hc) => exact absurd hc hs
  | .cold (cold_ok := h1) .., .cold (cold_ok := h2) .. =>
    rw [h1, Result.ok.injEq] at h2
    exact h2

theorem data_mss_to_run {self : conn.Conn B E} {out : U64}
    (h : output.Conn.data_mss iR iM eR eM self = ok out) :
    DataMssRun iR iM eR eM self out := by
  unfold output.Conn.data_mss at h
  simp only [lift, bind_ok] at h
  by_cases hc : (self.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8
  · simp only [hc, ↓reduceIte, Result.ok.injEq] at h
    subst h
    exact .hot hc
  · simp only [hc, ↓reduceIte] at h
    exact .cold hc h

theorem data_mss_of_run {self : conn.Conn B E} {out : U64}
    (run : DataMssRun iR iM eR eM self out) :
    output.Conn.data_mss iR iM eR eM self = ok out := by
  unfold output.Conn.data_mss
  simp only [lift, bind_ok]
  match run with
  | .hot (clear := hc) =>
    simp only [hc, ↓reduceIte]
  | .cold (set := hs) (cold_ok := hcold) =>
    simp only [hs, ↓reduceIte]
    exact hcold

/-- The effect lemma of `data_mss`, the only proof that unfolds it. -/
theorem data_mss_effect (self : conn.Conn B E) (out : U64) :
    output.Conn.data_mss iR iM eR eM self = ok out ↔ DataMssRun iR iM eR eM self out :=
  ⟨data_mss_to_run iR iM eR eM, data_mss_of_run iR iM eR eM⟩

/-- `data_mss` with `COLD_TX` clear is `agreed.send_mss`. -/
theorem data_mss_hot (c : conn.Conn B E)
    (h0 : (c.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8) :
    output.Conn.data_mss iR iM eR eM c = ok c.incarnation.agreed.send_mss :=
  (data_mss_effect iR iM eR eM c _).mpr (.hot h0)

/-- `data_mss` with `COLD_TX` set is `data_mss_cold`. -/
theorem data_mss_cold_eq (c : conn.Conn B E)
    (h1 : (c.incarnation.cold_mask &&& conn.COLD_TX) ≠ 0#u8) :
    output.Conn.data_mss iR iM eR eM c = output.Conn.data_mss_cold iR iM eR eM c := by
  unfold output.Conn.data_mss
  simp only [lift, bind_ok, h1, ↓reduceIte]

/-- It reads no timer, and of the marks only `COLD_TX`. The planners of a resend ask it of the row as here. -/
theorem data_mss_timers {row other : conn.Conn B E}
    (tx : other.incarnation.cold_mask &&& conn.COLD_TX = row.incarnation.cold_mask &&& conn.COLD_TX)
    (resend : conn.Resend) (fin : conn.Fin) (recovery : congestion.Recovery) (cold : conn.SendCold) :
    output.Conn.data_mss iR iM eR eM { withTimersOf row other with
        incarnation.resend := resend, incarnation.send.fin := fin, incarnation.congestion.recovery := recovery,
        incarnation.send_cold := cold } =
      output.Conn.data_mss iR iM eR eM { row with
        incarnation.resend := resend, incarnation.send.fin := fin, incarnation.congestion.recovery := recovery,
        incarnation.send_cold := cold } := by
  unfold output.Conn.data_mss
  simp only [tx]
  rfl

end TcpEffect

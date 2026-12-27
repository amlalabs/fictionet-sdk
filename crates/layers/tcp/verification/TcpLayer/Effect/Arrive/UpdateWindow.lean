import FictionetLayerTcp.Groups.arrive_Conn_update_window
import Library

/-! # `Conn::update_window`, the one place proofs read it

`Conn::update_window self position ack field` casts the advertised 16-bit
window `field` to `u64`, shifts it left by `incarnation.agreed.send_shift`,
and delegates to `arrive.Conn.update_window_scaled` with the scaled width.

`update_window_effect` states a run as `UpdateWindowRun`, and
`update_window_eq_scaled` rewrites `update_window` to `update_window_scaled`
once the shift succeeds. This is the only file that unfolds
`arrive.Conn.update_window`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `arrive.Conn.update_window` does: casts `field` to `u64`,
shifts left by `agreed.send_shift`, and delegates to
`arrive.Conn.update_window_scaled`. -/
inductive UpdateWindowRun (self : conn.Conn B E) (position ack : U64) (field : U16)
    (out : conn.Conn B E) : Prop
  /-- Shifts `field` to `u64` left by `agreed.send_shift` and delegates to
  `arrive.Conn.update_window_scaled`. -/
  | update {window : U64}
      (shift_ok : UScalar.cast .U64 field <<< self.incarnation.agreed.send_shift = ok window)
      (scaled_ok : arrive.Conn.update_window_scaled iR iM eR eM self position ack window = ok out) :
      UpdateWindowRun self position ack field out

/-- `arrive.Conn.update_window` succeeds with `out` iff `UpdateWindowRun` holds. -/
theorem update_window_effect (self : conn.Conn B E) (position ack : U64) (field : U16)
    (out : conn.Conn B E) :
    arrive.Conn.update_window iR iM eR eM self position ack field = ok out ↔
      UpdateWindowRun iR iM eR eM self position ack field out := by
  constructor
  · intro h
    unfold arrive.Conn.update_window at h
    simp only [lift, bind_ok] at h
    obtain ⟨window, hshift, hscaled⟩ := Library.bind_ok_inv h
    exact .update hshift hscaled
  · intro h
    match h with
    | .update (shift_ok := hshift) (scaled_ok := hscaled) =>
      unfold arrive.Conn.update_window
      simp only [lift, bind_ok, hshift, hscaled]

/-- Every run of `arrive.Conn.update_window` produces the same connection. -/
theorem UpdateWindowRun.det {self : conn.Conn B E} {position ack : U64} {field : U16}
    {out1 out2 : conn.Conn B E}
    (h1 : UpdateWindowRun iR iM eR eM self position ack field out1)
    (h2 : UpdateWindowRun iR iM eR eM self position ack field out2) :
    out1 = out2 :=
  Library.ok_inj
    (((update_window_effect iR iM eR eM self position ack field out1).mpr h1).symm.trans
      ((update_window_effect iR iM eR eM self position ack field out2).mpr h2))

/-- When shifting `field` by `send_shift` yields `window`, `update_window`
equals `update_window_scaled` with `window`. -/
theorem update_window_eq_scaled (self : conn.Conn B E) (position ack : U64) (field : U16)
    {window : U64}
    (shift_ok : UScalar.cast .U64 field <<< self.incarnation.agreed.send_shift = ok window) :
    arrive.Conn.update_window iR iM eR eM self position ack field =
      arrive.Conn.update_window_scaled iR iM eR eM self position ack window := by
  unfold arrive.Conn.update_window
  simp only [lift, bind_ok, shift_ok]

end TcpEffect

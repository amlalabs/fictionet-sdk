import FictionetLayerTcp.Groups.output_Conn_sendable
import Library

/-! # `Conn::sendable`, the one place proofs read it

`sendable` queries `unsent` and `data_mss`, then calls `sendable_counted`.

`sendable_effect` states a run as `SendableRun`. This is the only file that
unfolds `output.Conn.sendable`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `sendable` answers. -/
inductive SendableRun (self : conn.Conn B E) : U64 → Prop
  | mk {u dm out : U64}
      (unsent_ok : conn.Conn.unsent iR iM eR eM self = ok u)
      (mss_ok : output.Conn.data_mss iR iM eR eM self = ok dm)
      (counted_ok : output.Conn.sendable_counted iR iM eR eM self u dm = ok out) :
      SendableRun self out

/-- `SendableRun` is deterministic. -/
theorem SendableRun.det {self : conn.Conn B E} {r1 r2 : U64}
    (h1 : SendableRun iR iM eR eM self r1) (h2 : SendableRun iR iM eR eM self r2) : r1 = r2 := by
  match h1, h2 with
  | .mk (unsent_ok := hu1) (mss_ok := hm1) (counted_ok := hc1),
    .mk (unsent_ok := hu2) (mss_ok := hm2) (counted_ok := hc2) =>
    rw [hu1, Result.ok.injEq] at hu2; subst hu2
    rw [hm1, Result.ok.injEq] at hm2; subst hm2
    rw [hc1, Result.ok.injEq] at hc2; exact hc2

theorem sendable_to_run {self : conn.Conn B E} {out : U64}
    (h : output.Conn.sendable iR iM eR eM self = ok out) :
    SendableRun iR iM eR eM self out := by
  unfold output.Conn.sendable at h
  obtain ⟨u, hu, h1⟩ := Library.bind_ok_inv h
  obtain ⟨dm, hdm, hc⟩ := Library.bind_ok_inv h1
  exact .mk hu hdm hc

theorem sendable_of_run {self : conn.Conn B E} {out : U64}
    (run : SendableRun iR iM eR eM self out) :
    output.Conn.sendable iR iM eR eM self = ok out := by
  unfold output.Conn.sendable
  match run with
  | .mk (unsent_ok := hu) (mss_ok := hdm) (counted_ok := hc) =>
    rw [hu, bind_ok, hdm, bind_ok]
    exact hc

/-- The effect lemma of `sendable`, the only proof that unfolds it. -/
theorem sendable_effect (self : conn.Conn B E) (out : U64) :
    output.Conn.sendable iR iM eR eM self = ok out ↔ SendableRun iR iM eR eM self out :=
  ⟨sendable_to_run iR iM eR eM, sendable_of_run iR iM eR eM⟩

end TcpEffect

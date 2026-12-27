import FictionetLayerTcp.Groups.output_Conn_fits
import Library

/-! # `Conn::fits`, the one place proofs read it

`fits` computes the payload that fits in the remaining send window and
congestion window from `SND.UNA`, capped by `unsent` and `mss`.

`fits_effect` states a run as `FitsRun`. This is the only file that unfolds
`output.Conn.fits`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `fits` answers. -/
inductive FitsRun (self : conn.Conn B E) (unsent mss : U64) : U64 → Prop
  | mk {window rightEdge room minRoom out : U64}
      (win_ok : seq.min64 self.incarnation.send.window self.incarnation.congestion.cwnd =
        ok window)
      (edge_ok : self.incarnation.send.una + window = ok rightEdge)
      (room_ok : seq.sub0 rightEdge self.incarnation.send.next = ok room)
      (unsent_ok : seq.min64 room unsent = ok minRoom)
      (mss_ok : seq.min64 minRoom mss = ok out) :
      FitsRun self unsent mss out

/-- `FitsRun` is deterministic. -/
theorem FitsRun.det {self : conn.Conn B E} {unsent mss r1 r2 : U64}
    (h1 : FitsRun self unsent mss r1) (h2 : FitsRun self unsent mss r2) : r1 = r2 := by
  match h1, h2 with
  | .mk (win_ok := hw1) (edge_ok := he1) (room_ok := hr1) (unsent_ok := hu1) (mss_ok := hm1),
    .mk (win_ok := hw2) (edge_ok := he2) (room_ok := hr2) (unsent_ok := hu2) (mss_ok := hm2) =>
    rw [hw1, Result.ok.injEq] at hw2; subst hw2
    rw [he1, Result.ok.injEq] at he2; subst he2
    rw [hr1, Result.ok.injEq] at hr2; subst hr2
    rw [hu1, Result.ok.injEq] at hu2; subst hu2
    rw [hm1, Result.ok.injEq] at hm2
    exact hm2

theorem fits_to_run {self : conn.Conn B E} {unsent mss out : U64}
    (h : output.Conn.fits iR iM eR eM self unsent mss = ok out) :
    FitsRun self unsent mss out := by
  unfold output.Conn.fits at h
  obtain ⟨window, hwin, h1⟩ := Library.bind_ok_inv h
  obtain ⟨rightEdge, hedge, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨room, hroom, h3⟩ := Library.bind_ok_inv h2
  obtain ⟨minRoom, hmin, hmss⟩ := Library.bind_ok_inv h3
  exact .mk hwin hedge hroom hmin hmss

theorem fits_of_run {self : conn.Conn B E} {unsent mss out : U64}
    (run : FitsRun self unsent mss out) :
    output.Conn.fits iR iM eR eM self unsent mss = ok out := by
  unfold output.Conn.fits
  match run with
  | .mk (win_ok := hwin) (edge_ok := hedge) (room_ok := hroom)
      (unsent_ok := hmin) (mss_ok := hmss) =>
    rw [hwin, bind_ok, hedge, bind_ok, hroom, bind_ok, hmin, bind_ok]
    exact hmss

/-- The effect lemma of `fits`, the only proof that unfolds it. -/
theorem fits_effect (self : conn.Conn B E) (unsent mss out : U64) :
    output.Conn.fits iR iM eR eM self unsent mss = ok out ↔ FitsRun self unsent mss out :=
  ⟨fits_to_run iR iM eR eM, fits_of_run iR iM eR eM⟩

end TcpEffect

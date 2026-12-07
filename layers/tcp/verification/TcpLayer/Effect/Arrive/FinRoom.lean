import FictionetLayerTcp.Groups.arrive_Conn_fin_room
import Library

/-! # `Conn::fin_room`, the one place proofs read it

`Conn::fin_room self` returns the distance from `RCV.NXT` to a kept early FIN
(`early_fin - next`) when `early_fin ≥ next`, or `seq.FAR` otherwise.

`fin_room_effect` states a run as `FinRoomRun`. This is the only file that
unfolds `arrive.Conn.fin_room`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `arrive.Conn.fin_room` answers. -/
inductive FinRoomRun (self : conn.Conn B E) : U64 → Prop
  /-- Kept early FIN is at or ahead of `RCV.NXT`: returns `early_fin - next`. -/
  | ahead {room : U64}
      (ge : self.incarnation.recv.next ≤ self.incarnation.recv_cold.early_fin)
      (sub_ok : self.incarnation.recv_cold.early_fin - self.incarnation.recv.next = ok room) :
      FinRoomRun self room
  /-- Early FIN is behind `RCV.NXT`: returns `seq.FAR`. -/
  | behind (lt : ¬ self.incarnation.recv.next ≤ self.incarnation.recv_cold.early_fin) :
      FinRoomRun self seq.FAR

/-- Every run of `arrive.Conn.fin_room` produces the same value. -/
theorem FinRoomRun.det {self : conn.Conn B E} {r1 r2 : U64}
    (h1 : FinRoomRun self r1) (h2 : FinRoomRun self r2) : r1 = r2 := by
  match h1 with
  | .ahead (ge := hge1) (sub_ok := hs1) =>
    match h2 with
    | .ahead (sub_ok := hs2) .. => exact Library.ok_inj (hs1.symm.trans hs2)
    | .behind (lt := hlt2) => exact absurd hge1 hlt2
  | .behind (lt := hlt1) =>
    match h2 with
    | .ahead (ge := hge2) .. => exact absurd hge2 hlt1
    | .behind .. => rfl

/-- `arrive.Conn.fin_room` succeeds with `out` iff `FinRoomRun` holds. -/
theorem fin_room_effect (self : conn.Conn B E) (out : U64) :
    arrive.Conn.fin_room iR iM eR eM self = ok out ↔ FinRoomRun self out := by
  constructor
  · intro h
    unfold arrive.Conn.fin_room at h
    by_cases hge : self.incarnation.recv_cold.early_fin ≥ self.incarnation.recv.next
    · simp only [hge, ↓reduceIte] at h
      exact .ahead hge h
    · simp only [hge, ↓reduceIte] at h
      cases Library.ok_inj h
      exact .behind hge
  · intro h
    unfold arrive.Conn.fin_room
    match h with
    | .ahead (ge := hge) (sub_ok := hs) =>
      have hge' : self.incarnation.recv_cold.early_fin ≥ self.incarnation.recv.next := hge
      simp only [hge', ↓reduceIte, hs]
    | .behind (lt := hlt) =>
      have hlt' : ¬ self.incarnation.recv_cold.early_fin ≥ self.incarnation.recv.next := hlt
      simp only [hlt', ↓reduceIte]

end TcpEffect

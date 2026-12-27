import FictionetLayerTcp
import Library

/-! # `Conn::consume_cold`, the one place proofs read it

After the user took octets, the receive side's cold state records how far
the user has read: `consumed` is RCV.NXT less what the queue still holds
(and one for a FIN taken). Once the user has read up to the urgent pointer
the urgent signal is cleared and the cold mask refreshed
(`refresh_cold_mask`); before it, only `consumed` moves.

`consume_cold_effect` states a run as `ConsumeColdRun`. It is the only proof
that unfolds `user.Conn.consume_cold`. Read a run with
`cases (consume_cold_effect …).mp h with | past add sub reached refresh => … | before add sub short => …`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Library (bind_ok_inv)

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row with `consumed` recorded and the urgent signal cleared. -/
def consumedPast (self : conn.Conn B E) (consumed : U64) : conn.Conn B E :=
  { self with
    incarnation :=
      { self.incarnation with
        recv_cold := { self.incarnation.recv_cold with consumed, urgent_signaled := false } } }

/-- The row with `consumed` recorded. -/
def consumedBefore (self : conn.Conn B E) (consumed : U64) : conn.Conn B E :=
  { self with
    incarnation :=
      { self.incarnation with recv_cold := { self.incarnation.recv_cold with consumed } } }

/-- What a run of `consume_cold` answered. -/
inductive ConsumeColdRun (self : conn.Conn B E) : conn.Conn B E → Prop
  /-- Read up to the urgent pointer: the signal cleared, the cold mask refreshed. -/
  | past {held consumed : U64} {r : conn.Conn B E}
      (add : UScalar.cast .U64 self.recv_buffer.len +
        UScalar.cast_fromBool .U64 self.incarnation.recv.fin = ok held)
      (sub : seq.sub0 self.incarnation.recv.next held = ok consumed)
      (reached : consumed >= self.incarnation.recv.urgent)
      (refresh : conn.Conn.refresh_cold_mask iR iM eR eM (consumedPast self consumed) = ok r) :
      ConsumeColdRun self r
  /-- Short of the urgent pointer: only `consumed` moves. -/
  | before {held consumed : U64}
      (add : UScalar.cast .U64 self.recv_buffer.len +
        UScalar.cast_fromBool .U64 self.incarnation.recv.fin = ok held)
      (sub : seq.sub0 self.incarnation.recv.next held = ok consumed)
      (short : ¬ consumed >= self.incarnation.recv.urgent) :
      ConsumeColdRun self (consumedBefore self consumed)

theorem consume_cold_to_run {self r : conn.Conn B E}
    (h : user.Conn.consume_cold iR iM eR eM self = ok r) : ConsumeColdRun iR iM eR eM self r := by
  unfold user.Conn.consume_cold at h
  simp only [lift, bind_ok] at h
  obtain ⟨held, add, h⟩ := bind_ok_inv h
  obtain ⟨consumed, sub, h⟩ := bind_ok_inv h
  by_cases reached : consumed >= self.incarnation.recv.urgent
  · simp only [reached, ↓reduceIte] at h
    exact .past add sub reached h
  · simp only [reached, ↓reduceIte] at h
    cases Library.ok_inj h
    exact .before add sub reached

theorem consume_cold_of_run {self r : conn.Conn B E} (run : ConsumeColdRun iR iM eR eM self r) :
    user.Conn.consume_cold iR iM eR eM self = ok r := by
  unfold user.Conn.consume_cold
  cases run with
  | past add sub reached refresh =>
    simp only [lift, bind_ok, add, sub, reached, ↓reduceIte]
    exact refresh
  | before add sub short =>
    simp only [lift, bind_ok, add, sub, short, ↓reduceIte]
    try rfl

/-- `consume_cold`, stated once: a run answers `r` exactly when `ConsumeColdRun` says so. -/
theorem consume_cold_effect (self r : conn.Conn B E) :
    user.Conn.consume_cold iR iM eR eM self = ok r ↔ ConsumeColdRun iR iM eR eM self r :=
  ⟨consume_cold_to_run iR iM eR eM, consume_cold_of_run iR iM eR eM⟩

end TcpEffect

import FictionetLayerTcp
import Library

/-! # `Conn::seat_iss`, the one place proofs read it

`seat_iss` seats the row's initial send sequence number: `start` is one ISN
cycle (`CYCLE`) plus `iss`, and SND.ISS, SND.UNA, SND.NXT, SND.MAX, SND.WL2
and the congestion state's recovery point all become `start`; the ISN is
marked seated. A row with urgent data pending keeps its urgent pointer at the
same offset past the new ISS (the offset past the old ISS, `seq.sub0`).

`seat_iss_effect` states a run as `SeatIssRun`. It is the only proof that
unfolds `user.Conn.seat_iss`. Read a run with
`cases (seat_iss_effect …).mp h with | quiet add urgentActive => … | urgent add urgentActive offset => …`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Library (bind_ok_inv)

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row seated at `start`: every send sequence variable and the recovery point at `start`. -/
def seated (self : conn.Conn B E) (start : U64) : conn.Conn B E :=
  { self with
    incarnation :=
      { self.incarnation with
        send :=
          { self.incarnation.send with
            iss := start, una := start, next := start, max := start, wl2 := start },
        congestion := { self.incarnation.congestion with recover := start },
        isn := conn.Isn.Seated } }

/-- The row seated at `start` with its urgent pointer at `urgent`. -/
def seatedUrgent (self : conn.Conn B E) (start urgent : U64) : conn.Conn B E :=
  { self with
    incarnation :=
      { self.incarnation with
        send :=
          { self.incarnation.send with
            iss := start, una := start, next := start, max := start, wl2 := start },
        congestion := { self.incarnation.congestion with recover := start },
        isn := conn.Isn.Seated,
        send_cold := { self.incarnation.send_cold with urgent } } }

/-- What a run of `seat_iss` answered. -/
inductive SeatIssRun (self : conn.Conn B E) (iss : U32) : conn.Conn B E → Prop
  /-- No urgent data pending: the row seated at `start`. -/
  | quiet {start : U64}
      (add : seq.CYCLE + core.convert.num.FromU64U32.from iss = ok start)
      (urgentActive : self.incarnation.send_cold.urgent_active = false) :
      SeatIssRun self iss (seated self start)
  /-- Urgent data pending: seated, the urgent pointer `off` past the new ISS. -/
  | urgent {start off : U64}
      (add : seq.CYCLE + core.convert.num.FromU64U32.from iss = ok start)
      (urgentActive : self.incarnation.send_cold.urgent_active = true)
      (offset : seq.sub0 self.incarnation.send_cold.urgent
        (core.num.U64.saturating_add self.incarnation.send.iss 1#u64) = ok off) :
      SeatIssRun self iss
        (seatedUrgent self start
          (core.num.U64.saturating_add (core.num.U64.saturating_add start 1#u64) off))

theorem seat_iss_to_run {self r : conn.Conn B E} {iss : U32}
    (h : user.Conn.seat_iss iR iM eR eM self iss = ok r) : SeatIssRun self iss r := by
  unfold user.Conn.seat_iss at h
  simp only [lift, bind_ok] at h
  obtain ⟨start, add, h⟩ := bind_ok_inv h
  cases urgentActive : self.incarnation.send_cold.urgent_active with
  | false =>
    simp only [eq_false (show ¬ self.incarnation.send_cold.urgent_active = true by rw [urgentActive]; decide), ↓reduceIte] at h
    cases Library.ok_inj h
    exact .quiet add urgentActive
  | true =>
    simp only [eq_true urgentActive, ↓reduceIte] at h
    obtain ⟨off, offset, h⟩ := bind_ok_inv h
    cases Library.ok_inj h
    exact .urgent add urgentActive offset

theorem seat_iss_of_run {self r : conn.Conn B E} {iss : U32} (run : SeatIssRun self iss r) :
    user.Conn.seat_iss iR iM eR eM self iss = ok r := by
  unfold user.Conn.seat_iss
  cases run with
  | quiet add urgentActive =>
    simp only [lift, bind_ok, add]
    simp only [eq_false (show ¬ self.incarnation.send_cold.urgent_active = true by rw [urgentActive]; decide), ↓reduceIte]
    rfl
  | urgent add urgentActive offset =>
    simp only [lift, bind_ok, add]
    simp only [eq_true urgentActive, ↓reduceIte]
    simp only [bind_ok, offset]
    rfl

/-- `seat_iss`, stated once: a run answers `r` exactly when `SeatIssRun` says so. -/
theorem seat_iss_effect (self : conn.Conn B E) (iss : U32) (r : conn.Conn B E) :
    user.Conn.seat_iss iR iM eR eM self iss = ok r ↔ SeatIssRun self iss r :=
  ⟨seat_iss_to_run iR iM eR eM, seat_iss_of_run iR iM eR eM⟩

variable {iR iM eR eM} in
theorem seat_iss_seated {self r : conn.Conn B E} {iss : U32} (run : user.Conn.seat_iss iR iM eR eM self iss = ok r) :
    r.incarnation.isn = .Seated := by
  cases seat_iss_to_run iR iM eR eM run <;> rfl

end TcpEffect

import FictionetLayerTcp.Groups.arrive_Conn_sample_own_clock
import Library
import TcpLayer.Effect.Arrive.SampleKarn
import TcpLayer.Effect.Conn.SendingFinAt

/-! # `Conn::sample_own_clock`, the one place proofs read it

The sample this end's own clock gives of an ACK from `una` to `ack`: that of
the segment Karn's algorithm times when the ACK covers it (`timed`); else,
when the ACK passes what was sent by the last measurement, that of a segment
the packet table shows to have gone once (`fresh`, `flight.sent_once`); else
none (`passed`, `resent`). `sample_own_clock_effect` states a run as
`SampleOwnClockRun`; it is the only proof that unfolds
`arrive.Conn.sample_own_clock`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The ACK up to `ack` covers no segment that Karn's algorithm times. -/
def KarnSkips (x : conn.Conn B E) (ack : U64) : Prop :=
  x.incarnation.karn.active = false ∨ ack < x.incarnation.karn.seq

/-- A run of `sample_own_clock`. -/
inductive SampleOwnClockRun (x : conn.Conn B E) (una ack : U64) : U64 → conn.Conn B E → Prop
  /-- The ACK covers the timed segment. -/
  | timed {r : U64} {d : conn.Conn B E} (active : x.incarnation.karn.active = true)
      (reached : x.incarnation.karn.seq ≤ ack)
      (sample : arrive.Conn.sample_karn iR iM eR eM x = ok (r, d)) :
      SampleOwnClockRun x una ack r d
  /-- The ACK covers nothing sent since the last measurement. -/
  | passed (skip : KarnSkips x ack) (old : ack ≤ x.incarnation.karn.measured) :
      SampleOwnClockRun x una ack congestion.NO_RTT x
  /-- The table shows no segment that went once. -/
  | resent (skip : KarnSkips x ack) (new : ¬ ack ≤ x.incarnation.karn.measured)
      (once : flight.Flight.sent_once eR eM x.flight una ack
        (sendingFinAt x.incarnation.send.fin) = ok flight.RESENT) :
      SampleOwnClockRun x una ack congestion.NO_RTT x
  /-- The table shows a segment that went once, at `sentAt`. -/
  | fresh {sentAt r : U64} {d : conn.Conn B E} (skip : KarnSkips x ack)
      (new : ¬ ack ≤ x.incarnation.karn.measured)
      (once : flight.Flight.sent_once eR eM x.flight una ack
        (sendingFinAt x.incarnation.send.fin) = ok sentAt)
      (known : sentAt ≠ flight.RESENT)
      (sample : arrive.Conn.sample_sent iR iM eR eM x sentAt = ok (r, d)) :
      SampleOwnClockRun x una ack r d

/-- The effect lemma of `Conn::sample_own_clock`. -/
theorem sample_own_clock_effect (x d : conn.Conn B E) (una ack r : U64) :
    arrive.Conn.sample_own_clock iR iM eR eM x una ack = ok (r, d) ↔
      SampleOwnClockRun iR iM eR eM x una ack r d := by
  have skips : ¬ (x.incarnation.karn.active && (ack >= x.incarnation.karn.seq)) = true ↔
      KarnSkips x ack := by
    unfold KarnSkips
    rw [Bool.and_eq_true, decide_eq_true_eq, not_and_or, Bool.not_eq_true]
    exact or_congr Iff.rfl Nat.not_le
  unfold arrive.Conn.sample_own_clock
  constructor
  · intro h
    split at h
    · rename_i go
      rw [Bool.and_eq_true, decide_eq_true_eq] at go
      exact .timed go.1 go.2 h
    · rename_i go
      have skip := skips.mp go
      split at h
      · rename_i old
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h)
        exact .passed skip old
      · rename_i new
        rw [sending_fin_at_eq, bind_ok] at h
        obtain ⟨sentAt, once, h⟩ := Library.bind_ok_inv h
        split at h
        · rename_i resent
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h)
          exact .resent skip new (resent ▸ once)
        · rename_i known
          exact .fresh skip new once known h
  · intro run
    cases run with
    | timed active reached sample =>
      rw [ite_eq_left (by rw [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨active, reached⟩)]
      exact sample
    | passed skip old => rw [ite_eq_right (skips.mpr skip), ite_eq_left old]
    | resent skip new once =>
      rw [ite_eq_right (skips.mpr skip), ite_eq_right new, sending_fin_at_eq, bind_ok, once, bind_ok, ite_eq_left rfl]
    | fresh skip new once known sample =>
      rw [ite_eq_right (skips.mpr skip), ite_eq_right new, sending_fin_at_eq, bind_ok, once, bind_ok,
        ite_eq_right known]
      exact sample

/-- What the sample changes: the RTT estimator, the least sample and Karn's record. -/
theorem sample_own_clock_changes (x d : conn.Conn B E) (una ack r : U64)
    (h : arrive.Conn.sample_own_clock iR iM eR eM x una ack = ok (r, d)) :
    ∃ t m k, d = { x with
      incarnation.rtt := t, incarnation.min_rtt_sample := m, incarnation.karn := k } := by
  cases (sample_own_clock_effect iR iM eR eM x d una ack r).mp h with
  | timed _ _ sample => exact sample_karn_changes iR iM eR eM x d r sample
  | passed | resent => exact ⟨_, _, _, rfl⟩
  | fresh _ _ _ _ sample =>
    obtain ⟨t, m, k, rfl⟩ := ((sample_sent_effect iR iM eR eM x d _ r).mp sample).changes
    exact ⟨t, m, _, rfl⟩

end TcpEffect

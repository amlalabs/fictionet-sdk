import FictionetLayerTcp.Groups.congestion_icbrt_loop
import Library
import FictionetLayerTcp.Groups.arrive_Conn_advance_una_cubic
import FictionetLayerTcp.Groups.congestion_cubic_new_ack

/-! # `Conn::advance_una_cubic`, the one place proofs read it

`arrive.Conn.advance_una_cubic self ack acked next` runs CUBIC congestion-control
updates on an advancing ACK:

- Selects `rtt_ms` from `fictionet_core.rtt.Tcp.smoothed_rtt self.incarnation.rtt`
  when `some r` is present, or falls back to `conn.Conn.rto_ms` when `none`.
- Computes `flight` via `congestion.flight ack next` and `unsent` via
  `conn.Conn.unsent`.
- Updates `incarnation.congestion` and `incarnation.cc.cubic` via
  `congestion.cubic_new_ack` with `app_limited := (unsent = 0#u64) &&
  (flight < self.incarnation.congestion.cwnd)`.

`advance_una_cubic_effect` states a run as `AdvanceUnaCubicRun`. This is the
only file that unfolds `arrive.Conn.advance_una_cubic`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `arrive.Conn.advance_una_cubic` produces. -/
inductive AdvanceUnaCubicRun (self : conn.Conn B E) (ack acked next : U64) :
    conn.Conn B E → Prop
  /-- No smoothed RTT estimate: falls back to `conn.Conn.rto_ms` for `rtt_ms`. -/
  | rto {rtt_ms flight unsent : U64} {c : congestion.Congestion} {cb : congestion.Cubic}
      (smoothed_none : fictionet_core.rtt.Tcp.smoothed_rtt self.incarnation.rtt = ok none)
      (rto_ok : conn.Conn.rto_ms iR iM eR eM self = ok rtt_ms)
      (flight_ok : congestion.flight ack next = ok flight)
      (unsent_ok : conn.Conn.unsent iR iM eR eM self = ok unsent)
      (cubic_ok : congestion.cubic_new_ack self.incarnation.congestion
        self.incarnation.cc.cubic acked ack rtt_ms self.now
        ((unsent = 0#u64) && (flight < self.incarnation.congestion.cwnd)) = ok (c, cb)) :
      AdvanceUnaCubicRun self ack acked next
        { self with
          incarnation := { self.incarnation with congestion := c, cc := { cubic := cb } } }
  /-- Smoothed RTT estimate present: passes `rtt_ms` directly to `congestion.cubic_new_ack`. -/
  | smoothed {rtt_ms flight unsent : U64} {c : congestion.Congestion} {cb : congestion.Cubic}
      (smoothed_some : fictionet_core.rtt.Tcp.smoothed_rtt self.incarnation.rtt = ok (some rtt_ms))
      (flight_ok : congestion.flight ack next = ok flight)
      (unsent_ok : conn.Conn.unsent iR iM eR eM self = ok unsent)
      (cubic_ok : congestion.cubic_new_ack self.incarnation.congestion
        self.incarnation.cc.cubic acked ack rtt_ms self.now
        ((unsent = 0#u64) && (flight < self.incarnation.congestion.cwnd)) = ok (c, cb)) :
      AdvanceUnaCubicRun self ack acked next
        { self with
          incarnation := { self.incarnation with congestion := c, cc := { cubic := cb } } }

/-- Forward direction of `advance_una_cubic_effect`. -/
theorem advance_una_cubic_to_run {self out : conn.Conn B E} {ack acked next : U64}
    (h : arrive.Conn.advance_una_cubic iR iM eR eM self ack acked next = ok out) :
    AdvanceUnaCubicRun iR iM eR eM self ack acked next out := by
  unfold arrive.Conn.advance_una_cubic at h
  obtain ⟨o, ho, h⟩ := Library.bind_ok_inv h
  cases o with
  | none =>
    dsimp only at h
    obtain ⟨rtt_ms, hrto, h⟩ := Library.bind_ok_inv h
    obtain ⟨flight, hflight, h⟩ := Library.bind_ok_inv h
    obtain ⟨unsent, hunsent, h⟩ := Library.bind_ok_inv h
    obtain ⟨c, cb, hcubic, h⟩ := Library.bind_pair_ok_inv h
    cases Library.ok_inj h
    exact .rto ho hrto hflight hunsent hcubic
  | some rtt_ms =>
    simp only [bind_ok] at h
    obtain ⟨flight, hflight, h⟩ := Library.bind_ok_inv h
    obtain ⟨unsent, hunsent, h⟩ := Library.bind_ok_inv h
    obtain ⟨c, cb, hcubic, h⟩ := Library.bind_pair_ok_inv h
    cases Library.ok_inj h
    exact .smoothed ho hflight hunsent hcubic

/-- Backward direction of `advance_una_cubic_effect`. -/
theorem advance_una_cubic_of_run {self out : conn.Conn B E} {ack acked next : U64}
    (run : AdvanceUnaCubicRun iR iM eR eM self ack acked next out) :
    arrive.Conn.advance_una_cubic iR iM eR eM self ack acked next = ok out := by
  unfold arrive.Conn.advance_una_cubic
  match run with
  | .rto (smoothed_none := hsm) (rto_ok := hrto) (flight_ok := hflight)
      (unsent_ok := hunsent) (cubic_ok := hcubic) =>
    simp only [hsm, bind_ok, hrto, hflight, hunsent, hcubic, uncurry_apply_pair]
  | .smoothed (smoothed_some := hsm) (flight_ok := hflight)
      (unsent_ok := hunsent) (cubic_ok := hcubic) =>
    simp only [hsm, bind_ok, hflight, hunsent, hcubic, uncurry_apply_pair]

/-- `arrive.Conn.advance_una_cubic` succeeds with `out` iff `AdvanceUnaCubicRun` holds. -/
theorem advance_una_cubic_effect (self : conn.Conn B E) (ack acked next : U64)
    (out : conn.Conn B E) :
    arrive.Conn.advance_una_cubic iR iM eR eM self ack acked next = ok out ↔
      AdvanceUnaCubicRun iR iM eR eM self ack acked next out :=
  ⟨advance_una_cubic_to_run iR iM eR eM, advance_una_cubic_of_run iR iM eR eM⟩

/-- Every run of `arrive.Conn.advance_una_cubic` produces the same connection. -/
theorem AdvanceUnaCubicRun.det {self out1 out2 : conn.Conn B E} {ack acked next : U64}
    (h1 : AdvanceUnaCubicRun iR iM eR eM self ack acked next out1)
    (h2 : AdvanceUnaCubicRun iR iM eR eM self ack acked next out2) :
    out1 = out2 :=
  Library.ok_inj ((advance_una_cubic_of_run iR iM eR eM h1).symm.trans
    (advance_una_cubic_of_run iR iM eR eM h2))

/-- A run of `arrive.Conn.advance_una_cubic` changes only
`incarnation.congestion` and `incarnation.cc`. -/
theorem AdvanceUnaCubicRun.frame {self out : conn.Conn B E} {ack acked next : U64}
    (run : AdvanceUnaCubicRun iR iM eR eM self ack acked next out) :
    out =
      { self with
        incarnation :=
          { self.incarnation with
            congestion := out.incarnation.congestion,
            cc := out.incarnation.cc } } := by
  cases run <;> rfl

/-- When no smoothed RTT estimate is recorded, `arrive.Conn.advance_una_cubic`
falls back to `conn.Conn.rto_ms` for `rtt_ms` and updates `congestion` and
`cc.cubic`. -/
theorem advance_una_cubic_rto_eq {self : conn.Conn B E}
    {ack acked next rtt_ms flight unsent : U64}
    {c : congestion.Congestion} {cb : congestion.Cubic}
    (smoothed_none : fictionet_core.rtt.Tcp.smoothed_rtt self.incarnation.rtt = ok none)
    (rto_ok : conn.Conn.rto_ms iR iM eR eM self = ok rtt_ms)
    (flight_ok : congestion.flight ack next = ok flight)
    (unsent_ok : conn.Conn.unsent iR iM eR eM self = ok unsent)
    (cubic_ok : congestion.cubic_new_ack self.incarnation.congestion
      self.incarnation.cc.cubic acked ack rtt_ms self.now
      ((unsent = 0#u64) && (flight < self.incarnation.congestion.cwnd)) = ok (c, cb)) :
    arrive.Conn.advance_una_cubic iR iM eR eM self ack acked next =
      ok { self with
        incarnation := { self.incarnation with congestion := c, cc := { cubic := cb } } } :=
  advance_una_cubic_of_run iR iM eR eM (.rto smoothed_none rto_ok flight_ok unsent_ok cubic_ok)

/-- When a smoothed RTT estimate `rtt_ms` is recorded,
`arrive.Conn.advance_una_cubic` passes `rtt_ms` directly to
`congestion.cubic_new_ack` and updates `congestion` and `cc.cubic`. -/
theorem advance_una_cubic_smoothed_eq {self : conn.Conn B E}
    {ack acked next rtt_ms flight unsent : U64}
    {c : congestion.Congestion} {cb : congestion.Cubic}
    (smoothed_some : fictionet_core.rtt.Tcp.smoothed_rtt self.incarnation.rtt = ok (some rtt_ms))
    (flight_ok : congestion.flight ack next = ok flight)
    (unsent_ok : conn.Conn.unsent iR iM eR eM self = ok unsent)
    (cubic_ok : congestion.cubic_new_ack self.incarnation.congestion
      self.incarnation.cc.cubic acked ack rtt_ms self.now
      ((unsent = 0#u64) && (flight < self.incarnation.congestion.cwnd)) = ok (c, cb)) :
    arrive.Conn.advance_una_cubic iR iM eR eM self ack acked next =
      ok { self with
        incarnation := { self.incarnation with congestion := c, cc := { cubic := cb } } } :=
  advance_una_cubic_of_run iR iM eR eM (.smoothed smoothed_some flight_ok unsent_ok cubic_ok)

end TcpEffect

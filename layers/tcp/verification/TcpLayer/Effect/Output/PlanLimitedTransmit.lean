import FictionetLayerTcp.Groups.output_Conn_plan_limited_transmit
import Library

/-! # `Conn::plan_limited_transmit`, the one place proofs read it

`plan_limited_transmit` plans one limited-transmit data segment when
`limited_credit > 0`, no ECN timer hold is active, `send.next = send.max`, and
`flight = seq.sub0 send.max send.una ≥ cwnd`:
- It sizes `text` as `min (min unsent data_mss_cold) ts_byte_room` and
  `room` as `seq.sub0 (min send.window (cwnd.saturating_add (2 * mss))) flight`.
- If either guard fails or `text = 0` or `text > room`, it answers `none`.
- Otherwise it emits `some { seq := send.next, text := text, flags := ACK | PSH }`.

`plan_limited_transmit_effect` states all three outcomes as
`PlanLimitedTransmitRun`. This is the only file that unfolds
`output.Conn.plan_limited_transmit`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Guard for whether `plan_limited_transmit` skips early: no credit, ECN
timer hold, pending retransmission (`next ≠ max`), or `flight < cwnd`. -/
def planLimitedTransmitSkipped (self : conn.Conn B E) (flight : U64) : Bool :=
  (((decide (self.incarnation.send_cold.limited_credit = 0#u8) ||
    self.incarnation.ecn.timer_hold) ||
    (self.incarnation.send.next != self.incarnation.send.max)) ||
    decide (flight < self.incarnation.congestion.cwnd))

/-- Guard for whether `plan_limited_transmit` suppresses the candidate
segment: zero text or text exceeding the remaining `cwnd + 2 * mss` room. -/
def planLimitedTransmitBlocked (text room : U64) : Bool :=
  decide (text = 0#u64) || decide (text > room)

/-- What a run of `plan_limited_transmit` answers. -/
inductive PlanLimitedTransmitRun (self : conn.Conn B E) (unsent : U64) :
    Option output.Plan → Prop
  /-- No credit, ECN timer hold, un-maxed `send.next`, or `flight < cwnd`: return `none`. -/
  | skipped {flight : U64}
      (flight_ok : seq.sub0 self.incarnation.send.max self.incarnation.send.una = ok flight)
      (skip : planLimitedTransmitSkipped self flight = true) :
      PlanLimitedTransmitRun self unsent none
  /-- Eligible, but zero text or text exceeds remaining `cwnd + 2 * mss` room: return `none`. -/
  | blocked {flight mss umin tsRoom text twoMss limit room : U64}
      (flight_ok : seq.sub0 self.incarnation.send.max self.incarnation.send.una = ok flight)
      (no_skip : planLimitedTransmitSkipped self flight = false)
      (mss_ok : output.Conn.data_mss_cold iR iM eR eM self = ok mss)
      (umin_ok : seq.min64 unsent mss = ok umin)
      (ts_ok : output.Conn.ts_byte_room iR iM eR eM self = ok tsRoom)
      (text_ok : seq.min64 umin tsRoom = ok text)
      (two_mss_ok : 2#u64 * self.incarnation.congestion.mss = ok twoMss)
      (limit_ok : seq.min64 self.incarnation.send.window
        (core.num.U64.saturating_add self.incarnation.congestion.cwnd twoMss) = ok limit)
      (room_ok : seq.sub0 limit flight = ok room)
      (blocked : planLimitedTransmitBlocked text room = true) :
      PlanLimitedTransmitRun self unsent none
  /-- Eligible with positive text fitting within remaining room: emit `ACK | PSH` at `send.next`. -/
  | planned {flight mss umin tsRoom text twoMss limit room : U64}
      (flight_ok : seq.sub0 self.incarnation.send.max self.incarnation.send.una = ok flight)
      (no_skip : planLimitedTransmitSkipped self flight = false)
      (mss_ok : output.Conn.data_mss_cold iR iM eR eM self = ok mss)
      (umin_ok : seq.min64 unsent mss = ok umin)
      (ts_ok : output.Conn.ts_byte_room iR iM eR eM self = ok tsRoom)
      (text_ok : seq.min64 umin tsRoom = ok text)
      (two_mss_ok : 2#u64 * self.incarnation.congestion.mss = ok twoMss)
      (limit_ok : seq.min64 self.incarnation.send.window
        (core.num.U64.saturating_add self.incarnation.congestion.cwnd twoMss) = ok limit)
      (room_ok : seq.sub0 limit flight = ok room)
      (not_blocked : planLimitedTransmitBlocked text room = false) :
      PlanLimitedTransmitRun self unsent (some
        { seq := self.incarnation.send.next, text := text, flags := arrive.ACK ||| arrive.PSH })

/-- `PlanLimitedTransmitRun` is deterministic. -/
theorem PlanLimitedTransmitRun.det {self : conn.Conn B E} {unsent : U64}
    {r1 r2 : Option output.Plan}
    (h1 : PlanLimitedTransmitRun iR iM eR eM self unsent r1)
    (h2 : PlanLimitedTransmitRun iR iM eR eM self unsent r2) : r1 = r2 := by
  match h1, h2 with
  | .skipped .., .skipped .. => rfl
  | .skipped .., .blocked .. => rfl
  | .blocked .., .skipped .. => rfl
  | .blocked .., .blocked .. => rfl
  | .skipped (flight_ok := hf1) (skip := hs),
    .planned (flight_ok := hf2) (no_skip := hns) ..
  | .planned (flight_ok := hf2) (no_skip := hns) ..,
    .skipped (flight_ok := hf1) (skip := hs) =>
    rw [hf1, Result.ok.injEq] at hf2; subst hf2
    rw [hs] at hns; cases hns
  | .blocked (flight_ok := hf1) (mss_ok := hm1) (umin_ok := hu1)
      (ts_ok := hts1) (text_ok := ht1) (two_mss_ok := h2m1)
      (limit_ok := hl1) (room_ok := hr1) (blocked := hb) ..,
    .planned (flight_ok := hf2) (mss_ok := hm2) (umin_ok := hu2)
      (ts_ok := hts2) (text_ok := ht2) (two_mss_ok := h2m2)
      (limit_ok := hl2) (room_ok := hr2) (not_blocked := hnb) ..
  | .planned (flight_ok := hf2) (mss_ok := hm2) (umin_ok := hu2)
      (ts_ok := hts2) (text_ok := ht2) (two_mss_ok := h2m2)
      (limit_ok := hl2) (room_ok := hr2) (not_blocked := hnb) ..,
    .blocked (flight_ok := hf1) (mss_ok := hm1) (umin_ok := hu1)
      (ts_ok := hts1) (text_ok := ht1) (two_mss_ok := h2m1)
      (limit_ok := hl1) (room_ok := hr1) (blocked := hb) .. =>
    rw [hf1, Result.ok.injEq] at hf2; subst hf2
    rw [hm1, Result.ok.injEq] at hm2; subst hm2
    rw [hu1, Result.ok.injEq] at hu2; subst hu2
    rw [hts1, Result.ok.injEq] at hts2; subst hts2
    rw [ht1, Result.ok.injEq] at ht2; subst ht2
    rw [h2m1, Result.ok.injEq] at h2m2; subst h2m2
    rw [hl1, Result.ok.injEq] at hl2; subst hl2
    rw [hr1, Result.ok.injEq] at hr2; subst hr2
    rw [hb] at hnb; cases hnb
  | .planned (flight_ok := hf1) (mss_ok := hm1) (umin_ok := hu1)
      (ts_ok := hts1) (text_ok := ht1) ..,
    .planned (flight_ok := hf2) (mss_ok := hm2) (umin_ok := hu2)
      (ts_ok := hts2) (text_ok := ht2) .. =>
    rw [hf1, Result.ok.injEq] at hf2; subst hf2
    rw [hm1, Result.ok.injEq] at hm2; subst hm2
    rw [hu1, Result.ok.injEq] at hu2; subst hu2
    rw [hts1, Result.ok.injEq] at hts2; subst hts2
    rw [ht1, Result.ok.injEq] at ht2; subst ht2
    rfl

theorem plan_limited_transmit_to_run {self : conn.Conn B E} {unsent : U64}
    {out : Option output.Plan}
    (h : output.Conn.plan_limited_transmit iR iM eR eM self unsent = ok out) :
    PlanLimitedTransmitRun iR iM eR eM self unsent out := by
  unfold output.Conn.plan_limited_transmit at h
  obtain ⟨flight, hflight, h1⟩ := Library.bind_ok_inv h
  cases hskip : planLimitedTransmitSkipped self flight with
  | true =>
    have hskip' : (((decide (self.incarnation.send_cold.limited_credit = 0#u8) ||
        self.incarnation.ecn.timer_hold) ||
        (self.incarnation.send.next != self.incarnation.send.max)) ||
        decide (flight < self.incarnation.congestion.cwnd)) = true := hskip
    simp only [hskip', ↓reduceIte, Result.ok.injEq] at h1
    subst h1
    exact .skipped hflight hskip
  | false =>
    have hskip' : (((decide (self.incarnation.send_cold.limited_credit = 0#u8) ||
        self.incarnation.ecn.timer_hold) ||
        (self.incarnation.send.next != self.incarnation.send.max)) ||
        decide (flight < self.incarnation.congestion.cwnd)) = false := hskip
    simp only [hskip', Bool.false_eq_true, ↓reduceIte] at h1
    obtain ⟨mss, hmss, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨umin, humin, h3⟩ := Library.bind_ok_inv h2
    obtain ⟨tsRoom, hts, h4⟩ := Library.bind_ok_inv h3
    obtain ⟨text, htext, h5⟩ := Library.bind_ok_inv h4
    obtain ⟨twoMss, h2m, h6⟩ := Library.bind_ok_inv h5
    simp only [lift, bind_ok] at h6
    obtain ⟨limit, hlimit, h7⟩ := Library.bind_ok_inv h6
    obtain ⟨room, hroom, h8⟩ := Library.bind_ok_inv h7
    cases hblk : planLimitedTransmitBlocked text room with
    | true =>
      have hblk' : (decide (text = 0#u64) || decide (text > room)) = true := hblk
      simp only [hblk', ↓reduceIte, Result.ok.injEq] at h8
      subst h8
      exact .blocked hflight hskip hmss humin hts htext h2m hlimit hroom hblk
    | false =>
      have hblk' : (decide (text = 0#u64) || decide (text > room)) = false := hblk
      simp only [hblk', Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h8
      subst h8
      exact .planned hflight hskip hmss humin hts htext h2m hlimit hroom hblk

theorem plan_limited_transmit_of_run {self : conn.Conn B E} {unsent : U64}
    {out : Option output.Plan}
    (run : PlanLimitedTransmitRun iR iM eR eM self unsent out) :
    output.Conn.plan_limited_transmit iR iM eR eM self unsent = ok out := by
  unfold output.Conn.plan_limited_transmit
  match run with
  | .skipped (flight := flight) (flight_ok := hflight) (skip := hskip) =>
    rw [hflight, bind_ok]
    have hskip' : (((decide (self.incarnation.send_cold.limited_credit = 0#u8) ||
        self.incarnation.ecn.timer_hold) ||
        (self.incarnation.send.next != self.incarnation.send.max)) ||
        decide (flight < self.incarnation.congestion.cwnd)) = true := hskip
    simp only [hskip', ↓reduceIte]
  | .blocked (flight := flight) (text := text) (room := room)
      (flight_ok := hflight) (no_skip := hnskip) (mss_ok := hmss) (umin_ok := humin)
      (ts_ok := hts) (text_ok := htext) (two_mss_ok := h2m) (limit_ok := hlimit)
      (room_ok := hroom) (blocked := hblk) =>
    rw [hflight, bind_ok]
    have hskip' : (((decide (self.incarnation.send_cold.limited_credit = 0#u8) ||
        self.incarnation.ecn.timer_hold) ||
        (self.incarnation.send.next != self.incarnation.send.max)) ||
        decide (flight < self.incarnation.congestion.cwnd)) = false := hnskip
    simp only [hskip', Bool.false_eq_true, ↓reduceIte]
    rw [hmss, bind_ok, humin, bind_ok, hts, bind_ok, htext, bind_ok, h2m, bind_ok]
    simp only [lift, bind_ok]
    rw [hlimit, bind_ok, hroom, bind_ok]
    have hblk' : (decide (text = 0#u64) || decide (text > room)) = true := hblk
    simp only [hblk', ↓reduceIte]
  | .planned (flight := flight) (text := text) (room := room)
      (flight_ok := hflight) (no_skip := hnskip) (mss_ok := hmss) (umin_ok := humin)
      (ts_ok := hts) (text_ok := htext) (two_mss_ok := h2m) (limit_ok := hlimit)
      (room_ok := hroom) (not_blocked := hnblk) =>
    rw [hflight, bind_ok]
    have hskip' : (((decide (self.incarnation.send_cold.limited_credit = 0#u8) ||
        self.incarnation.ecn.timer_hold) ||
        (self.incarnation.send.next != self.incarnation.send.max)) ||
        decide (flight < self.incarnation.congestion.cwnd)) = false := hnskip
    simp only [hskip', Bool.false_eq_true, ↓reduceIte]
    rw [hmss, bind_ok, humin, bind_ok, hts, bind_ok, htext, bind_ok, h2m, bind_ok]
    simp only [lift, bind_ok]
    rw [hlimit, bind_ok, hroom, bind_ok]
    have hnblk' : (decide (text = 0#u64) || decide (text > room)) = false := hnblk
    simp only [hnblk', Bool.false_eq_true, ↓reduceIte]

/-- The effect lemma of `plan_limited_transmit`, the only proof that unfolds it. -/
theorem plan_limited_transmit_effect (self : conn.Conn B E) (unsent : U64)
    (out : Option output.Plan) :
    output.Conn.plan_limited_transmit iR iM eR eM self unsent = ok out ↔
      PlanLimitedTransmitRun iR iM eR eM self unsent out :=
  ⟨plan_limited_transmit_to_run iR iM eR eM, plan_limited_transmit_of_run iR iM eR eM⟩

end TcpEffect

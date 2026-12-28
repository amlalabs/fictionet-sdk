import FictionetLayerTcp.Groups.output_Conn_plan_limited_transmit
import Library

/-! # `Conn::plan_limited_transmit`, the one place proofs read it

`plan_limited_transmit` plans one limited-transmit data segment when
`limited_credit > 0`, no ECN timer hold is active, `send.next = send.max`, and
either the outstanding octets reached `cwnd` or `initial_segments_sent` holds, and
`limited_transmit_room` finds room:
- It sizes `text` as `min (min unsent data_mss_cold) ts_byte_room` and
  `room` as `seq.sub0 (min send.window (cwnd.saturating_add (2 * mss))) outOctets`.
- It applies the sender's short-segment rule within that room.
- It answers `none` if no credit remains, a guard fails, or no positive text fits.
- Otherwise it emits `some { seq := send.next, text := text, flags := if text >= unsent then ACK | PSH else ACK }`.

`plan_limited_transmit_effect` states all four outcomes as
`PlanLimitedTransmitRun`. This is the only file that unfolds
`output.Conn.plan_limited_transmit`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Guard for whether `plan_limited_transmit` skips early after seeing nonzero
credit: ECN timer hold, pending retransmission (`next ≠ max`), or outstanding
octets below `cwnd` while the initial window count is not yet full, or no room
in the pipe. -/
def planLimitedTransmitSkipped (self : conn.Conn B E) (outOctets : U64) (counted pipeRoom : Bool) : Bool :=
  (self.incarnation.ecn.timer_hold ||
    (self.incarnation.send.next != self.incarnation.send.max)) ||
    (decide (outOctets < self.incarnation.congestion.cwnd) && !counted) || !pipeRoom

/-- Guard for whether `plan_limited_transmit` suppresses the candidate
segment: zero text or text exceeding the remaining `cwnd + 2 * mss` room. -/
def planLimitedTransmitBlocked (text room : U64) : Bool :=
  decide (text = 0#u64) || decide (text > room)

/-- A short segment needs Nagle to permit it and either an emptying send
or at least half of the largest advertised window. -/
def planLimitedTransmitShortBlocked (self : conn.Conn B E)
    (unsent mss room queued : U64) (outOctets : U64) : Bool :=
  decide (queued < mss) &&
    !(((match self.settings.nagle with | .Off => true | .On => false) ||
        decide (outOctets = 0#u64)) &&
      (decide (unsent <= room) ||
        decide (core.num.U64.saturating_add queued queued >= self.incarnation.send.max_window)))

/-- What a run of `plan_limited_transmit` answers. -/
inductive PlanLimitedTransmitRun (self : conn.Conn B E) (unsent : U64) :
    Option output.Plan → Prop
  /-- No limited-transmit credit remains: return `none` immediately. -/
  | no_credit
      (no_credit : self.incarnation.send_cold.limited_credit = 0#u8) :
      PlanLimitedTransmitRun self unsent none
  /-- ECN timer hold, un-maxed `send.next`, or below `cwnd` without the initial count full, or no room in the pipe. -/
  | skipped {outOctets : U64} {counted pipeRoom : Bool}
      (credit : self.incarnation.send_cold.limited_credit ≠ 0#u8)
      (flight_ok : seq.sub0 self.incarnation.send.max self.incarnation.send.una = ok outOctets)
      (counted_ok : output.Conn.initial_segments_sent iR iM eR eM self = ok counted)
      (pipe_ok : output.Conn.limited_transmit_room iR iM eR eM self = ok pipeRoom)
      (skip : planLimitedTransmitSkipped self outOctets counted pipeRoom = true) :
      PlanLimitedTransmitRun self unsent none
  /-- Eligible for limited transmit, but the candidate fails a sender guard. -/
  | blocked {outOctets mss umin tsRoom text twoMss limit room queued : U64} {counted pipeRoom : Bool}
      (credit : self.incarnation.send_cold.limited_credit ≠ 0#u8)
      (flight_ok : seq.sub0 self.incarnation.send.max self.incarnation.send.una = ok outOctets)
      (counted_ok : output.Conn.initial_segments_sent iR iM eR eM self = ok counted)
      (pipe_ok : output.Conn.limited_transmit_room iR iM eR eM self = ok pipeRoom)
      (no_skip : planLimitedTransmitSkipped self outOctets counted pipeRoom = false)
      (mss_ok : output.Conn.data_mss_cold iR iM eR eM self = ok mss)
      (umin_ok : seq.min64 unsent mss = ok umin)
      (ts_ok : output.Conn.ts_byte_room iR iM eR eM self = ok tsRoom)
      (text_ok : seq.min64 umin tsRoom = ok text)
      (two_mss_ok : 2#u64 * self.incarnation.congestion.mss = ok twoMss)
      (limit_ok : seq.min64 self.incarnation.send.window
        (core.num.U64.saturating_add self.incarnation.congestion.cwnd twoMss) = ok limit)
      (room_ok : seq.sub0 limit outOctets = ok room)
      (queued_ok : seq.min64 unsent room = ok queued)
      (blocked : (planLimitedTransmitBlocked text room ||
        planLimitedTransmitShortBlocked self unsent mss room queued outOctets) = true) :
      PlanLimitedTransmitRun self unsent none
  /-- Eligible with positive text fitting within remaining room: push only when taking all unsent text. -/
  | planned {outOctets mss umin tsRoom text twoMss limit room queued : U64} {counted pipeRoom : Bool}
      (credit : self.incarnation.send_cold.limited_credit ≠ 0#u8)
      (flight_ok : seq.sub0 self.incarnation.send.max self.incarnation.send.una = ok outOctets)
      (counted_ok : output.Conn.initial_segments_sent iR iM eR eM self = ok counted)
      (pipe_ok : output.Conn.limited_transmit_room iR iM eR eM self = ok pipeRoom)
      (no_skip : planLimitedTransmitSkipped self outOctets counted pipeRoom = false)
      (mss_ok : output.Conn.data_mss_cold iR iM eR eM self = ok mss)
      (umin_ok : seq.min64 unsent mss = ok umin)
      (ts_ok : output.Conn.ts_byte_room iR iM eR eM self = ok tsRoom)
      (text_ok : seq.min64 umin tsRoom = ok text)
      (two_mss_ok : 2#u64 * self.incarnation.congestion.mss = ok twoMss)
      (limit_ok : seq.min64 self.incarnation.send.window
        (core.num.U64.saturating_add self.incarnation.congestion.cwnd twoMss) = ok limit)
      (room_ok : seq.sub0 limit outOctets = ok room)
      (queued_ok : seq.min64 unsent room = ok queued)
      (not_blocked : planLimitedTransmitBlocked text room = false)
      (not_short_blocked : planLimitedTransmitShortBlocked self unsent mss room queued outOctets = false) :
      PlanLimitedTransmitRun self unsent (some
        { seq := self.incarnation.send.next, text := text,
          flags := if text >= unsent then arrive.ACK ||| arrive.PSH else arrive.ACK })

private theorem plan_limited_transmit_eq (self : conn.Conn B E) (unsent : U64) :
    output.Conn.plan_limited_transmit iR iM eR eM self unsent =
      (if self.incarnation.send_cold.limited_credit = 0#u8 then ok none
       else do
        let outOctets ← seq.sub0 self.incarnation.send.max self.incarnation.send.una
        let counted ← output.Conn.initial_segments_sent iR iM eR eM self
        let pipeRoom ← output.Conn.limited_transmit_room iR iM eR eM self
        if planLimitedTransmitSkipped self outOctets counted pipeRoom then ok none
        else do
          let mss ← output.Conn.data_mss_cold iR iM eR eM self
          let twoMss ← 2#u64 * self.incarnation.congestion.mss
          let limit ← seq.min64 self.incarnation.send.window
            (core.num.U64.saturating_add self.incarnation.congestion.cwnd twoMss)
          let room ← seq.sub0 limit outOctets
          let queued ← seq.min64 unsent room
          let available ← seq.min64 unsent mss
          let tsRoom ← output.Conn.ts_byte_room iR iM eR eM self
          let text ← seq.min64 available tsRoom
          if planLimitedTransmitBlocked text room ||
              planLimitedTransmitShortBlocked self unsent mss room queued outOctets then ok none
          else ok (some
            ({ seq := self.incarnation.send.next, text := text,
               flags := if text >= unsent then arrive.ACK ||| arrive.PSH else arrive.ACK } : output.Plan))) := by
  have hself : { self with settings := { self.settings with nagle := self.settings.nagle } } = self := by
    cases self
    rfl
  unfold output.Conn.plan_limited_transmit planLimitedTransmitSkipped
    planLimitedTransmitBlocked planLimitedTransmitShortBlocked
  cases hn : self.settings.nagle <;>
    have hframe := hself <;>
    rw [hn] at hframe <;>
    simp only [lift, bind_ok, decide_not, Bool.decide_eq_true, uncurry_apply_pair, hframe] <;>
    (split <;> try rfl
     congr 1; funext _; congr 1; funext _; congr 1; funext _; split <;> try rfl
     congr 1; funext _; congr 1; funext _; congr 1; funext _; congr 1; funext _
     congr 1; funext _; congr 1; funext _; congr 1; funext _; congr 1; funext _
     split <;> try rfl
     split <;> rfl)

theorem plan_limited_transmit_to_run {self : conn.Conn B E} {unsent : U64}
    {out : Option output.Plan}
    (h : output.Conn.plan_limited_transmit iR iM eR eM self unsent = ok out) :
    PlanLimitedTransmitRun iR iM eR eM self unsent out := by
  rw [plan_limited_transmit_eq] at h
  by_cases hcred : self.incarnation.send_cold.limited_credit = 0#u8
  · simp only [hcred, ↓reduceIte, Result.ok.injEq] at h
    subst out
    exact .no_credit hcred
  · simp only [hcred, ↓reduceIte] at h
    obtain ⟨outOctets, hflight, h⟩ := Library.bind_ok_inv h
    obtain ⟨counted, hcnt, h⟩ := Library.bind_ok_inv h
    obtain ⟨pipeRoom, hpipe, h⟩ := Library.bind_ok_inv h
    cases hskip : planLimitedTransmitSkipped self outOctets counted pipeRoom with
    | true =>
      simp only [hskip, ↓reduceIte, Result.ok.injEq] at h
      subst out
      exact .skipped hcred hflight hcnt hpipe hskip
    | false =>
      simp only [hskip, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨mss, hmss, h⟩ := Library.bind_ok_inv h
      obtain ⟨twoMss, h2m, h⟩ := Library.bind_ok_inv h
      obtain ⟨limit, hlimit, h⟩ := Library.bind_ok_inv h
      obtain ⟨room, hroom, h⟩ := Library.bind_ok_inv h
      obtain ⟨queued, hqueued, h⟩ := Library.bind_ok_inv h
      obtain ⟨umin, humin, h⟩ := Library.bind_ok_inv h
      obtain ⟨tsRoom, hts, h⟩ := Library.bind_ok_inv h
      obtain ⟨text, htext, h⟩ := Library.bind_ok_inv h
      cases hblk : (planLimitedTransmitBlocked text room ||
        planLimitedTransmitShortBlocked self unsent mss room queued outOctets) with
      | true =>
        simp only [hblk, ↓reduceIte, Result.ok.injEq] at h
        subst out
        exact .blocked hcred hflight hcnt hpipe hskip hmss humin hts htext h2m hlimit hroom hqueued hblk
      | false =>
        simp only [hblk, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h
        subst out
        obtain ⟨hsize, hshort⟩ := Bool.or_eq_false_iff.mp hblk
        exact .planned hcred hflight hcnt hpipe hskip hmss humin hts htext h2m hlimit hroom hqueued hsize hshort

theorem plan_limited_transmit_of_run {self : conn.Conn B E} {unsent : U64}
    {out : Option output.Plan}
    (run : PlanLimitedTransmitRun iR iM eR eM self unsent out) :
    output.Conn.plan_limited_transmit iR iM eR eM self unsent = ok out := by
  rw [plan_limited_transmit_eq]
  match run with
  | .no_credit hcred =>
    simp only [hcred, ↓reduceIte]
  | .skipped hcred hflight hcnt hpipe hskip =>
    simp only [hcred, ↓reduceIte, hflight, hcnt, hpipe, bind_ok, hskip]
  | .blocked hcred hflight hcnt hpipe hskip hmss humin hts htext h2m hlimit hroom hqueued hblk =>
    simp only [hcred, ↓reduceIte, hflight, hcnt, hpipe, bind_ok, hskip, Bool.false_eq_true, hmss,
      h2m, hlimit, hroom, hqueued, humin, hts, htext, hblk]
  | .planned hcred hflight hcnt hpipe hskip hmss humin hts htext h2m hlimit hroom hqueued hblk hshort =>
    simp only [hcred, ↓reduceIte, hflight, hcnt, hpipe, bind_ok, hskip, Bool.false_eq_true, hmss,
      h2m, hlimit, hroom, hqueued, humin, hts, htext, hblk, hshort, Bool.false_or]

theorem PlanLimitedTransmitRun.det {self : conn.Conn B E} {unsent : U64}
    {r1 r2 : Option output.Plan}
    (h1 : PlanLimitedTransmitRun iR iM eR eM self unsent r1)
    (h2 : PlanLimitedTransmitRun iR iM eR eM self unsent r2) : r1 = r2 := by
  exact Result.ok_injective ((plan_limited_transmit_of_run iR iM eR eM h1).symm.trans
    (plan_limited_transmit_of_run iR iM eR eM h2))

/-- The effect lemma of `plan_limited_transmit`, the only proof that unfolds it. -/
theorem plan_limited_transmit_effect (self : conn.Conn B E) (unsent : U64)
    (out : Option output.Plan) :
    output.Conn.plan_limited_transmit iR iM eR eM self unsent = ok out ↔
      PlanLimitedTransmitRun iR iM eR eM self unsent out :=
  ⟨plan_limited_transmit_to_run iR iM eR eM, plan_limited_transmit_of_run iR iM eR eM⟩

end TcpEffect

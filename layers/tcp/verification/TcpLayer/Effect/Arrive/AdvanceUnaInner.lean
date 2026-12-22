import FictionetLayerTcp.Groups.congestion_icbrt_loop
import Library
import FictionetLayerTcp.Groups.arrive_Conn_advance_una_cold
import FictionetLayerTcp.Groups.arrive_Conn_advance_una_inner

/-! # `Conn::advance_una_inner`, the one place proofs read it

`arrive.Conn.advance_una_inner self ack stamps eceBlock` advances `SND.UNA` to
`ack` and updates the send buffer, RTT/congestion state, and timers:

1. Computes payload acknowledged past `max(SND.UNA, SND.ISS + 1)` up to
   `min(ack, finAt)`, where `finAt` is the sequence number of a sent FIN or
   `seq.FAR` (`advanceUnaFinAt`), and clears or consumes `send_buffer`
   (`AdvanceUnaBuffer`).
2. Updates `send.una := ack` and `send.next := max(send.next, ack)`
   (`advanceUnaBase`) and runs `left_handshake_edge` when prior
   `SND.UNA ≤ SND.ISS + 1` (`AdvanceUnaHandshake`).
3. If `COLD_RX`, `COLD_LIMITED`, or `eceBlock` is set, delegates to
   `advance_una_cold`; otherwise samples RTT via `sample_from_ack` and runs
   `recovery_ack` in `Fast` recovery or `congestion.open_ack` otherwise
   (`AdvanceUnaCongestion`).
4. Updates retransmission and idle state:
   - `all_acked` (`SND.MAX ≤ ack`): clears `probe_since` to `seq.FAR` and
     zeros `largest_flight_segment`, then disarms retransmission at `seq.FAR`
     unless `COLD_RX` and `ecn.timer_hold` hold an equal or later deadline
     (`AdvanceUnaAllAckedTimer`).
   - `in_flight` (`ack < SND.MAX`): resets `una_since`, `retry_since`,
     `retransmissions`, and `r1_advised`, reads `rto_ms`, rearms retransmission
     at `now.saturating_add rto` unless held by `COLD_RX` and `ecn.timer_hold`
     (`AdvanceUnaInFlightTimer`), and restarts `outstanding_since` to `now`
     when `idle_on` answers `true` (`AdvanceUnaIdle`).

`advance_una_inner_effect` states a run as `AdvanceUnaInnerRun`. This is the
only file that unfolds `arrive.Conn.advance_una_inner`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Library (bind_ok_inv ok_inj)

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Sequence bound for payload acknowledged up to `ack`: `at` when a FIN has
already been sent, or `seq.FAR` otherwise. -/
def advanceUnaFinAt : conn.Fin → U64
  | .None => seq.FAR
  | .Queued => seq.FAR
  | .Sent «at» => «at»

/-- The ACK's flight update can leave path-MTU retry work ready to send. -/
abbrev advanceUnaFlight (self : conn.Conn B E) : Bool × flight.Flight E → conn.Conn B E
  | (pending, tracked) =>
    { self with
      flight := tracked,
      owes := if pending then true else self.owes }

/-- Connection with `send.una`, `send.next`, and `send_buffer` updated for an
advancing `ack`, before `left_handshake_edge`. -/
def advanceUnaBase (self : conn.Conn B E) (ack : U64) (sendBuf : ring.Ring B) :
    conn.Conn B E :=
  { self with
    incarnation :=
      { self.incarnation with
        send :=
          { self.incarnation.send with
            una := ack,
            next :=
              if self.incarnation.send.next < ack then ack else self.incarnation.send.next } },
    send_buffer := sendBuf }

/-- Connection with `probe_since` cleared to `seq.FAR`, `largest_flight_segment`
zeroed and no resend pending when `ack` reaches `SND.MAX`. -/
def advanceUnaAllAcked (self2 : conn.Conn B E) : conn.Conn B E :=
  { self2 with
    incarnation :=
      { self2.incarnation with
        resend := conn.Resend.No,
        retrans := { self2.incarnation.retrans with probe_since := seq.FAR },
        send_cold := { self2.incarnation.send_cold with largest_flight_segment := 0#u64 } } }

/-- Connection with retransmission tracking reset at `now` when data remains
in flight past `ack`. -/
def advanceUnaInFlight (self2 : conn.Conn B E) : conn.Conn B E :=
  { self2 with
    incarnation :=
      { self2.incarnation with
        retrans :=
          { self2.incarnation.retrans with
            una_since := self2.now,
            retry_since := self2.now,
            retransmissions := 0#u8,
            r1_advised := false } } }

/-- Send-buffer update for `acked` bytes: clears the ring when `acked` covers
its length, or consumes `acked` bytes otherwise. -/
inductive AdvanceUnaBuffer (self : conn.Conn B E) (acked : U64) : ring.Ring B → Prop
  /-- `acked` covers `send_buffer.len`: clears the send buffer. -/
  | clear {sendBuf : ring.Ring B}
      (all_acked : self.send_buffer.len ≤ UScalar.cast .Usize acked)
      (clear_ok : ring.Ring.clear iR iM self.send_buffer = ok sendBuf) :
      AdvanceUnaBuffer self acked sendBuf
  /-- `acked` is strictly below `send_buffer.len`: consumes `acked` bytes. -/
  | consume {sendBuf : ring.Ring B}
      (partial_acked : UScalar.cast .Usize acked < self.send_buffer.len)
      (consume_ok : ring.Ring.consume iR iM self.send_buffer
        (UScalar.cast .Usize acked) = ok sendBuf) :
      AdvanceUnaBuffer self acked sendBuf

/-- Handshake-edge step on `advanceUnaBase self ack sendBuf`: runs
`left_handshake_edge` when prior `SND.UNA ≤ SND.ISS + 1`, or keeps the
updated row unchanged. -/
inductive AdvanceUnaHandshake (self : conn.Conn B E) (issNext ack : U64)
    (sendBuf : ring.Ring B) : conn.Conn B E → Prop
  /-- Prior `SND.UNA ≤ SND.ISS + 1`: runs `left_handshake_edge`. -/
  | left_edge {self1 : conn.Conn B E}
      (le_iss_next : self.incarnation.send.una ≤ issNext)
      (edge_ok : arrive.Conn.left_handshake_edge iR iM eR eM
        (advanceUnaBase self ack sendBuf) self.incarnation.send.una ack = ok self1) :
      AdvanceUnaHandshake self issNext ack sendBuf self1
  /-- Prior `SND.UNA > SND.ISS + 1`: keeps `advanceUnaBase self ack sendBuf`. -/
  | past_edge
      (gt_iss_next : issNext < self.incarnation.send.una) :
      AdvanceUnaHandshake self issNext ack sendBuf (advanceUnaBase self ack sendBuf)

/-- RTT and congestion-control update on `self1`: delegates to
`advance_una_cold` when `COLD_RX`, `COLD_LIMITED`, or `eceBlock` is set;
otherwise samples RTT with `sample_from_ack` and runs `recovery_ack` in
`Fast` recovery or `congestion.open_ack` otherwise. -/
inductive AdvanceUnaCongestion (self self1 : conn.Conn B E) (ack acked : U64)
    (stamps : Option (U32 × U32)) (eceBlock : Bool) : conn.Conn B E → Prop
  /-- `COLD_RX`, `COLD_LIMITED`, or `eceBlock` is set: delegates to
  `advance_una_cold`. -/
  | cold {self2 : conn.Conn B E}
      (is_cold : (self1.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED)) ≠ 0#u8 ∨
        eceBlock = true)
      (cold_ok : arrive.Conn.advance_una_cold iR iM eR eM self1
        self.incarnation.send.una ack acked stamps eceBlock = ok self2) :
      AdvanceUnaCongestion self self1 ack acked stamps eceBlock self2
  /-- Hot path in `Fast` recovery: samples RTT and runs `recovery_ack`. -/
  | fast {self3 self2 : conn.Conn B E}
      (not_cold : (self1.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED)) = 0#u8)
      (no_ece : eceBlock = false)
      (sample_ok : arrive.Conn.sample_from_ack iR iM eR eM self1 stamps ack = ok self3)
      (is_fast : self3.incarnation.congestion.recovery = congestion.Recovery.Fast)
      (recovery_ok : arrive.Conn.recovery_ack iR iM eR eM self3 acked ack = ok self2) :
      AdvanceUnaCongestion self self1 ack acked stamps eceBlock self2
  /-- Hot path outside `Fast` recovery: samples RTT and runs
  `congestion.open_ack`. -/
  | open_ack {self3 : conn.Conn B E} {c : congestion.Congestion}
      (not_cold : (self1.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED)) = 0#u8)
      (no_ece : eceBlock = false)
      (sample_ok : arrive.Conn.sample_from_ack iR iM eR eM self1 stamps ack = ok self3)
      (not_fast : self3.incarnation.congestion.recovery ≠ congestion.Recovery.Fast)
      (open_ok : congestion.open_ack self3.incarnation.congestion acked
        self.incarnation.send.una self3.incarnation.send.max = ok c) :
      AdvanceUnaCongestion self self1 ack acked stamps eceBlock
        { self3 with incarnation := { self3.incarnation with congestion := c } }

/-- Retransmission timer update when `ack` reaches `SND.MAX`, returning the
final `changed := true` row. -/
inductive AdvanceUnaAllAckedTimer (self2 : conn.Conn B E) : conn.Conn B E → Prop
  /-- Without both `COLD_RX` and `ecn.timer_hold`: disarms the retransmission
  timer at `seq.FAR`. -/
  | disarm {self3 : conn.Conn B E}
      (no_hold : (self2.incarnation.cold_mask &&& conn.COLD_RX) = 0#u8 ∨
        self2.incarnation.ecn.timer_hold = false)
      (set_ok : conn.Conn.set_retransmit iR iM eR eM (advanceUnaAllAcked self2) seq.FAR =
        ok self3) :
      AdvanceUnaAllAckedTimer self2 { self3 with changed := true }
  /-- With `COLD_RX` and `ecn.timer_hold`, when `now.saturating_add rto` is
  strictly later than the held deadline: rearms at `now.saturating_add rto`. -/
  | hold_rearm {rto : U64} {self3 : conn.Conn B E}
      (cold_rx : (self2.incarnation.cold_mask &&& conn.COLD_RX) ≠ 0#u8)
      (timer_hold : self2.incarnation.ecn.timer_hold = true)
      (rto_ok : conn.Conn.rto_ms iR iM eR eM (advanceUnaAllAcked self2) = ok rto)
      (later : self2.incarnation.timers.retransmit < core.num.U64.saturating_add self2.now rto)
      (set_ok : conn.Conn.set_retransmit iR iM eR eM (advanceUnaAllAcked self2)
        (core.num.U64.saturating_add self2.now rto) = ok self3) :
      AdvanceUnaAllAckedTimer self2 { self3 with changed := true }
  /-- With `COLD_RX` and `ecn.timer_hold`, when `now.saturating_add rto` is
  not later than the held deadline: keeps the existing timer. -/
  | hold_keep {rto : U64}
      (cold_rx : (self2.incarnation.cold_mask &&& conn.COLD_RX) ≠ 0#u8)
      (timer_hold : self2.incarnation.ecn.timer_hold = true)
      (rto_ok : conn.Conn.rto_ms iR iM eR eM (advanceUnaAllAcked self2) = ok rto)
      (not_later :
        core.num.U64.saturating_add self2.now rto ≤ self2.incarnation.timers.retransmit) :
      AdvanceUnaAllAckedTimer self2 { advanceUnaAllAcked self2 with changed := true }

/-- Retransmission timer update when data remains in flight past `ack`. -/
inductive AdvanceUnaInFlightTimer (self2 : conn.Conn B E) (rearmAt : U64) :
    conn.Conn B E → Prop
  /-- Rearms the retransmission timer at `rearmAt` unless held at a later or
  equal deadline under `COLD_RX` and `ecn.timer_hold`. -/
  | rearm {self3 : conn.Conn B E}
      (rearm_needed : (self2.incarnation.cold_mask &&& conn.COLD_RX) = 0#u8 ∨
        self2.incarnation.ecn.timer_hold = false ∨
        self2.incarnation.timers.retransmit < rearmAt)
      (set_ok : conn.Conn.set_retransmit iR iM eR eM (advanceUnaInFlight self2) rearmAt =
        ok self3) :
      AdvanceUnaInFlightTimer self2 rearmAt self3
  /-- With `COLD_RX` and `ecn.timer_hold`, when `rearmAt` is not later than
  the held deadline: keeps the existing timer. -/
  | hold_keep
      (cold_rx : (self2.incarnation.cold_mask &&& conn.COLD_RX) ≠ 0#u8)
      (timer_hold : self2.incarnation.ecn.timer_hold = true)
      (not_later : rearmAt ≤ self2.incarnation.timers.retransmit) :
      AdvanceUnaInFlightTimer self2 rearmAt (advanceUnaInFlight self2)

/-- Idle-timer tail when data remains in flight past `ack`: restarts
`outstanding_since` to `now` when `idle_on` answers `true`, and marks the row
changed. -/
inductive AdvanceUnaIdle (self3 : conn.Conn B E) : conn.Conn B E → Prop
  /-- Keep-alives or the user timeout enabled: updates `outstanding_since` to
  `self3.now` and marks `changed := true`. -/
  | on
      (idle_ok : alive.Conn.idle_on iR iM eR eM self3 = ok true) :
      AdvanceUnaIdle self3
        { self3 with
          incarnation := { self3.incarnation with outstanding_since := self3.now },
          changed := true }
  /-- Neither keep-alives nor the user timeout enabled: keeps
  `outstanding_since` and marks `changed := true`. -/
  | off
      (idle_ok : alive.Conn.idle_on iR iM eR eM self3 = ok false) :
      AdvanceUnaIdle self3 { self3 with changed := true }

/-- What a run of `arrive.Conn.advance_una_inner` produces. -/
inductive AdvanceUnaInnerRun (self : conn.Conn B E) (ack : U64)
    (stamps : Option (U32 × U32)) (eceBlock : Bool) : conn.Conn B E → Prop
  /-- `ack` reaches `SND.MAX`: updates the send buffer, handshake edge, and
  congestion state, clears `probe_since` and `largest_flight_segment`, and
  runs the all-acked retransmission timer update. -/
  | all_acked {issNext textStart textEnd acked : U64} {sendBuf : ring.Ring B}
      {self1 self2 out : conn.Conn B E} {acknowledged : Bool × flight.Flight E}
      (iss_next_ok : self.incarnation.send.iss + 1#u64 = ok issNext)
      (text_start_ok : seq.max64 self.incarnation.send.una issNext = ok textStart)
      (text_end_ok : seq.min64 ack (advanceUnaFinAt self.incarnation.send.fin) = ok textEnd)
      (acked_ok : seq.sub0 textEnd textStart = ok acked)
      (buf_step : AdvanceUnaBuffer iR iM self acked sendBuf)
      (flight_ack : flight.Flight.acknowledge eR eM self.flight ack = ok acknowledged)
      (edge_step : AdvanceUnaHandshake iR iM eR eM
        (advanceUnaFlight self acknowledged) issNext ack sendBuf self1)
      (cong_step : AdvanceUnaCongestion iR iM eR eM self self1 ack acked stamps eceBlock self2)
      (reached_max : self2.incarnation.send.max ≤ ack)
      (timer_step : AdvanceUnaAllAckedTimer iR iM eR eM self2 out) :
      AdvanceUnaInnerRun self ack stamps eceBlock out
  /-- Data remains in flight (`ack < SND.MAX`): updates the send buffer,
  handshake edge, and congestion state, resets retransmission tracking, runs
  the in-flight retransmission timer update, and updates `outstanding_since`
  via `idle_on`. -/
  | in_flight {issNext textStart textEnd acked rto : U64} {sendBuf : ring.Ring B}
      {self1 self2 self3 out : conn.Conn B E} {acknowledged : Bool × flight.Flight E}
      (iss_next_ok : self.incarnation.send.iss + 1#u64 = ok issNext)
      (text_start_ok : seq.max64 self.incarnation.send.una issNext = ok textStart)
      (text_end_ok : seq.min64 ack (advanceUnaFinAt self.incarnation.send.fin) = ok textEnd)
      (acked_ok : seq.sub0 textEnd textStart = ok acked)
      (buf_step : AdvanceUnaBuffer iR iM self acked sendBuf)
      (flight_ack : flight.Flight.acknowledge eR eM self.flight ack = ok acknowledged)
      (edge_step : AdvanceUnaHandshake iR iM eR eM
        (advanceUnaFlight self acknowledged) issNext ack sendBuf self1)
      (cong_step : AdvanceUnaCongestion iR iM eR eM self self1 ack acked stamps eceBlock self2)
      (below_max : ack < self2.incarnation.send.max)
      (rto_ok : conn.Conn.rto_ms iR iM eR eM (advanceUnaInFlight self2) = ok rto)
      (timer_step : AdvanceUnaInFlightTimer iR iM eR eM self2
        (core.num.U64.saturating_add self2.now rto) self3)
      (idle_step : AdvanceUnaIdle iR iM eR eM self3 out) :
      AdvanceUnaInnerRun self ack stamps eceBlock out

/-- Every run of `AdvanceUnaBuffer` produces the same ring buffer. -/
theorem AdvanceUnaBuffer.det {self : conn.Conn B E} {acked : U64} {r1 r2 : ring.Ring B}
    (h1 : AdvanceUnaBuffer iR iM self acked r1)
    (h2 : AdvanceUnaBuffer iR iM self acked r2) : r1 = r2 := by
  match h1 with
  | .clear (all_acked := ha1) (clear_ok := hc1) =>
    match h2 with
    | .clear (clear_ok := hc2) .. => exact ok_inj (hc1.symm.trans hc2)
    | .consume (partial_acked := hp2) .. => exact absurd hp2 (Nat.not_lt_of_le ha1)
  | .consume (partial_acked := hp1) (consume_ok := hc1) =>
    match h2 with
    | .clear (all_acked := ha2) .. => exact absurd hp1 (Nat.not_lt_of_le ha2)
    | .consume (consume_ok := hc2) .. => exact ok_inj (hc1.symm.trans hc2)

/-- Every run of `AdvanceUnaHandshake` produces the same connection. -/
theorem AdvanceUnaHandshake.det {self : conn.Conn B E} {issNext ack : U64}
    {sendBuf : ring.Ring B} {r1 r2 : conn.Conn B E}
    (h1 : AdvanceUnaHandshake iR iM eR eM self issNext ack sendBuf r1)
    (h2 : AdvanceUnaHandshake iR iM eR eM self issNext ack sendBuf r2) : r1 = r2 := by
  match h1 with
  | .left_edge (le_iss_next := hle1) (edge_ok := he1) =>
    match h2 with
    | .left_edge (edge_ok := he2) .. => exact ok_inj (he1.symm.trans he2)
    | .past_edge (gt_iss_next := hgt2) => exact absurd hgt2 (Nat.not_lt_of_le hle1)
  | .past_edge (gt_iss_next := hgt1) =>
    match h2 with
    | .left_edge (le_iss_next := hle2) .. => exact absurd hgt1 (Nat.not_lt_of_le hle2)
    | .past_edge .. => rfl

/-- Every run of `AdvanceUnaAllAckedTimer` produces the same connection. -/
theorem AdvanceUnaAllAckedTimer.det {self2 r1 r2 : conn.Conn B E}
    (h1 : AdvanceUnaAllAckedTimer iR iM eR eM self2 r1)
    (h2 : AdvanceUnaAllAckedTimer iR iM eR eM self2 r2) : r1 = r2 := by
  match h1 with
  | .disarm (no_hold := hnh1) (set_ok := hs1) =>
    match h2 with
    | .disarm (set_ok := hs2) .. =>
      cases ok_inj (hs1.symm.trans hs2)
      rfl
    | .hold_rearm (cold_rx := hcr2) (timer_hold := hth2) .. =>
      rcases hnh1 with hrx | hth
      · exact absurd hrx hcr2
      · simp [hth] at hth2
    | .hold_keep (cold_rx := hcr2) (timer_hold := hth2) .. =>
      rcases hnh1 with hrx | hth
      · exact absurd hrx hcr2
      · simp [hth] at hth2
  | .hold_rearm (cold_rx := hcr1) (timer_hold := hth1) (rto_ok := hr1) (later := hl1)
      (set_ok := hs1) =>
    match h2 with
    | .disarm (no_hold := hnh2) .. =>
      rcases hnh2 with hrx | hth
      · exact absurd hrx hcr1
      · simp [hth] at hth1
    | .hold_rearm (rto_ok := hr2) (set_ok := hs2) .. =>
      cases ok_inj (hr1.symm.trans hr2)
      cases ok_inj (hs1.symm.trans hs2)
      rfl
    | .hold_keep (rto_ok := hr2) (not_later := hnl2) .. =>
      cases ok_inj (hr1.symm.trans hr2)
      exact absurd hl1 (Nat.not_lt_of_le hnl2)
  | .hold_keep (cold_rx := hcr1) (timer_hold := hth1) (rto_ok := hr1) (not_later := hnl1) =>
    match h2 with
    | .disarm (no_hold := hnh2) .. =>
      rcases hnh2 with hrx | hth
      · exact absurd hrx hcr1
      · simp [hth] at hth1
    | .hold_rearm (rto_ok := hr2) (later := hl2) .. =>
      cases ok_inj (hr1.symm.trans hr2)
      exact absurd hl2 (Nat.not_lt_of_le hnl1)
    | .hold_keep .. => rfl

/-- Every run of `AdvanceUnaInFlightTimer` produces the same connection. -/
theorem AdvanceUnaInFlightTimer.det {self2 : conn.Conn B E} {rearmAt : U64}
    {r1 r2 : conn.Conn B E}
    (h1 : AdvanceUnaInFlightTimer iR iM eR eM self2 rearmAt r1)
    (h2 : AdvanceUnaInFlightTimer iR iM eR eM self2 rearmAt r2) : r1 = r2 := by
  match h1 with
  | .rearm (rearm_needed := hrn1) (set_ok := hs1) =>
    match h2 with
    | .rearm (set_ok := hs2) .. => exact ok_inj (hs1.symm.trans hs2)
    | .hold_keep (cold_rx := hcr2) (timer_hold := hth2) (not_later := hnl2) =>
      rcases hrn1 with hrx | hth | hlat
      · exact absurd hrx hcr2
      · simp [hth] at hth2
      · exact absurd hlat (Nat.not_lt_of_le hnl2)
  | .hold_keep (cold_rx := hcr1) (timer_hold := hth1) (not_later := hnl1) =>
    match h2 with
    | .rearm (rearm_needed := hrn2) .. =>
      rcases hrn2 with hrx | hth | hlat
      · exact absurd hrx hcr1
      · simp [hth] at hth1
      · exact absurd hlat (Nat.not_lt_of_le hnl1)
    | .hold_keep .. => rfl

/-- Every run of `AdvanceUnaIdle` produces the same connection. -/
theorem AdvanceUnaIdle.det {self3 r1 r2 : conn.Conn B E}
    (h1 : AdvanceUnaIdle iR iM eR eM self3 r1)
    (h2 : AdvanceUnaIdle iR iM eR eM self3 r2) : r1 = r2 := by
  match h1 with
  | .on (idle_ok := hi1) =>
    match h2 with
    | .on .. => rfl
    | .off (idle_ok := hi2) => cases ok_inj (hi1.symm.trans hi2)
  | .off (idle_ok := hi1) =>
    match h2 with
    | .on (idle_ok := hi2) => cases ok_inj (hi1.symm.trans hi2)
    | .off .. => rfl

private theorem next_if_eq (next ack : U64) :
    (if next < ack then ok ack else ok next) =
      ok (if next < ack then ack else next) := by
  by_cases h : next < ack <;> simp [h]

private def isFastRecovery : congestion.Recovery → Bool
  | .Fast => true
  | _ => false

private theorem isFastRecovery_true_iff (r : congestion.Recovery) :
    isFastRecovery r = true ↔ r = congestion.Recovery.Fast := by
  cases r <;> simp [isFastRecovery]

private theorem isFastRecovery_false_iff (r : congestion.Recovery) :
    isFastRecovery r = false ↔ r ≠ congestion.Recovery.Fast := by
  cases r <;> simp [isFastRecovery]

private def bufBody (self : conn.Conn B E) (acked : U64) : Result (ring.Ring B) :=
  if UScalar.cast .Usize acked >= self.send_buffer.len then
    ring.Ring.clear iR iM self.send_buffer
  else
    ring.Ring.consume iR iM self.send_buffer (UScalar.cast .Usize acked)

private def edgeBody (self : conn.Conn B E) (issNext ack : U64)
    (sendBuf : ring.Ring B) : Result (conn.Conn B E) :=
  if self.incarnation.send.una <= issNext then
    arrive.Conn.left_handshake_edge iR iM eR eM
      (advanceUnaBase self ack sendBuf) self.incarnation.send.una ack
  else
    ok (advanceUnaBase self ack sendBuf)

private def congBody (self self1 : conn.Conn B E) (ack acked : U64)
    (stamps : Option (U32 × U32)) (eceBlock : Bool) : Result (conn.Conn B E) :=
  if ((self1.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED)) != 0#u8) ||
      eceBlock then
    arrive.Conn.advance_una_cold iR iM eR eM self1 self.incarnation.send.una ack acked
      stamps eceBlock
  else do
    let self3 ← arrive.Conn.sample_from_ack iR iM eR eM self1 stamps ack
    if isFastRecovery self3.incarnation.congestion.recovery then
      arrive.Conn.recovery_ack iR iM eR eM self3 acked ack
    else do
      let c ← congestion.open_ack self3.incarnation.congestion acked
        self.incarnation.send.una self3.incarnation.send.max
      ok { self3 with incarnation := { self3.incarnation with congestion := c } }

private def allAckedTimerBody (self2 : conn.Conn B E) : Result (conn.Conn B E) :=
  if ((self2.incarnation.cold_mask &&& conn.COLD_RX) = 0#u8) ||
      (¬ self2.incarnation.ecn.timer_hold) then do
    let self3 ← conn.Conn.set_retransmit iR iM eR eM (advanceUnaAllAcked self2) seq.FAR
    ok { self3 with changed := true }
  else do
    let rto ← conn.Conn.rto_ms iR iM eR eM (advanceUnaAllAcked self2)
    let «at» := core.num.U64.saturating_add self2.now rto
    if «at» > self2.incarnation.timers.retransmit then do
      let self3 ← conn.Conn.set_retransmit iR iM eR eM (advanceUnaAllAcked self2) «at»
      ok { self3 with changed := true }
    else
      ok { advanceUnaAllAcked self2 with changed := true }

private def inFlightTimerBody (self2 : conn.Conn B E) (rearmAt : U64) : Result (conn.Conn B E) :=
  if (((self2.incarnation.cold_mask &&& conn.COLD_RX) = 0#u8) ||
      (¬ self2.incarnation.ecn.timer_hold)) ||
      (rearmAt > self2.incarnation.timers.retransmit) then
    conn.Conn.set_retransmit iR iM eR eM (advanceUnaInFlight self2) rearmAt
  else
    ok (advanceUnaInFlight self2)

private def idleBody (self3 : conn.Conn B E) : Result (conn.Conn B E) := do
  let b ← alive.Conn.idle_on iR iM eR eM self3
  if b then
    ok
      { self3 with
        incarnation := { self3.incarnation with outstanding_since := self3.now },
        changed := true }
  else
    ok { self3 with changed := true }

private def body (self : conn.Conn B E) (ack : U64)
    (stamps : Option (U32 × U32)) (eceBlock : Bool) : Result (conn.Conn B E) := do
  let issNext ← self.incarnation.send.iss + 1#u64
  let textStart ← seq.max64 self.incarnation.send.una issNext
  let textEnd ← seq.min64 ack (advanceUnaFinAt self.incarnation.send.fin)
  let acked ← seq.sub0 textEnd textStart
  let sendBuf ← bufBody iR iM self acked
  let acknowledged ← flight.Flight.acknowledge eR eM self.flight ack
  let self1 ← edgeBody iR iM eR eM (advanceUnaFlight self acknowledged) issNext ack sendBuf
  let self2 ← congBody iR iM eR eM self self1 ack acked stamps eceBlock
  if ack >= self2.incarnation.send.max then
    allAckedTimerBody iR iM eR eM self2
  else do
    let rto ← conn.Conn.rto_ms iR iM eR eM (advanceUnaInFlight self2)
    let self3 ← inFlightTimerBody iR iM eR eM self2 (core.num.U64.saturating_add self2.now rto)
    idleBody iR iM eR eM self3

private theorem advance_una_inner_body (self : conn.Conn B E) (ack : U64)
    (stamps : Option (U32 × U32)) (eceBlock : Bool) :
    arrive.Conn.advance_una_inner iR iM eR eM self ack stamps eceBlock =
      body iR iM eR eM self ack stamps eceBlock := by
  unfold arrive.Conn.advance_una_inner body
  refine (congrArg (fun m => Std.bind m _)
    (?_ : _ = ok (self.incarnation.send.fin, advanceUnaFinAt self.incarnation.send.fin))).trans ?_
  · cases self.incarnation.send.fin <;> rfl
  simp only [lift, bind_ok, uncurry_apply_pair]
  refine congrArg (fun k => Std.bind (self.incarnation.send.iss + 1#u64) k) (funext fun issNext => ?_)
  refine congrArg (fun k => Std.bind (seq.max64 self.incarnation.send.una issNext) k)
    (funext fun textStart => ?_)
  refine congrArg (fun k => Std.bind (seq.min64 ack (advanceUnaFinAt self.incarnation.send.fin)) k)
    (funext fun textEnd => ?_)
  refine congrArg (fun k => Std.bind (seq.sub0 textEnd textStart) k) (funext fun acked => ?_)
  refine (congrArg (fun m => Std.bind m _) (?_ : _ = bufBody iR iM self acked)).trans ?_
  · unfold bufBody; rfl
  refine congrArg (fun k => Std.bind (bufBody iR iM self acked) k) (funext fun sendBuf => ?_)
  refine congrArg (fun k => Std.bind (flight.Flight.acknowledge eR eM self.flight ack) k)
    (funext fun acknowledged => ?_)
  obtain ⟨pending, tracked⟩ := acknowledged
  simp only [uncurry_apply_pair]
  have owed : (if pending then ok true else ok self.owes) =
      ok (advanceUnaFlight self (pending, tracked)).owes := by
    cases pending <;> simp
  rw [owed, bind_ok, next_if_eq self.incarnation.send.next ack, bind_ok]
  refine (congrArg (fun m => Std.bind m _)
    (?_ : _ = edgeBody iR iM eR eM (advanceUnaFlight self (pending, tracked)) issNext ack sendBuf)).trans ?_
  · unfold edgeBody advanceUnaBase; rfl
  refine congrArg
    (fun k => Std.bind
      (edgeBody iR iM eR eM (advanceUnaFlight self (pending, tracked)) issNext ack sendBuf) k)
    (funext fun self1 => ?_)
  refine (congrArg (fun m => Std.bind m _)
    (?_ : _ = congBody iR iM eR eM self self1 ack acked stamps eceBlock)).trans ?_
  · unfold congBody
    by_cases hc :
        (((self1.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED)) != 0#u8) ||
          eceBlock) = true
    · simp only [hc, ↓reduceIte]
    · simp only [hc]
      refine congrArg
        (fun k => Std.bind (arrive.Conn.sample_from_ack iR iM eR eM self1 stamps ack) k)
        (funext fun self3 => ?_)
      refine (congrArg (fun m => Std.bind m _)
        (?_ : _ = ok (self3.incarnation.congestion.recovery,
          isFastRecovery self3.incarnation.congestion.recovery))).trans ?_
      · cases self3.incarnation.congestion.recovery <;> rfl
      simp only [bind_ok, uncurry_apply_pair]
  refine congrArg (fun k => Std.bind (congBody iR iM eR eM self self1 ack acked stamps eceBlock) k)
    (funext fun self2 => ?_)
  by_cases hmax : ack >= self2.incarnation.send.max
  · simp only [hmax, ↓reduceIte]
    unfold allAckedTimerBody
    by_cases hrx : (self2.incarnation.cold_mask &&& conn.COLD_RX) = 0#u8
    · simp only [hrx, decide_true, Bool.true_or, ↓reduceIte]; rfl
    · cases self2.incarnation.ecn.timer_hold
      · simp only [hrx, Bool.false_eq_true, not_false_eq_true, decide_true,
          Bool.or_true, ↓reduceIte]; rfl
      · simp only [hrx, not_true_eq_false, decide_false, Bool.and_false, Bool.false_or,
          Bool.false_eq_true, ↓reduceIte]
        refine congrArg
          (fun k => Std.bind (conn.Conn.rto_ms iR iM eR eM (advanceUnaAllAcked self2)) k)
          (funext fun rto => ?_)
        by_cases hlat : core.num.U64.saturating_add self2.now rto >
            self2.incarnation.timers.retransmit
        · simp only [decide_eq_true_eq, hlat, ↓reduceIte]; rfl
        · simp only [decide_eq_true_eq, hlat, ↓reduceIte]; rfl
  · simp only [hmax, ↓reduceIte]
    refine congrArg
      (fun k => Std.bind (conn.Conn.rto_ms iR iM eR eM (advanceUnaInFlight self2)) k)
      (funext fun rto => ?_)
    refine (congrArg (fun m => Std.bind m _)
      (?_ : _ = inFlightTimerBody iR iM eR eM self2
        (core.num.U64.saturating_add self2.now rto))).trans ?_
    · unfold inFlightTimerBody
      by_cases hrx : (self2.incarnation.cold_mask &&& conn.COLD_RX) = 0#u8
      · simp only [hrx, decide_true, Bool.true_or, ↓reduceIte]; rfl
      · cases self2.incarnation.ecn.timer_hold
        · simp only [hrx, Bool.false_eq_true, not_false_eq_true, decide_true,
            Bool.or_true, Bool.true_or, ↓reduceIte]; rfl
        · by_cases hlat : core.num.U64.saturating_add self2.now rto >
              self2.incarnation.timers.retransmit
          · simp only [hrx, not_true_eq_false, decide_false, decide_true,
              Bool.and_false, Bool.false_or, Bool.false_eq_true, hlat, ↓reduceIte]; rfl
          · simp only [hrx, not_true_eq_false, decide_false,
              Bool.and_false, Bool.false_or, Bool.false_eq_true, hlat, ↓reduceIte]; rfl
    unfold idleBody; rfl

private theorem bufBody_iff (self : conn.Conn B E) (acked : U64) (sendBuf : ring.Ring B) :
    bufBody iR iM self acked = ok sendBuf ↔ AdvanceUnaBuffer iR iM self acked sendBuf := by
  unfold bufBody
  constructor
  · intro h
    by_cases hge : UScalar.cast .Usize acked >= self.send_buffer.len
    · simp only [hge, ↓reduceIte] at h
      exact .clear hge h
    · simp only [hge, ↓reduceIte] at h
      exact .consume (Nat.lt_of_not_le hge) h
  · intro h
    cases h with
    | clear all_acked clear_ok =>
      have hge : UScalar.cast .Usize acked >= self.send_buffer.len := all_acked
      simp only [hge, ↓reduceIte, clear_ok]
    | consume partial_acked consume_ok =>
      have hnot : ¬ (UScalar.cast .Usize acked >= self.send_buffer.len) :=
        Nat.not_le_of_gt partial_acked
      simp only [hnot, ↓reduceIte, consume_ok]

private theorem edgeBody_iff (self : conn.Conn B E) (issNext ack : U64)
    (sendBuf : ring.Ring B) (self1 : conn.Conn B E) :
    edgeBody iR iM eR eM self issNext ack sendBuf = ok self1 ↔
      AdvanceUnaHandshake iR iM eR eM self issNext ack sendBuf self1 := by
  unfold edgeBody
  constructor
  · intro h
    by_cases hle : self.incarnation.send.una <= issNext
    · simp only [hle, ↓reduceIte] at h
      exact .left_edge hle h
    · simp only [hle, ↓reduceIte] at h
      cases ok_inj h
      exact .past_edge (Nat.lt_of_not_le hle)
  · intro h
    cases h with
    | left_edge le_iss_next edge_ok =>
      simp only [le_iss_next, ↓reduceIte, edge_ok]
    | past_edge gt_iss_next =>
      have hnot : ¬ (self.incarnation.send.una <= issNext) := Nat.not_le_of_gt gt_iss_next
      simp only [hnot, ↓reduceIte]

private theorem congBody_iff (self self1 : conn.Conn B E) (ack acked : U64)
    (stamps : Option (U32 × U32)) (eceBlock : Bool) (self2 : conn.Conn B E) :
    congBody iR iM eR eM self self1 ack acked stamps eceBlock = ok self2 ↔
      AdvanceUnaCongestion iR iM eR eM self self1 ack acked stamps eceBlock self2 := by
  unfold congBody
  constructor
  · intro h
    by_cases hcold :
        (((self1.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED)) != 0#u8) ||
          eceBlock) = true
    · simp only [hcold, ↓reduceIte] at h
      simp only [Bool.or_eq_true, bne_iff_ne] at hcold
      exact .cold hcold h
    · have hcoldFalse :
          (((self1.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED)) != 0#u8) ||
            eceBlock) = false := Bool.eq_false_iff.mpr hcold
      simp only [hcoldFalse, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcoldFalse
      obtain ⟨hnotCold, hnoEce⟩ := hcoldFalse
      obtain ⟨self3, hsample, h⟩ := bind_ok_inv h
      cases hfast : isFastRecovery self3.incarnation.congestion.recovery
      · simp only [hfast, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨c, hopen, hok⟩ := bind_ok_inv h
        cases ok_inj hok
        exact .open_ack hnotCold hnoEce hsample
          ((isFastRecovery_false_iff _).mp hfast) hopen
      · simp only [hfast, ↓reduceIte] at h
        exact .fast hnotCold hnoEce hsample ((isFastRecovery_true_iff _).mp hfast) h
  · intro h
    cases h with
    | cold is_cold cold_ok =>
      have hcold :
          (((self1.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED)) != 0#u8) ||
            eceBlock) = true := by
        simp only [Bool.or_eq_true, bne_iff_ne]
        exact is_cold
      simp only [hcold, ↓reduceIte, cold_ok]
    | @fast self3 _ not_cold no_ece sample_ok is_fast recovery_ok =>
      have hcold :
          (((self1.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED)) != 0#u8) ||
            eceBlock) = false := by
        simp [not_cold, no_ece]
      have hfast : isFastRecovery self3.incarnation.congestion.recovery = true :=
        (isFastRecovery_true_iff _).mpr is_fast
      simp only [hcold, Bool.false_eq_true, ↓reduceIte, sample_ok, bind_ok, hfast, recovery_ok]
    | @open_ack self3 _ not_cold no_ece sample_ok not_fast open_ok =>
      have hcold :
          (((self1.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED)) != 0#u8) ||
            eceBlock) = false := by
        simp [not_cold, no_ece]
      have hfast : isFastRecovery self3.incarnation.congestion.recovery = false :=
        (isFastRecovery_false_iff _).mpr not_fast
      simp only [hcold, Bool.false_eq_true, ↓reduceIte, sample_ok, bind_ok, hfast, open_ok]

/-- Every run of `AdvanceUnaCongestion` produces the same connection. -/
theorem AdvanceUnaCongestion.det {self self1 : conn.Conn B E} {ack acked : U64}
    {stamps : Option (U32 × U32)} {eceBlock : Bool} {r1 r2 : conn.Conn B E}
    (h1 : AdvanceUnaCongestion iR iM eR eM self self1 ack acked stamps eceBlock r1)
    (h2 : AdvanceUnaCongestion iR iM eR eM self self1 ack acked stamps eceBlock r2) :
    r1 = r2 :=
  ok_inj (((congBody_iff iR iM eR eM self self1 ack acked stamps eceBlock r1).mpr h1).symm.trans
    ((congBody_iff iR iM eR eM self self1 ack acked stamps eceBlock r2).mpr h2))

private theorem prefix_det {self : conn.Conn B E} {ack : U64}
    {stamps : Option (U32 × U32)} {eceBlock : Bool}
    {iss1 iss2 ts1 ts2 te1 te2 acked1 acked2 : U64}
    {buf1 buf2 : ring.Ring B} {s1_1 s1_2 s2_1 s2_2 : conn.Conn B E}
    (hi1 : self.incarnation.send.iss + 1#u64 = ok iss1)
    (hi2 : self.incarnation.send.iss + 1#u64 = ok iss2)
    (hts1 : seq.max64 self.incarnation.send.una iss1 = ok ts1)
    (hts2 : seq.max64 self.incarnation.send.una iss2 = ok ts2)
    (hte1 : seq.min64 ack (advanceUnaFinAt self.incarnation.send.fin) = ok te1)
    (hte2 : seq.min64 ack (advanceUnaFinAt self.incarnation.send.fin) = ok te2)
    (ha1 : seq.sub0 te1 ts1 = ok acked1)
    (ha2 : seq.sub0 te2 ts2 = ok acked2)
    (hb1 : AdvanceUnaBuffer iR iM self acked1 buf1)
    (hb2 : AdvanceUnaBuffer iR iM self acked2 buf2)
    {a1 a2 : Bool × flight.Flight E}
    (hf1 : flight.Flight.acknowledge eR eM self.flight ack = ok a1)
    (hf2 : flight.Flight.acknowledge eR eM self.flight ack = ok a2)
    (he1 : AdvanceUnaHandshake iR iM eR eM (advanceUnaFlight self a1) iss1 ack buf1 s1_1)
    (he2 : AdvanceUnaHandshake iR iM eR eM (advanceUnaFlight self a2) iss2 ack buf2 s1_2)
    (hc1 : AdvanceUnaCongestion iR iM eR eM self s1_1 ack acked1 stamps eceBlock s2_1)
    (hc2 : AdvanceUnaCongestion iR iM eR eM self s1_2 ack acked2 stamps eceBlock s2_2) :
    s2_1 = s2_2 := by
  cases ok_inj (hi1.symm.trans hi2)
  cases ok_inj (hts1.symm.trans hts2)
  cases ok_inj (hte1.symm.trans hte2)
  cases ok_inj (ha1.symm.trans ha2)
  cases AdvanceUnaBuffer.det iR iM hb1 hb2
  cases ok_inj (hf1.symm.trans hf2)
  cases AdvanceUnaHandshake.det iR iM eR eM he1 he2
  exact AdvanceUnaCongestion.det iR iM eR eM hc1 hc2

/-- Every run of `arrive.Conn.advance_una_inner` produces the same connection. -/
theorem AdvanceUnaInnerRun.det {self : conn.Conn B E} {ack : U64}
    {stamps : Option (U32 × U32)} {eceBlock : Bool} {r1 r2 : conn.Conn B E}
    (h1 : AdvanceUnaInnerRun iR iM eR eM self ack stamps eceBlock r1)
    (h2 : AdvanceUnaInnerRun iR iM eR eM self ack stamps eceBlock r2) : r1 = r2 := by
  match h1 with
  | .all_acked (iss_next_ok := hi1) (text_start_ok := hts1) (text_end_ok := hte1)
      (acked_ok := ha1) (buf_step := hb1) (flight_ack := hf1) (edge_step := he1) (cong_step := hc1)
      (reached_max := hmax1) (timer_step := ht1) =>
    match h2 with
    | .all_acked (iss_next_ok := hi2) (text_start_ok := hts2) (text_end_ok := hte2)
        (acked_ok := ha2) (buf_step := hb2) (flight_ack := hf2) (edge_step := he2) (cong_step := hc2)
        (timer_step := ht2) .. =>
      cases prefix_det iR iM eR eM hi1 hi2 hts1 hts2 hte1 hte2 ha1 ha2 hb1 hb2 hf1 hf2 he1 he2 hc1 hc2
      exact AdvanceUnaAllAckedTimer.det iR iM eR eM ht1 ht2
    | .in_flight (iss_next_ok := hi2) (text_start_ok := hts2) (text_end_ok := hte2)
        (acked_ok := ha2) (buf_step := hb2) (flight_ack := hf2) (edge_step := he2) (cong_step := hc2)
        (below_max := hbelow2) .. =>
      cases prefix_det iR iM eR eM hi1 hi2 hts1 hts2 hte1 hte2 ha1 ha2 hb1 hb2 hf1 hf2 he1 he2 hc1 hc2
      exact absurd hbelow2 (Nat.not_lt_of_le hmax1)
  | .in_flight (iss_next_ok := hi1) (text_start_ok := hts1) (text_end_ok := hte1)
      (acked_ok := ha1) (buf_step := hb1) (flight_ack := hf1) (edge_step := he1) (cong_step := hc1)
      (below_max := hbelow1) (rto_ok := hrto1) (timer_step := ht1) (idle_step := hidle1) =>
    match h2 with
    | .all_acked (iss_next_ok := hi2) (text_start_ok := hts2) (text_end_ok := hte2)
        (acked_ok := ha2) (buf_step := hb2) (flight_ack := hf2) (edge_step := he2) (cong_step := hc2)
        (reached_max := hmax2) .. =>
      cases prefix_det iR iM eR eM hi1 hi2 hts1 hts2 hte1 hte2 ha1 ha2 hb1 hb2 hf1 hf2 he1 he2 hc1 hc2
      exact absurd hbelow1 (Nat.not_lt_of_le hmax2)
    | .in_flight (iss_next_ok := hi2) (text_start_ok := hts2) (text_end_ok := hte2)
        (acked_ok := ha2) (buf_step := hb2) (flight_ack := hf2) (edge_step := he2) (cong_step := hc2)
        (rto_ok := hrto2) (timer_step := ht2) (idle_step := hidle2) .. =>
      cases prefix_det iR iM eR eM hi1 hi2 hts1 hts2 hte1 hte2 ha1 ha2 hb1 hb2 hf1 hf2 he1 he2 hc1 hc2
      cases ok_inj (hrto1.symm.trans hrto2)
      cases AdvanceUnaInFlightTimer.det iR iM eR eM ht1 ht2
      exact AdvanceUnaIdle.det iR iM eR eM hidle1 hidle2

private theorem allAckedTimerBody_iff (self2 out : conn.Conn B E) :
    allAckedTimerBody iR iM eR eM self2 = ok out ↔
      AdvanceUnaAllAckedTimer iR iM eR eM self2 out := by
  unfold allAckedTimerBody
  constructor
  · intro h
    by_cases hnoHold :
        (((self2.incarnation.cold_mask &&& conn.COLD_RX) = 0#u8) ||
          (¬ self2.incarnation.ecn.timer_hold)) = true
    · simp only [hnoHold, ↓reduceIte] at h
      obtain ⟨self3, hset, hok⟩ := bind_ok_inv h
      cases ok_inj hok
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hnoHold
      have hcond : (self2.incarnation.cold_mask &&& conn.COLD_RX) = 0#u8 ∨
          self2.incarnation.ecn.timer_hold = false := by
        rcases hnoHold with hrx | hn
        · exact Or.inl hrx
        · exact Or.inr (Bool.eq_false_iff.mpr hn)
      exact .disarm hcond hset
    · have hholdFalse :
          (((self2.incarnation.cold_mask &&& conn.COLD_RX) = 0#u8) ||
            (¬ self2.incarnation.ecn.timer_hold)) = false := Bool.eq_false_iff.mpr hnoHold
      simp only [hholdFalse, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hholdFalse
      obtain ⟨hcoldRx, hnotFalse⟩ := hholdFalse
      have htimerHold : self2.incarnation.ecn.timer_hold = true := by
        cases hth : self2.incarnation.ecn.timer_hold
        · simp [hth] at hnotFalse
        · rfl
      obtain ⟨rto, hrto, h⟩ := bind_ok_inv h
      by_cases hlat : core.num.U64.saturating_add self2.now rto >
          self2.incarnation.timers.retransmit
      · simp only [hlat, ↓reduceIte] at h
        obtain ⟨self3, hset, hok⟩ := bind_ok_inv h
        cases ok_inj hok
        exact .hold_rearm hcoldRx htimerHold hrto hlat hset
      · simp only [hlat, ↓reduceIte] at h
        cases ok_inj h
        exact .hold_keep hcoldRx htimerHold hrto (Nat.le_of_not_lt hlat)
  · intro h
    cases h with
    | disarm no_hold set_ok =>
      have hnoHold :
          (((self2.incarnation.cold_mask &&& conn.COLD_RX) = 0#u8) ||
            (¬ self2.incarnation.ecn.timer_hold)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        rcases no_hold with hrx | hth
        · exact Or.inl hrx
        · exact Or.inr (by simp [hth])
      simp only [hnoHold, ↓reduceIte, set_ok, bind_ok]
    | @hold_rearm rto self3 cold_rx timer_hold rto_ok later set_ok =>
      have hnoHold :
          (((self2.incarnation.cold_mask &&& conn.COLD_RX) = 0#u8) ||
            (¬ self2.incarnation.ecn.timer_hold)) = false := by
        simp [cold_rx, timer_hold]
      have hlat : core.num.U64.saturating_add self2.now rto >
          self2.incarnation.timers.retransmit := later
      simp only [hnoHold, Bool.false_eq_true, ↓reduceIte, rto_ok, bind_ok, hlat, set_ok]
    | @hold_keep rto cold_rx timer_hold rto_ok not_later =>
      have hnoHold :
          (((self2.incarnation.cold_mask &&& conn.COLD_RX) = 0#u8) ||
            (¬ self2.incarnation.ecn.timer_hold)) = false := by
        simp [cold_rx, timer_hold]
      have hnlat : ¬ (core.num.U64.saturating_add self2.now rto >
          self2.incarnation.timers.retransmit) := Nat.not_lt_of_le not_later
      simp only [hnoHold, Bool.false_eq_true, ↓reduceIte, rto_ok, bind_ok, hnlat]

private theorem inFlightTimerBody_iff (self2 : conn.Conn B E) (rearmAt : U64)
    (self3 : conn.Conn B E) :
    inFlightTimerBody iR iM eR eM self2 rearmAt = ok self3 ↔
      AdvanceUnaInFlightTimer iR iM eR eM self2 rearmAt self3 := by
  unfold inFlightTimerBody
  constructor
  · intro h
    by_cases hrearm :
        ((((self2.incarnation.cold_mask &&& conn.COLD_RX) = 0#u8) ||
          (¬ self2.incarnation.ecn.timer_hold)) ||
          (rearmAt > self2.incarnation.timers.retransmit)) = true
    · simp only [hrearm, ↓reduceIte] at h
      simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt] at hrearm
      have hcond : (self2.incarnation.cold_mask &&& conn.COLD_RX) = 0#u8 ∨
          self2.incarnation.ecn.timer_hold = false ∨
          self2.incarnation.timers.retransmit < rearmAt := by
        rcases hrearm with (hrx | hn) | hlat
        · exact Or.inl hrx
        · exact Or.inr (Or.inl (Bool.eq_false_iff.mpr hn))
        · exact Or.inr (Or.inr hlat)
      exact .rearm hcond h
    · have hfalse :
          ((((self2.incarnation.cold_mask &&& conn.COLD_RX) = 0#u8) ||
            (¬ self2.incarnation.ecn.timer_hold)) ||
            (rearmAt > self2.incarnation.timers.retransmit)) = false :=
        Bool.eq_false_iff.mpr hrearm
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at h
      cases ok_inj h
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt] at hfalse
      obtain ⟨⟨hcoldRx, hnotFalse⟩, hnlat⟩ := hfalse
      have htimerHold : self2.incarnation.ecn.timer_hold = true := by
        cases hth : self2.incarnation.ecn.timer_hold
        · simp [hth] at hnotFalse
        · rfl
      exact .hold_keep hcoldRx htimerHold (Nat.le_of_not_lt hnlat)
  · intro h
    cases h with
    | rearm rearm_needed set_ok =>
      have hrearm :
          ((((self2.incarnation.cold_mask &&& conn.COLD_RX) = 0#u8) ||
            (¬ self2.incarnation.ecn.timer_hold)) ||
            (rearmAt > self2.incarnation.timers.retransmit)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt]
        rcases rearm_needed with hrx | hth | hlat
        · exact Or.inl (Or.inl hrx)
        · exact Or.inl (Or.inr (by simp [hth]))
        · exact Or.inr hlat
      simp only [hrearm, ↓reduceIte, set_ok]
    | hold_keep cold_rx timer_hold not_later =>
      have hnlat : ¬ (rearmAt > self2.incarnation.timers.retransmit) := Nat.not_lt_of_le not_later
      have hfalse :
          ((((self2.incarnation.cold_mask &&& conn.COLD_RX) = 0#u8) ||
            (¬ self2.incarnation.ecn.timer_hold)) ||
            (rearmAt > self2.incarnation.timers.retransmit)) = false := by
        simp [cold_rx, timer_hold, hnlat]
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]

private theorem idleBody_iff (self3 out : conn.Conn B E) :
    idleBody iR iM eR eM self3 = ok out ↔ AdvanceUnaIdle iR iM eR eM self3 out := by
  unfold idleBody
  constructor
  · intro h
    obtain ⟨b, hidle, h⟩ := bind_ok_inv h
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases ok_inj h
      exact .off hidle
    · simp only [↓reduceIte] at h
      cases ok_inj h
      exact .on hidle
  · intro h
    cases h with
    | on idle_ok => simp only [idle_ok, bind_ok, ↓reduceIte]
    | off idle_ok => simp only [idle_ok, bind_ok, Bool.false_eq_true, ↓reduceIte]

/-- Reading a run of `arrive.Conn.advance_una_inner`. -/
theorem advance_una_inner_to_run {self out : conn.Conn B E} {ack : U64}
    {stamps : Option (U32 × U32)} {eceBlock : Bool}
    (h : arrive.Conn.advance_una_inner iR iM eR eM self ack stamps eceBlock = ok out) :
    AdvanceUnaInnerRun iR iM eR eM self ack stamps eceBlock out := by
  rw [advance_una_inner_body] at h
  unfold body at h
  obtain ⟨issNext, hiss, h⟩ := bind_ok_inv h
  obtain ⟨textStart, hts, h⟩ := bind_ok_inv h
  obtain ⟨textEnd, hte, h⟩ := bind_ok_inv h
  obtain ⟨acked, hacked, h⟩ := bind_ok_inv h
  obtain ⟨sendBuf, hbuf, h⟩ := bind_ok_inv h
  obtain ⟨acknowledged, flightAck, h⟩ := bind_ok_inv h
  obtain ⟨self1, hedge, h⟩ := bind_ok_inv h
  obtain ⟨self2, hcong, h⟩ := bind_ok_inv h
  have bufStep := (bufBody_iff iR iM self acked sendBuf).mp hbuf
  have edgeStep :=
    (edgeBody_iff iR iM eR eM (advanceUnaFlight self acknowledged) issNext ack sendBuf self1).mp hedge
  have congStep :=
    (congBody_iff iR iM eR eM self self1 ack acked stamps eceBlock self2).mp hcong
  by_cases hmax : ack >= self2.incarnation.send.max
  · simp only [hmax, ↓reduceIte] at h
    exact .all_acked hiss hts hte hacked bufStep flightAck edgeStep congStep hmax
      ((allAckedTimerBody_iff iR iM eR eM self2 out).mp h)
  · simp only [hmax, ↓reduceIte] at h
    obtain ⟨rto, hrto, h⟩ := bind_ok_inv h
    obtain ⟨self3, htimer, hidle⟩ := bind_ok_inv h
    exact .in_flight hiss hts hte hacked bufStep flightAck edgeStep congStep (Nat.lt_of_not_le hmax) hrto
      ((inFlightTimerBody_iff iR iM eR eM self2
        (core.num.U64.saturating_add self2.now rto) self3).mp htimer)
      ((idleBody_iff iR iM eR eM self3 out).mp hidle)

/-- Executing `arrive.Conn.advance_una_inner` from a run. -/
theorem advance_una_inner_of_run {self out : conn.Conn B E} {ack : U64}
    {stamps : Option (U32 × U32)} {eceBlock : Bool}
    (run : AdvanceUnaInnerRun iR iM eR eM self ack stamps eceBlock out) :
    arrive.Conn.advance_una_inner iR iM eR eM self ack stamps eceBlock = ok out := by
  rw [advance_una_inner_body]
  unfold body
  match run with
  | .all_acked (issNext := issNext) (acked := acked) (sendBuf := sendBuf)
      (self1 := self1) (self2 := self2)
      (iss_next_ok := hiss) (text_start_ok := hts) (text_end_ok := hte)
      (acked_ok := hacked) (buf_step := hbuf) (acknowledged := acknowledged)
      (flight_ack := flightAck) (edge_step := hedge) (cong_step := hcong)
      (reached_max := hmax) (timer_step := htimer) =>
    have hge : ack >= self2.incarnation.send.max := hmax
    rw [hiss, bind_ok, hts, bind_ok, hte, bind_ok, hacked, bind_ok]
    rw [(bufBody_iff iR iM self acked sendBuf).mpr hbuf, bind_ok]
    rw [flightAck, bind_ok]
    rw [(edgeBody_iff iR iM eR eM (advanceUnaFlight self acknowledged) issNext ack sendBuf self1).mpr
      hedge, bind_ok]
    rw [(congBody_iff iR iM eR eM self self1 ack acked stamps eceBlock self2).mpr hcong, bind_ok]
    simp only [hge, ↓reduceIte]
    exact (allAckedTimerBody_iff iR iM eR eM self2 out).mpr htimer
  | .in_flight (issNext := issNext) (acked := acked) (rto := rto) (sendBuf := sendBuf)
      (self1 := self1) (self2 := self2) (self3 := self3)
      (iss_next_ok := hiss) (text_start_ok := hts) (text_end_ok := hte)
      (acked_ok := hacked) (buf_step := hbuf) (acknowledged := acknowledged)
      (flight_ack := flightAck) (edge_step := hedge) (cong_step := hcong)
      (below_max := hbelow) (rto_ok := hrto) (timer_step := htimer) (idle_step := hidle) =>
    have hnot : ¬ (ack >= self2.incarnation.send.max) := Nat.not_le_of_gt hbelow
    rw [hiss, bind_ok, hts, bind_ok, hte, bind_ok, hacked, bind_ok]
    rw [(bufBody_iff iR iM self acked sendBuf).mpr hbuf, bind_ok]
    rw [flightAck, bind_ok]
    rw [(edgeBody_iff iR iM eR eM (advanceUnaFlight self acknowledged) issNext ack sendBuf self1).mpr
      hedge, bind_ok]
    rw [(congBody_iff iR iM eR eM self self1 ack acked stamps eceBlock self2).mpr hcong, bind_ok]
    simp only [hnot, ↓reduceIte, hrto, bind_ok]
    rw [(inFlightTimerBody_iff iR iM eR eM self2
      (core.num.U64.saturating_add self2.now rto) self3).mpr htimer, bind_ok]
    exact (idleBody_iff iR iM eR eM self3 out).mpr hidle

/-- The effect lemma of `Conn::advance_una_inner`. -/
theorem advance_una_inner_effect (self : conn.Conn B E) (ack : U64)
    (stamps : Option (U32 × U32)) (eceBlock : Bool) (out : conn.Conn B E) :
    arrive.Conn.advance_una_inner iR iM eR eM self ack stamps eceBlock = ok out ↔
      AdvanceUnaInnerRun iR iM eR eM self ack stamps eceBlock out :=
  ⟨advance_una_inner_to_run iR iM eR eM, advance_una_inner_of_run iR iM eR eM⟩

end TcpEffect

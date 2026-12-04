import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Recovery.R1
import TcpLayer.Inv.TopInv
import TcpLayer.Lemmas.Handshake.Tick.Trace
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Quiet
import TcpLayer.Lemmas.Data.Proc.RetransObs
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs.End
import TcpLayer.Lemmas.Row.Recovery.FastGate.Frames
import TcpLayer.Lemmas.Row.Recovery.Retx
import TcpLayer.Lemmas.Row.Recovery.Round
import TcpLayer.Lemmas.Row.Sack.Merge
import TcpLayer.Lemmas.Row.IdleProbeFar
/-! # Loss-recovery facts of a live row (`RowRecovery`)

A second row invariant, carried next to `RowMatchesInc`: the native NewReno
`recover` against the spec's `newRenoRecoveryEnd`, the native Limited
Transmit count against `limitedSent`, and the native retransmission clock and
count against the spec's ordinary RTO origin (`ordinaryRtoStallSince`) and its
counted expiries (`retransmissionTimeouts`).

The module also has the log facts every producer needs: appending entries
that are no protocol event, no timeout, no lower-layer deferral and no loss
detection (`Quiet`) leaves all of these spec functions unchanged, so a step
that keeps the read row fields and appends only such entries keeps the record
(`RowRecovery.append_quiet`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowRecovery

/-- A row part kept by a step: as `rr_keep`, or rewritten by equations in context. -/
macro "iw_keep" : tactic =>
  `(tactic| first
    | rfl
    | assumption
    | (subst_vars; rfl)
    | (simp only [*, conn.Conn.send, conn.Conn.state, conn.Conn.congestion, conn.Conn.send_cold,
        conn.Conn.cold_mask]; done)
    | (rw [‹(_ : conn.Conn _ _) = _›]; done))

/-- `HasFourTuple row'.state → HasFourTuple row.state` at a step. -/
macro "iw_four" : tactic =>
  `(tactic| first
    | exact id
    | assumption
    | (intro f; subst_vars; exact f)
    | (intro f; simp only [*, conn.Conn.state] at f ⊢; exact f)
    | (intro f; rw [‹(_ : conn.Conn _ _) = _›] at f; exact f))

/-- `IwCount row inc → IwCount row' inc` at a step that keeps every row part `IwCount` reads. -/
macro "iw_row" : tactic =>
  `(tactic| exact fun h => TcpLayerTopRowIwCount.IwCount.of_same h (by iw_four)
    (by iw_keep) (by iw_keep) (by iw_keep) (by iw_keep) (by iw_keep) (by iw_keep) (by iw_keep)
    (by iw_keep) (by iw_keep) (by iw_keep) (TcpLayerTopRowIwCount.IwLogKept.rfl _))

/-- `LtCredit row inc → LtCredit row' inc` at a step that keeps the credit. -/
macro "lt_row" : tactic =>
  `(tactic| exact fun h => TcpLayerTopRowIwCount.LtCredit.of_same h (by iw_four) (by iw_keep)
    (TcpLayerTopRowIwCount.LtLogKept.rfl _))

/-- An entry after entry `i` of the log that settles Karn's rule for a send at `i` (RFC 6298
section 3): an RTT sample, a loss detection, a retransmission timeout, or a send that
retransmits an outstanding position. -/
def KarnEv (a : Agreed) (tr : List (Entry Msg)) (i : Nat) : Prop :=
  (∃ k t r, i < k ∧ k < tr.length ∧ tr[k]? = some (.rtt t r)) ∨
  (∃ k e, i < k ∧ k < tr.length ∧ tr[k]? = some e ∧
    match e with
    | .lossDetected _ _ | .timerExpired _ => True
    | .sent z _ => ∃ y', retransmits a (proj (tr.take k)) z.seg y' = true
    | _ => False)

/-- Karn's algorithm with Timestamps off (RFC 6298 section 3, `output.rs` `sent_karn`,
`arrive.rs` `sample_karn`): a once-sent stream send that occupies sequence space and has no
RTT sample, loss, timeout or retransmission after it in the log was sent while the marker
times a segment, at or after the timed send. So the marker is active, and of the outstanding
positions below the marker's end the send occupies only ones of the timed segment: then it
also occupies the timed segment's last octet. (The timed send is named by its log history,
not by its clock and 32-bit position: more than 2^32 octets can go at one clock value.) -/
def KarnUnsampled {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  HasFourTuple row.state → row.agreed.stamps = .Off →
    ∀ i s n, (entries inc.log)[i]? = some (.sent s n) →
      streamSend inc.agreed (proj ((entries inc.log).take i)) s.seg = true →
      sentOnce inc.agreed (entries inc.log) i s →
      0 < s.seg.segLen →
      ¬ KarnEv inc.agreed (entries inc.log) i →
      row.karn.active = true ∧
      ∀ y : Nat, row.send.una.val ≤ y → y < row.send.max.val →
        occupies s.seg (UInt32.ofNat y) = true → y < row.karn.seq.val →
        occupies s.seg (UInt32.ofNat (row.karn.seq.val - 1)) = true

/-- The native RTT estimator contains the spec's estimate after the log (RFC 6298 section 2). -/
def RtoEst {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  HasFourTuple row.state →
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp row.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate

/-- The time of the log's last segment with text, if any (RFC 5681 section 4.1: "has not
sent data in an interval exceeding the retransmission timeout"), as `IdleRestartOk` reads
it. -/
def lastTextSendAt (tr : List (Entry Msg)) : Option Nat :=
  ((txs (proj tr)).filter (fun t => !t.seg.data.isEmpty)).getLast?.map (·.t)

/-- The native `last_send` is no earlier than the log's last segment with text: a hand-off of
a segment with text (emitted, or reported unsent) writes the clock to `last_send`. -/
def LastSendLe {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  HasFourTuple row.state → ∀ t0, lastTextSendAt (entries inc.log) = some t0 →
    t0 ≤ row.incarnation.last_send.val

/-- The deferred first-handoff facts of the row `row` against its incarnation
`inc`, which a retransmission tick on an idle row reads.

* `unheld_deferred`: with nothing outstanding and no ECN hold, an armed
  retransmission timer of a live row (not CLOSED, LISTEN or TIME-WAIT) belongs
  to a first segment still held by the layer below (`FirstHandoff.Deferred`).
* `flight_no_handoff`, `non_live_no_handoff`, `fin_acked_no_handoff`: no hand-off
  is pending with data outstanding, in a CLOSED, LISTEN or TIME-WAIT row, or once
  our FIN is acknowledged (FIN-WAIT-2).
* `syn_prefix_sync`: the deferred origin after every prefix of the log is a
  SYN origin exactly while our SYN is unacknowledged after that prefix.
* `idle_probe_sync`: while a hand-off waits, the deferred origin's probe clock
  is the native `probe_since` in the zero-window regime (`seq.FAR` read as no
  clock) and none outside it, or the origin started at the clock's last value
  (`seq.FAR`): then the native retransmission deadline saturated to `seq.FAR`
  (`now.saturating_add`), so no timer can read the clock.
* `idle_probe_far`: with nothing outstanding, a zero window and no hand-off
  pending, or with our SYN unacknowledged, the probe clock is off
  (`IdleProbeFar`). -/
structure DeferredOriginRowInv {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop where
  unheld_deferred :
    row.state ≠ .Closed → row.state ≠ .Listen → row.state ≠ .TimeWait →
    row.send.una = row.send.max → row.timers.retransmit ≠ seq.FAR →
    row.ecn.timer_hold = false → row.retrans.first_handoff = .Deferred
  flight_no_handoff :
    row.send.una.val < row.send.max.val → row.retrans.first_handoff = .None
  non_live_no_handoff :
    (row.state = .Closed ∨ row.state = .Listen ∨ row.state = .TimeWait) →
    row.retrans.first_handoff = .None
  fin_acked_no_handoff :
    row.state = .FinWait2 → row.retrans.first_handoff = .None
  syn_prefix_sync :
    ∀ pre, pre <+: entries inc.log → ∀ o, deferredRtoOrigin inc.agreed pre = some o →
      o.syn = !(sndState inc.agreed (proj pre)).synAcked
  idle_probe_sync :
    HasFourTuple row.state → row.send.una = row.send.max →
    row.retrans.first_handoff = .Deferred →
    ∀ o, deferredRtoOrigin inc.agreed (entries inc.log) = some o →
      o.probe = (if row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 then
        if row.retrans.probe_since = seq.FAR then none else some row.retrans.probe_since.val
        else none) ∨
      (o.probe = some seq.FAR.val ∧ row.retrans.probe_since = seq.FAR ∧
        row.timers.retransmit = seq.FAR)
  idle_probe_far : IdleProbeFar row

/-- The probe clock of a waiting hand-off whose retransmission timer is armed. -/
theorem DeferredOriginRowInv.probe {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : DeferredOriginRowInv row inc) (four : HasFourTuple row.state)
    (idle : row.send.una = row.send.max) (held : row.retrans.first_handoff = .Deferred)
    (armed : row.timers.retransmit ≠ seq.FAR) :
    ∀ o, deferredRtoOrigin inc.agreed (entries inc.log) = some o →
      o.probe = (if row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 then
        if row.retrans.probe_since = seq.FAR then none else some row.retrans.probe_since.val
        else none) := by
  intro o ho
  rcases h.idle_probe_sync four idle held o ho with typed | ⟨_, _, far⟩
  · exact typed
  · exact absurd far armed

/-- A stall clock at the clock's last value (`retry_since = seq.FAR`, written by
`retry_since := now` at `now = u64::MAX`) has no retransmission timer armed: an
arrival at that clock first fires every armed timer (`tick_row_for_take`), and
every arm at that clock saturates to `seq.FAR` (`now.saturating_add`,
`retry_since.saturating_add`). -/
def UnaSinceFar {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  HasFourTuple row.state →
    (row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred) →
    row.retrans.retry_since = seq.FAR → row.timers.retransmit = seq.FAR

theorem UnaSinceFar.of_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn} (h : UnaSinceFar row)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (una : row'.send.una = row.send.una) (smax : row'.send.max = row.send.max)
    (handoff : row'.retrans.first_handoff = row.retrans.first_handoff)
    (since : row'.retrans.retry_since = row.retrans.retry_since)
    (retransmit : row'.timers.retransmit = row.timers.retransmit) : UnaSinceFar row' := by
  intro hf hcase hs
  rw [retransmit]; rw [una, smax, handoff] at hcase; rw [since] at hs
  exact h (four hf) hcase hs

/-- A row with no retransmission timer armed. -/
theorem UnaSinceFar.of_disarmed {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (h : row.timers.retransmit = seq.FAR) : UnaSinceFar row := fun _ _ _ => h

/-- A row whose stall clock is a time before the clock's last value. -/
theorem UnaSinceFar.of_since_ne {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (h : row.retrans.retry_since ≠ seq.FAR) : UnaSinceFar row := fun _ _ hs => absurd hs h

/-- A row that keeps its stall clock, with an armed timer before (the tick that
fired it): the stall clock was not at the clock's last value. -/
theorem UnaSinceFar.of_armed {Bf Rn : Type} {row row' : conn.Conn Bf Rn} (h : UnaSinceFar row)
    (four : HasFourTuple row.state)
    (stall : row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred)
    (armed : row.timers.retransmit ≠ seq.FAR)
    (since : row'.retrans.retry_since = row.retrans.retry_since) : UnaSinceFar row' :=
  UnaSinceFar.of_since_ne (by rw [since]; exact fun hs => armed (h four stall hs))

/-- The flight coverage behind the RFC 5681 section 4.3 budget ("half the number of
outstanding segments when the loss was detected"): every outstanding data octet `k`
(lifted, SND.UNA =< k < SND.MAX, not the SYN at ISS and not the FIN) lies in a stream
send of the log that starts at `σ` (lifted), within its occupied positions and within
the first `largest_flight_segment` of them. `output.rs` `Conn::sent` raises
`largest_flight_segment` to every send's text; only a full ACK (nothing outstanding)
clears it. -/
def FlightCover {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  HasFourTuple row.state → ∀ k : Nat, row.send.una.val ≤ k → k < row.send.max.val →
    k ≠ row.send.iss.val → (∀ p, row.send.fin = .Sent p → k ≠ p.val) →
    ∃ i s n σ, (entries inc.log)[i]? = some (.sent s n) ∧
      streamSend inc.agreed (proj ((entries inc.log).take i)) s.seg = true ∧
      s.seg.header.seq = UInt32.ofNat σ ∧ σ ≤ k ∧ k < σ + s.seg.segLen ∧
      k < σ + row.send_cold.largest_flight_segment.val

/-- The lifted outstanding interval agrees with the retransmission log at
every position that can become SND.UNA on a later acknowledgment and that the
log still has outstanding: a position was resent by a retransmission timer in
its current outstanding run exactly when it is below the native
`timer_resent_end` (RFC 5681 section 3.1). With the row matched to the log
(`RowMatchesInc`) every lifted position is outstanding, which gives
`TcpLayerTopTimersTickRtoOk.TimerResentRange`. -/
def ResentRange {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  ∀ pos, row.send.una.val ≤ pos → pos < row.send.max.val →
    outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat pos) = true →
    (timerResentPosition inc.agreed (entries inc.log) (UInt32.ofNat pos)).2 =
      decide (pos < row.send_cold.timer_resent_end.val)

/-- The timer-resent record of a row with a four-tuple: the timer-resent range
(`ResentRange`); the native `timer_resent_end` at or below SND.MAX (a send
moves it to at most the old SND.MAX, `output.rs` `sent`), and zero while the SYN
has not gone (OPEN and the incarnation start from `SendCold::EMPTY`, and only a
send moves it), so seating the ISS keeps it below SND.MAX; the spec's timeout bit
of `timerResentPosition` on exactly when the native row is in timeout recovery;
and timeout recovery only with data outstanding (any ACK of new data ends it). -/
def ResentSync {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  HasFourTuple row.state →
    ResentRange row inc ∧ row.send_cold.timer_resent_end.val ≤ row.send.max.val ∧
    (row.send.max = row.send.iss → row.send_cold.timer_resent_end.val = 0) ∧
    ((timerResentPosition inc.agreed (entries inc.log) 0).1 = true ↔
      row.congestion.recovery = .Timeout) ∧
    (row.congestion.recovery = .Timeout → row.send.una.val < row.send.max.val)

/-- A row without a four-tuple. -/
theorem ResentSync.of_not_four {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ HasFourTuple row.state) : ResentSync row inc := fun f => absurd f h

/-- The record carries over to a row and log that keep every part it reads. -/
theorem ResentSync.of_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : ResentSync row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (iss : row'.send.iss = row.send.iss)
    (una : row'.send.una = row.send.una) (smax : row'.send.max = row.send.max)
    (resentEnd : row'.send_cold.timer_resent_end = row.send_cold.timer_resent_end)
    (recovery : row'.congestion.recovery = row.congestion.recovery)
    (positions : ∀ y, timerResentPosition inc'.agreed (entries inc'.log) y =
      timerResentPosition inc.agreed (entries inc.log) y)
    (outst : ∀ y, outstanding (sndState inc'.agreed inc'.proto) y =
      outstanding (sndState inc.agreed inc.proto) y) :
    ResentSync row' inc' := by
  intro hf
  obtain ⟨range, bound, unsent, bit, flight⟩ := h (four hf)
  refine ⟨fun pos start finish live => ?_, ?_, ?_, ?_, ?_⟩
  · rw [positions, resentEnd]
    rw [una] at start
    rw [smax] at finish
    rw [outst] at live
    exact range pos start finish live
  · rw [resentEnd, smax]; exact bound
  · rw [resentEnd, smax, iss]; exact unsent
  · rw [positions, recovery]; exact bit
  · rw [recovery, una, smax]; exact flight

/-- A row with nothing outstanding, the native end at or below SND.MAX, the
timeout bit off and no timeout recovery. -/
theorem ResentSync.of_idle {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (idle : row.send.max.val ≤ row.send.una.val)
    (bound : row.send_cold.timer_resent_end.val ≤ row.send.max.val)
    (unsent : row.send.max = row.send.iss → row.send_cold.timer_resent_end.val = 0)
    (bit : (timerResentPosition inc.agreed (entries inc.log) 0).1 = false)
    (recovery : row.congestion.recovery ≠ .Timeout) : ResentSync row inc :=
  fun _ => ⟨fun pos start finish _ => absurd (Nat.lt_of_le_of_lt start finish) (by omega), bound,
    unsent, Iff.intro (fun on => by
      rw [bit] at on
      cases on) (fun t => absurd t recovery),
    fun t => absurd t recovery⟩

/-- A fresh row: nothing outstanding, the native end zero (`SendCold::EMPTY`),
the timeout bit off and no timeout recovery. -/
theorem ResentSync.of_fresh {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (idle : row.send.max.val ≤ row.send.una.val)
    (zero : row.send_cold.timer_resent_end.val = 0)
    (bit : (timerResentPosition inc.agreed (entries inc.log) 0).1 = false)
    (recovery : row.congestion.recovery ≠ .Timeout) : ResentSync row inc :=
  ResentSync.of_idle idle (by rw [zero]; exact Nat.zero_le _) (fun _ => zero) bit recovery

/-- A step that leaves nothing outstanding and keeps the native recovery state
of a row that had nothing outstanding, with the timeout bit unchanged. -/
theorem ResentSync.not_timeout {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ResentSync row inc) (four : HasFourTuple row.state)
    (idle : row.send.max.val ≤ row.send.una.val) : row.congestion.recovery ≠ .Timeout :=
  fun t => absurd ((h four).2.2.2.2 t) (by omega)

/-- The timeout bit of a row with nothing outstanding is off. -/
theorem ResentSync.bit_off {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ResentSync row inc) (four : HasFourTuple row.state)
    (idle : row.send.max.val ≤ row.send.una.val) :
    (timerResentPosition inc.agreed (entries inc.log) 0).1 = false := by
  cases hb : (timerResentPosition inc.agreed (entries inc.log) 0).1
  · rfl
  · exact absurd ((h four).2.2.2.1.mp hb) (h.not_timeout four idle)

/-- **Seating the ISS** (`seat_syn_iss`) on a row whose SYN has not gone: SND.UNA,
SND.MAX and the ISS move together to the new start, the native end is still
zero, the log and the recovery state are kept. -/
theorem ResentSync.seat {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ResentSync row inc) (four : HasFourTuple row.state)
    (unsent : row.send.max = row.send.iss) (idle : row.send.una = row.send.max)
    (una : row'.send.una = row'.send.max)
    (resentEnd : row'.send_cold.timer_resent_end = row.send_cold.timer_resent_end)
    (recovery : row'.congestion.recovery = row.congestion.recovery) : ResentSync row' inc :=
  have zero : row.send_cold.timer_resent_end.val = 0 := (h four).2.2.1 unsent
  have notT := h.not_timeout four (Nat.le_of_eq (congrArg UScalar.val idle.symm))
  have bit := h.bit_off four (Nat.le_of_eq (congrArg UScalar.val idle.symm))
  ResentSync.of_fresh (Nat.le_of_eq (congrArg UScalar.val una.symm))
    (by rw [resentEnd]; exact zero) bit (by rw [recovery]; exact notT)

/-- With nothing outstanding the spec counts no duplicate ACK (RFC 5681 section 2: a duplicate
ACK needs "outstanding data"; the count restarts at an ACK of new data and at a timeout). The
native row counts a duplicate only with data outstanding and resets the count at an ACK that
advances SND.UNA, so with SND.UNA = SND.MAX the count is zero. -/
def DupIdle {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  HasFourTuple row.state → row.send.una = row.send.max → dupAcks inc.agreed (entries inc.log) = 0

theorem dupIdle_of_not_four {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ HasFourTuple row.state) : DupIdle row inc := fun four => absurd four h

theorem dupIdle_of_zero {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : dupAcks inc.agreed (entries inc.log) = 0) : DupIdle row inc := fun _ _ => h

theorem dupIdle_of_flight {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.send.una ≠ row.send.max) : DupIdle row inc := fun _ e => absurd e h

/-- **The frame.** SND.UNA and SND.MAX kept and the count kept (or restarted). -/
theorem DupIdle.of_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : DupIdle row inc) (four : HasFourTuple row'.state → HasFourTuple row.state)
    (una : row'.send.una = row.send.una) (smax : row'.send.max = row.send.max)
    (dup : dupAcks inc'.agreed (entries inc'.log) = dupAcks inc.agreed (entries inc.log) ∨
      dupAcks inc'.agreed (entries inc'.log) = 0) : DupIdle row' inc' := by
  intro hf hu
  rcases dup with e | e
  · rw [e]; rw [una, smax] at hu; exact h (four hf) hu
  · exact e

/-- The go-back-N cover after a retransmission timeout (RFC 5681 section 3.1, RFC 6298
section 5.4, RFC 6675 section 5.1): for a timeout that expired with data outstanding and no
processed segment with a SACK option since, while SND.NXT is below SND.MAX, every lifted
position from SND.UNA to SND.NXT was taken by a stream send after that timeout.
`output.rs` `retransmit_timeout` pulls SND.NXT back to SND.UNA (to the ISS for the SYN) and
clears the scoreboard; `sent` moves SND.NXT to the end of a send that starts at or below it
(a resend from the scoreboard can start above it only with a SACK block since the timeout);
an ACK past SND.NXT moves SND.NXT to SND.UNA; a refused send moves SND.NXT to SND.MAX. -/
def GoBackCover {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  HasFourTuple row.state → row.send.next.val < row.send.max.val →
    ∀ i t, (entries inc.log)[i]? = some (.timerExpired t) →
      earliestOutstanding inc.agreed (proj ((entries inc.log).take i)) ≠ none →
      (∀ k r m, i < k → (entries inc.log)[k]? = some (.received r m) →
        r.d.action = .process → r.seg.sackValues = []) →
      ∀ z, row.send.una.val ≤ z → z < row.send.next.val →
        ∃ k s n, i < k ∧ (entries inc.log)[k]? = some (.sent s n) ∧
          streamSend inc.agreed (proj ((entries inc.log).take k)) s.seg = true ∧
          occupies s.seg (UInt32.ofNat z) = true

theorem GoBackCover.of_not_four {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ HasFourTuple row.state) : GoBackCover row inc := fun f => absurd f h

/-- SND.NXT at or below SND.UNA (after a timeout's rewind, an open or a crossing SYN):
nothing to cover. -/
theorem GoBackCover.of_caught {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.send.next.val ≤ row.send.una.val) : GoBackCover row inc :=
  fun _ _ _ _ _ _ _ _ lo hi => absurd (Nat.lt_of_le_of_lt lo hi) (Nat.not_lt.mpr h)

/-- SND.NXT at SND.MAX: nothing is being sent again. -/
theorem GoBackCover.of_full {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.send.max.val ≤ row.send.next.val) : GoBackCover row inc :=
  fun _ lt => absurd (Nat.lt_of_lt_of_le lt h) (Nat.lt_irrefl _)

/-- **The frame.** The log grows (with no new timeout that expired with data outstanding),
and wherever the new row has something to cover, the old row covered a range containing it:
SND.UNA did not go down, SND.NXT did not go up, and SND.NXT was below SND.MAX. -/
theorem GoBackCover.of_step {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : GoBackCover row inc)
    (range : HasFourTuple row'.state → row'.send.next.val < row'.send.max.val →
      row'.send.una.val < row'.send.next.val →
      HasFourTuple row.state ∧ row.send.next.val < row.send.max.val ∧
        row.send.una.val ≤ row'.send.una.val ∧ row'.send.next.val ≤ row.send.next.val)
    (agreed : inc'.agreed = inc.agreed)
    (log : ∃ es, entries inc'.log = entries inc.log ++ es)
    (fresh : ∀ j t, (entries inc.log).length ≤ j → (entries inc'.log)[j]? = some (.timerExpired t) →
      earliestOutstanding inc'.agreed (proj ((entries inc'.log).take j)) = none) :
    GoBackCover row' inc' := by
  intro hf hlt i t hi hout hsack z hz1 hz2
  obtain ⟨es, hlog⟩ := log
  obtain ⟨hf0, hlt0, huna, hnext⟩ := range hf hlt (Nat.lt_of_le_of_lt hz1 hz2)
  have hilt : i < (entries inc.log).length := by
    by_contra hge
    exact hout (fresh i t (Nat.le_of_not_lt hge) hi)
  have htake : ∀ j, j ≤ (entries inc.log).length →
      (entries inc'.log).take j = (entries inc.log).take j := by
    intro j hj; rw [hlog, List.take_append_of_le_length hj]
  have hget : ∀ j, j < (entries inc.log).length →
      (entries inc'.log)[j]? = (entries inc.log)[j]? := by
    intro j hj; rw [hlog, List.getElem?_append_left hj]
  rw [hget i hilt] at hi
  rw [htake i (Nat.le_of_lt hilt), agreed] at hout
  obtain ⟨k, s, n, hik, hk, hstream, hocc⟩ :=
    h hf0 hlt0 i t hi hout
      (fun k r m hik hk hact => by
        have hklt : k < (entries inc.log).length := (List.getElem?_eq_some_iff.mp hk).1
        exact hsack k r m hik (by rw [hget k hklt]; exact hk) hact)
      z (Nat.le_trans huna hz1) (Nat.lt_of_lt_of_le hz2 hnext)
  have hklt : k < (entries inc.log).length := (List.getElem?_eq_some_iff.mp hk).1
  exact ⟨k, s, n, hik, by rw [hget k hklt]; exact hk,
    by rw [agreed, htake k (Nat.le_of_lt hklt)]; exact hstream, hocc⟩

/-- The frame with no timeout among the new entries. -/
theorem GoBackCover.of_step_quiet {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : GoBackCover row inc)
    (range : HasFourTuple row'.state → row'.send.next.val < row'.send.max.val →
      row'.send.una.val < row'.send.next.val →
      HasFourTuple row.state ∧ row.send.next.val < row.send.max.val ∧
        row.send.una.val ≤ row'.send.una.val ∧ row'.send.next.val ≤ row.send.next.val)
    (agreed : inc'.agreed = inc.agreed) (es : List (Entry Msg))
    (log : entries inc'.log = entries inc.log ++ es)
    (quiet : ∀ e ∈ es, ∀ t, e ≠ .timerExpired t) :
    GoBackCover row' inc' :=
  h.of_step range agreed ⟨es, log⟩ (fun j t hj hjt => by
    exfalso
    rw [log, List.getElem?_append_right hj] at hjt
    exact quiet _ (List.mem_of_getElem? hjt) t rfl)

/-- The frame with the row's send sequence and four-tuple kept. -/
theorem GoBackCover.of_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : GoBackCover row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (send : row'.send = row.send)
    (agreed : inc'.agreed = inc.agreed) (es : List (Entry Msg))
    (log : entries inc'.log = entries inc.log ++ es)
    (quiet : ∀ e ∈ es, ∀ t, e ≠ .timerExpired t) :
    GoBackCover row' inc' :=
  h.of_step_quiet (fun hf hlt _ => ⟨four hf, by rw [← send]; exact hlt, by rw [send],
    by rw [send]⟩) agreed es log quiet

/-- **A send.** The old cover stays; when the send moves SND.NXT up, the new positions are
the send's own, provided some timeout with data outstanding and no SACK since needs them. -/
theorem GoBackCover.of_sent {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {tx : Tx} {more : SendMore}
    (h : GoBackCover row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (una : row.send.una.val ≤ row'.send.una.val)
    (max : row'.send.next.val < row'.send.max.val → row.send.next.val < row.send.max.val)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ [.sent tx more])
    (fresh : (∃ i t, (entries inc.log)[i]? = some (.timerExpired t) ∧
        earliestOutstanding inc.agreed (proj ((entries inc.log).take i)) ≠ none ∧
        ∀ k r m, i < k → (entries inc.log)[k]? = some (.received r m) →
          r.d.action = .process → r.seg.sackValues = []) →
      ∀ z, row.send.next.val ≤ z → z < row'.send.next.val →
        streamSend inc.agreed (proj (entries inc.log)) tx.seg = true ∧
        occupies tx.seg (UInt32.ofNat z) = true) :
    GoBackCover row' inc' := by
  intro hf hlt i t hi hout hsack z hz1 hz2
  have hget : ∀ j, j < (entries inc.log).length →
      (entries inc'.log)[j]? = (entries inc.log)[j]? := by
    intro j hj; rw [log, List.getElem?_append_left hj]
  have htake : ∀ j, j ≤ (entries inc.log).length →
      (entries inc'.log).take j = (entries inc.log).take j := by
    intro j hj; rw [log, List.take_append_of_le_length hj]
  have hilt : i < (entries inc.log).length := by
    have hlen : i < (entries inc'.log).length := (List.getElem?_eq_some_iff.mp hi).1
    rw [log, List.length_append, List.length_singleton] at hlen
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlen with h' | h'
    · exact h'
    · subst h'
      rw [log, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hi
      cases hi
  rw [hget i hilt] at hi
  rw [htake i (Nat.le_of_lt hilt), agreed] at hout
  have hsack0 : ∀ k r m, i < k → (entries inc.log)[k]? = some (.received r m) →
      r.d.action = .process → r.seg.sackValues = [] := fun k r m hik hk hact => by
    have hklt : k < (entries inc.log).length := (List.getElem?_eq_some_iff.mp hk).1
    exact hsack k r m hik (by rw [hget k hklt]; exact hk) hact
  by_cases hold : z < row.send.next.val
  · obtain ⟨k, s, n, hik, hk, hstream, hocc⟩ :=
      h (four hf) (max hlt) i t hi hout hsack0 z (Nat.le_trans una hz1) hold
    have hklt : k < (entries inc.log).length := (List.getElem?_eq_some_iff.mp hk).1
    exact ⟨k, s, n, hik, by rw [hget k hklt]; exact hk,
      by rw [agreed, htake k (Nat.le_of_lt hklt)]; exact hstream, hocc⟩
  · obtain ⟨hstream, hocc⟩ := fresh ⟨i, t, hi, hout, hsack0⟩ z (Nat.le_of_not_lt hold) hz2
    refine ⟨(entries inc.log).length, tx, more, hilt, ?_, ?_, hocc⟩
    · rw [log]; simp
    · rw [agreed, htake _ (Nat.le_refl _), List.take_length]; exact hstream

/-- The positions still owed again after a rewind (RFC 5681 section 3.1 go-back-N, RFC 9293
section 3.5): every lifted position from SND.NXT to SND.MAX was outstanding when a
retransmission timer expired with data outstanding and has not been taken by a stream send
since, or it is the ISS rewound by a crossing SYN (the peer's SYN is in the log) before this
side sent any <SYN,ACK> (positions below SND.UNA are not outstanding and need no reason).
`retransmit_timeout` sets SND.NXT := SND.UNA (the ISS for the SYN) with every position up
to SND.MAX outstanding; a crossing SYN in SYN-SENT sets SND.NXT := ISS with only our SYN
outstanding; every other step moves SND.NXT up or to SND.MAX, and a send moves it past
every position it takes. -/
def GoBackPending {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  HasFourTuple row.state →
    ∀ z, row.send.next.val ≤ z → row.send.una.val ≤ z → z < row.send.max.val →
      (∃ k t, (entries inc.log)[k]? = some (.timerExpired t) ∧
        earliestOutstanding inc.agreed (proj ((entries inc.log).take k)) ≠ none ∧
        outstanding (sndState inc.agreed (proj ((entries inc.log).take k))) (UInt32.ofNat z) = true ∧
        ∀ j s n, k < j → (entries inc.log)[j]? = some (.sent s n) →
          occupies s.seg (UInt32.ofNat z) = false ∨
            streamSend inc.agreed (proj ((entries inc.log).take j)) s.seg = false) ∨
      (z = row.send.iss.val ∧ (ourSyns inc.proto).any (·.isSynAck) = false ∧
        (peerSyn inc.proto).isSome = true)

/-- The peer's SYN stays in a log that grows. -/
theorem peerSyn_isSome_append {tr es : List (Entry Msg)}
    (h : (peerSyn (proj tr)).isSome = true) : (peerSyn (proj (tr ++ es))).isSome = true := by
  have hp : proj (tr ++ es) = proj tr ++ proj es := by
    unfold proj; rw [List.filterMap_append]
  unfold peerSyn rxs at h ⊢
  rw [hp, List.filterMap_append, List.find?_append]
  cases hf : (List.filterMap Event.rx? (proj tr)).find?
      (fun r => r.seg.isSyn && r.d.action == .process) with
  | none => rw [hf] at h; cases h
  | some r => rfl

theorem GoBackPending.of_not_four {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ HasFourTuple row.state) : GoBackPending row inc := fun f => absurd f h

/-- SND.NXT at SND.MAX: nothing is owed again. -/
theorem GoBackPending.of_full {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.send.max.val ≤ row.send.next.val) : GoBackPending row inc :=
  fun _ _ lo _ hi => absurd (Nat.lt_of_le_of_lt lo hi) (Nat.not_lt.mpr h)

/-- Nothing outstanding: nothing is owed again. -/
theorem GoBackPending.of_idle {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.send.max.val ≤ row.send.una.val) : GoBackPending row inc :=
  fun _ _ _ lo hi => absurd (Nat.lt_of_le_of_lt lo hi) (Nat.not_lt.mpr h)

/-- **The frame.** The log grows with no send that takes a position of the new range, the
new range lies within the old one, ISS is kept, and no <SYN,ACK> of ours is added. -/
theorem GoBackPending.of_step {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : GoBackPending row inc)
    (range : HasFourTuple row'.state → row'.send.next.val < row'.send.max.val →
      HasFourTuple row.state ∧ row.send.next.val ≤ row'.send.next.val ∧
        row'.send.max.val ≤ row.send.max.val ∧ row'.send.iss = row.send.iss ∧
        row.send.una.val ≤ row'.send.una.val)
    (agreed : inc'.agreed = inc.agreed) (es : List (Entry Msg))
    (log : entries inc'.log = entries inc.log ++ es)
    (quiet : ∀ e ∈ es, ∀ s n, e ≠ .sent s n)
    (syns : (ourSyns inc.proto).any (·.isSynAck) = false →
      (ourSyns inc'.proto).any (·.isSynAck) = false) :
    GoBackPending row' inc' := by
  intro hf z hz1 hzu hz2
  obtain ⟨hf0, hnext, hmax, hiss, huna⟩ := range hf (Nat.lt_of_le_of_lt hz1 hz2)
  have hget : ∀ j, j < (entries inc.log).length →
      (entries inc'.log)[j]? = (entries inc.log)[j]? := by
    intro j hj; rw [log, List.getElem?_append_left hj]
  have htake : ∀ j, j ≤ (entries inc.log).length →
      (entries inc'.log).take j = (entries inc.log).take j := by
    intro j hj; rw [log, List.take_append_of_le_length hj]
  rcases h hf0 z (Nat.le_trans hnext hz1) (Nat.le_trans huna hzu) (Nat.lt_of_lt_of_le hz2 hmax) with
    ⟨k, t, hk, hout, hpos, hno⟩ | ⟨hz, hsa, hps⟩
  · have hklt : k < (entries inc.log).length := (List.getElem?_eq_some_iff.mp hk).1
    refine Or.inl ⟨k, t, by rw [hget k hklt]; exact hk, by rw [agreed, htake k (Nat.le_of_lt hklt)]; exact hout,
      by rw [agreed, htake k (Nat.le_of_lt hklt)]; exact hpos, fun j s n hkj hj => ?_⟩
    by_cases hjlt : j < (entries inc.log).length
    · rw [hget j hjlt] at hj
      rw [agreed, htake j (Nat.le_of_lt hjlt)]
      exact hno j s n hkj hj
    · exfalso
      rw [log, List.getElem?_append_right (Nat.le_of_not_lt hjlt)] at hj
      exact quiet _ (List.mem_of_getElem? hj) s n rfl
  · exact Or.inr ⟨by rw [hiss]; exact hz, syns hsa, by
      show (peerSyn (proj (entries inc'.log))).isSome = true
      rw [log]; exact peerSyn_isSome_append hps⟩

/-- The frame across new entries whose sends are all <RST>s (no stream send). -/
theorem GoBackPending.of_step_rst {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : GoBackPending row inc)
    (range : HasFourTuple row'.state → row'.send.next.val < row'.send.max.val →
      HasFourTuple row.state ∧ row.send.next.val ≤ row'.send.next.val ∧
        row'.send.max.val ≤ row.send.max.val ∧ row'.send.iss = row.send.iss ∧
        row.send.una.val ≤ row'.send.una.val)
    (agreed : inc'.agreed = inc.agreed) (es : List (Entry Msg))
    (log : entries inc'.log = entries inc.log ++ es)
    (rst : ∀ e ∈ es, ∀ s n, e = .sent s n → s.seg.header.flags.rst = true)
    (syns : (ourSyns inc.proto).any (·.isSynAck) = false →
      (ourSyns inc'.proto).any (·.isSynAck) = false) :
    GoBackPending row' inc' := by
  intro hf z hz1 hzu hz2
  obtain ⟨hf0, hnext, hmax, hiss, huna⟩ := range hf (Nat.lt_of_le_of_lt hz1 hz2)
  have hget : ∀ j, j < (entries inc.log).length →
      (entries inc'.log)[j]? = (entries inc.log)[j]? := by
    intro j hj; rw [log, List.getElem?_append_left hj]
  have htake : ∀ j, j ≤ (entries inc.log).length →
      (entries inc'.log).take j = (entries inc.log).take j := by
    intro j hj; rw [log, List.take_append_of_le_length hj]
  rcases h hf0 z (Nat.le_trans hnext hz1) (Nat.le_trans huna hzu) (Nat.lt_of_lt_of_le hz2 hmax) with
    ⟨k, t, hk, hout, hpos, hno⟩ | ⟨hz, hsa, hps⟩
  · have hklt : k < (entries inc.log).length := (List.getElem?_eq_some_iff.mp hk).1
    refine Or.inl ⟨k, t, by rw [hget k hklt]; exact hk, by rw [agreed, htake k (Nat.le_of_lt hklt)]; exact hout,
      by rw [agreed, htake k (Nat.le_of_lt hklt)]; exact hpos, fun j s n hkj hj => ?_⟩
    by_cases hjlt : j < (entries inc.log).length
    · rw [hget j hjlt] at hj
      rw [agreed, htake j (Nat.le_of_lt hjlt)]
      exact hno j s n hkj hj
    · rw [log, List.getElem?_append_right (Nat.le_of_not_lt hjlt)] at hj
      have hr := rst _ (List.mem_of_getElem? hj) s n rfl
      refine Or.inr ?_
      unfold streamSend
      simp [hr]
  · exact Or.inr ⟨by rw [hiss]; exact hz, syns hsa, by
      show (peerSyn (proj (entries inc'.log))).isSome = true
      rw [log]; exact peerSyn_isSome_append hps⟩

/-- **A timeout's rewind.** Every position of the new range was outstanding when the timer
expired with data outstanding, and nothing after the expiry is a send. -/
theorem GoBackPending.of_timer {Bf Rn : Type} {row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {t : Nat} (es : List (Entry Msg))
    (log : entries inc'.log = entries inc.log ++ [.timerExpired t] ++ es)
    (quiet : ∀ e ∈ es, ∀ s n, e ≠ .sent s n)
    (fresh : HasFourTuple row'.state → ∀ z, row'.send.next.val ≤ z → row'.send.una.val ≤ z →
      z < row'.send.max.val →
      earliestOutstanding inc'.agreed (proj (entries inc.log)) ≠ none ∧
      outstanding (sndState inc'.agreed (proj (entries inc.log))) (UInt32.ofNat z) = true) :
    GoBackPending row' inc' := by
  intro hf z hz1 hzu hz2
  obtain ⟨hout, hpos⟩ := fresh hf z hz1 hzu hz2
  have hlen : (entries inc.log).length < (entries inc'.log).length := by
    rw [log]; simp
  have htake : (entries inc'.log).take (entries inc.log).length = entries inc.log := by
    rw [log, List.append_assoc, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  refine Or.inl ⟨(entries inc.log).length, t, ?_, by rw [htake]; exact hout,
    by rw [htake]; exact hpos, fun j s n hkj hj => ?_⟩
  · rw [log, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  · exfalso
    rw [log, List.append_assoc, List.getElem?_append_right (Nat.le_of_lt hkj)] at hj
    have hj' : ([Entry.timerExpired t] ++ es)[j - (entries inc.log).length]? = some (.sent s n) := hj
    rw [List.getElem?_append_right (by simp; omega)] at hj'
    exact quiet _ (List.mem_of_getElem? hj') s n rfl

/-- **A send.** Every position of the new range was in the old range and the send does not
take it; a crossing ISS left in the range keeps no <SYN,ACK> of ours. -/
theorem GoBackPending.of_sent {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {tx : Tx} {more : SendMore}
    (h : GoBackPending row inc)
    (range : HasFourTuple row'.state → ∀ z, row'.send.next.val ≤ z → row'.send.una.val ≤ z →
      z < row'.send.max.val →
      HasFourTuple row.state ∧ row.send.next.val ≤ z ∧ row.send.una.val ≤ z ∧ z < row.send.max.val ∧
        (occupies tx.seg (UInt32.ofNat z) = false ∨
          streamSend inc.agreed (proj (entries inc.log)) tx.seg = false) ∧
        (z = row.send.iss.val → (ourSyns inc.proto).any (·.isSynAck) = false →
          z = row'.send.iss.val ∧ (ourSyns inc'.proto).any (·.isSynAck) = false))
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ [.sent tx more]) :
    GoBackPending row' inc' := by
  intro hf z hz1 hzu hz2
  obtain ⟨hf0, hlo, hlu, hhi, hnot, hsyn⟩ := range hf z hz1 hzu hz2
  have hget : ∀ j, j < (entries inc.log).length →
      (entries inc'.log)[j]? = (entries inc.log)[j]? := by
    intro j hj; rw [log, List.getElem?_append_left hj]
  have htake : ∀ j, j ≤ (entries inc.log).length →
      (entries inc'.log).take j = (entries inc.log).take j := by
    intro j hj; rw [log, List.take_append_of_le_length hj]
  rcases h hf0 z hlo hlu hhi with ⟨k, t, hk, hout, hpos, hno⟩ | ⟨hz, hsa, hps⟩
  · have hklt : k < (entries inc.log).length := (List.getElem?_eq_some_iff.mp hk).1
    refine Or.inl ⟨k, t, by rw [hget k hklt]; exact hk, by rw [agreed, htake k (Nat.le_of_lt hklt)]; exact hout,
      by rw [agreed, htake k (Nat.le_of_lt hklt)]; exact hpos, fun j s n hkj hj => ?_⟩
    by_cases hjlt : j < (entries inc.log).length
    · rw [hget j hjlt] at hj
      rw [agreed, htake j (Nat.le_of_lt hjlt)]
      exact hno j s n hkj hj
    · have hjeq : j = (entries inc.log).length := by
        have := (List.getElem?_eq_some_iff.mp hj).1
        rw [log, List.length_append, List.length_singleton] at this
        omega
      subst hjeq
      rw [log, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hj
      have hsn : Entry.sent tx more = Entry.sent s n := Option.some.inj hj
      cases hsn
      rw [agreed, htake _ (Nat.le_refl _), List.take_length]
      exact hnot
  · exact Or.inr ⟨(hsyn hz hsa).1, (hsyn hz hsa).2, by
      show (peerSyn (proj (entries inc'.log))).isSome = true
      rw [log]; exact peerSyn_isSome_append hps⟩

/-- The frame with the row's send sequence and four-tuple kept and our segments unchanged. -/
theorem GoBackPending.of_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : GoBackPending row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (send : row'.send = row.send)
    (agreed : inc'.agreed = inc.agreed) (es : List (Entry Msg))
    (log : entries inc'.log = entries inc.log ++ es)
    (quiet : ∀ e ∈ es, ∀ s n, e ≠ .sent s n)
    (syns : ourSyns inc'.proto = ourSyns inc.proto) :
    GoBackPending row' inc' :=
  h.of_step (fun hf _ => ⟨four hf, Nat.le_of_eq (by rw [send]), Nat.le_of_eq (by rw [send]),
    by rw [send], Nat.le_of_eq (by rw [send])⟩) agreed es log quiet (fun hs => by rw [syns]; exact hs)

/-- Our segments are those of the protocol log's sends. -/
theorem ourSyns_of_txs {p q : List Event} (h : txs q = txs p) : ourSyns q = ourSyns p := by
  unfold ourSyns; rw [h]

/-- A lifted position between SND.UNA and SND.MAX, within one cycle, is in range. -/
theorem inRange32_lift {u z m : Nat} (h1 : u ≤ z) (h2 : z < m) (hw : m - u < 4294967296) :
    TcpProtoSpec.inRange32 (UInt32.ofNat u) (UInt32.ofNat m - UInt32.ofNat u).toNat
      (UInt32.ofNat z) = true := by
  have hm : (UInt32.ofNat m - UInt32.ofNat u).toNat = m - u := by
    rw [UInt32.toNat_sub]; simp only [UInt32.toNat_ofNat']; omega
  rw [TcpLayerAcceptable.inRange32_eq, hm, decide_eq_true_eq]
  simp only [UInt32.toNat_ofNat']
  omega

/-- A lifted position from SND.UNA to SND.MAX is outstanding in the spec's sending state when
that state's SND.UNA and SND.NXT are the lifted ones. -/
theorem outstanding_of_lift {a : Agreed} {p : List Event} {u m z : Nat}
    (hout : earliestOutstanding a p = some (UInt32.ofNat u))
    (hnxt : (sndState a p).nxt = UInt32.ofNat m)
    (h1 : u ≤ z) (h2 : z < m) (hw : m - u < 4294967296) :
    outstanding (sndState a p) (UInt32.ofNat z) = true := by
  unfold earliestOutstanding at hout
  unfold outstanding
  dsimp only at hout
  split at hout
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    have hu := Option.some.inj hout
    rw [hc.1, hu, hnxt]
    simpa using inRange32_lift h1 h2 hw
  · cases hout

/-- An idle row (SND.MAX at or below SND.UNA) covers nothing. -/
theorem GoBackCover.of_idle {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.send.max.val ≤ row.send.una.val) : GoBackCover row inc :=
  fun _ lt _ _ _ _ _ _ lo hi => by omega

/-- The loss-recovery facts of the live row `row` against its incarnation
`inc`.

* `newreno_sync`: once our SYN is sent, an active NewReno recovery end
  (RFC 6582 section 3.2, shared with the SACK RecoveryPoint) is the native
  `recover + 1`, with SND.UNA at or below it and it at or below SND.MAX; with
  no active end SND.UNA is past `recover + 1`.
* `limited_sync`: outside a loss episode and before a third duplicate ACK,
  the Limited Transmit octets the spec excludes from the loss threshold
  (RFC 5681 section 3.2 step 2) are at most the native `limited_sent`.
* `retrans_origin_sync`: with data outstanding, SND.UNA is the oldest RTO
  position, the native `retry_since` is its ordinary RTO origin, and the native
  retransmission count is the counted expiries of that stall, saturated.
* `rto_sync`: a post-RTO RecoveryPoint (RFC 6675 section 5.1) is the native
  `recover + 1`, and SND.UNA is still at or below `recover` (the point clears
  once SND.UNA reaches it).
* `handoff_sync`: with nothing outstanding, a first segment still held by
  the layer below (`FirstHandoff.Deferred`) is the spec's deferred RTO origin
  at SND.UNA, started at `retry_since` with the counted expiries as the native
  count; with no hand-off pending there is no deferred origin.
* `syn_resent_timeout`: a SYN-SENT row whose initial SYN was sent more than
  once is in timeout recovery, so the native window after the handshake is
  one segment (RFC 5681 section 3.1, RFC 6298 section 5.7).
* `karn_unsampled`: `KarnUnsampled`.
* `rto_est_sync`: `RtoEst`.
* `last_send_sync`: `LastSendLe`.
* `deferred_origin`: with a four-tuple, `DeferredOriginRowInv`.
* `una_since_far`: `UnaSinceFar`.
* `flight_cover`: `FlightCover`.
* `resent_sync`: `ResentSync`.
* `dup_idle`: `DupIdle`.
* `fast_gate`: `FastGate`.
* `go_back`: `GoBackCover`.
* `go_back_pending`: `GoBackPending`.
* `rxt_high`: `RxtHigh`.
* `lost_owed`: `LostFast`.
* `r1`: `R1Row`. -/
structure RowRecovery {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop where
  newreno_sync : HasFourTuple row.state → row.send.iss.val < row.send.max.val →
    (∀ e, newRenoRecoveryEnd inc.agreed (entries inc.log) = some e →
      e = UInt32.ofNat (row.congestion.recover.val + 1) ∧
      row.send.una.val ≤ row.congestion.recover.val + 1 ∧
      (row.congestion.recover.val + 1 ≤ row.send.max.val ∨
        (row.send.una.val = row.send.max.val ∧ row.congestion.recover.val = row.send.una.val ∧
          row.congestion.recovery ≠ .Fast))) ∧
    (newRenoRecoveryEnd inc.agreed (entries inc.log) = none →
      row.congestion.recover.val + 1 < row.send.una.val)
  limited_sync : HasFourTuple row.state → established inc.agreed inc.proto = true →
    (lossEpisode inc.agreed (entries inc.log)).1 = none →
    dupAcks inc.agreed (entries inc.log) < 3 →
    limitedSent inc.agreed (entries inc.log) ≤ row.send_cold.limited_sent.val
  retrans_origin_sync : HasFourTuple row.state → row.send.una.val < row.send.max.val →
    earliestRtoPosition inc.agreed (entries inc.log) = some (UInt32.ofNat row.send.una.val) ∧
    ordinaryRtoStallSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) =
      some row.retrans.retry_since.val ∧
    row.retrans.retransmissions.val =
      min (retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val))
        U8.max
  rto_sync : HasFourTuple row.state → row.send.iss.val < row.send.max.val →
    ∀ rp, rtoRecoveryPoint inc.agreed (entries inc.log) = some rp →
      rp = UInt32.ofNat (row.congestion.recover.val + 1) ∧
      row.send.una.val ≤ row.congestion.recover.val ∧
      row.congestion.recover.val + 1 ≤ row.send.max.val
  handoff_sync : HasFourTuple row.state → row.send.una = row.send.max →
    (row.retrans.first_handoff = .Deferred →
      ∃ o, deferredRtoOrigin inc.agreed (entries inc.log) = some o ∧
        o.seq = UInt32.ofNat row.send.una.val ∧ o.time = row.retrans.retry_since.val ∧
        earliestRtoPosition inc.agreed (entries inc.log) = some (UInt32.ofNat row.send.una.val) ∧
        row.retrans.retransmissions.val =
          min (retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val))
            U8.max) ∧
    (row.retrans.first_handoff = .None → deferredRtoOrigin inc.agreed (entries inc.log) = none)
  syn_resent_timeout : row.state = .SynSent →
    1 < ((ourSyns inc.proto).filter (·.isInitialSyn)).length →
    row.congestion.recovery = .Timeout
  karn_unsampled : KarnUnsampled row inc
  rto_est_sync : RtoEst row inc
  last_send_sync : LastSendLe row inc
  deferred_origin : HasFourTuple row.state → DeferredOriginRowInv row inc
  una_since_far : UnaSinceFar row
  flight_cover : FlightCover row inc
  resent_sync : ResentSync row inc
  dup_idle : DupIdle row inc
  fast_gate : FastGate row inc
  go_back : GoBackCover row inc
  go_back_pending : GoBackPending row inc
  rxt_high : RxtHigh row inc
  lost_owed : LostFast row
  spec_round : SpecRound row inc
  r1 : R1Row row inc
  iw_count : TcpLayerTopRowIwCount.IwCount row inc
  lt_credit : TcpLayerTopRowIwCount.LtCredit row inc

/-! ## `flight_cover` producers -/

/-- A row without a four-tuple has nothing to cover. -/
theorem flightCover_of_not_four {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ HasFourTuple row.state) : FlightCover row inc := fun four => absurd four h

/-- Nothing outstanding: nothing to cover. -/
theorem flightCover_of_idle {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (idle : row.send.max.val ≤ row.send.una.val) : FlightCover row inc :=
  fun _ _ hlo hhi _ _ => absurd (Nat.lt_of_le_of_lt hlo hhi) (Nat.not_lt.mpr idle)

/-- Only the SYN outstanding: nothing to cover. -/
theorem flightCover_of_syn_only {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (syn : row.send.max.val ≤ row.send.iss.val + 1) (le : row.send.iss.val ≤ row.send.una.val) :
    FlightCover row inc :=
  fun _ k hlo hhi hiss _ => absurd (show k = row.send.iss.val by omega) hiss

/-- **The frame.** SND.UNA only grows, SND.MAX does not, ISS and a sent FIN are kept,
`largest_flight_segment` does not shrink and the log only grows: every octet still
outstanding keeps its send. -/
theorem flightCover_of {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : FlightCover row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (iss : row'.send.iss = row.send.iss)
    (una : row.send.una.val ≤ row'.send.una.val)
    (smax : row'.send.max.val ≤ row.send.max.val)
    (fin : ∀ p, row.send.fin = .Sent p → row'.send.fin = .Sent p)
    (largest : row.send_cold.largest_flight_segment.val ≤
      row'.send_cold.largest_flight_segment.val)
    (agreed : inc'.agreed = inc.agreed)
    (log : ∃ es, entries inc'.log = entries inc.log ++ es) :
    FlightCover row' inc' := by
  intro hf k hlo hhi hiss hfin
  obtain ⟨es, hlog⟩ := log
  obtain ⟨i, s, n, σ, hi, hs, hseq, h1, h2, h3⟩ :=
    h (four hf) k (Nat.le_trans una hlo) (Nat.lt_of_lt_of_le hhi smax)
      (by rw [← iss]; exact hiss) (fun p hp => hfin p (fin p hp))
  have hlt : i < (entries inc.log).length := (List.getElem?_eq_some_iff.mp hi).1
  refine ⟨i, s, n, σ, ?_, ?_, hseq, h1, h2, Nat.lt_of_lt_of_le h3 (Nat.add_le_add_left largest σ)⟩
  · rw [hlog, List.getElem?_append_left hlt]; exact hi
  · rw [agreed, hlog, List.take_append_of_le_length (Nat.le_of_lt hlt)]; exact hs

/-- The frame with the row's send fields, its state's four-tuple and
`largest_flight_segment` all kept. -/
theorem flightCover_of_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : FlightCover row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (send : row'.send = row.send)
    (largest : row'.send_cold.largest_flight_segment = row.send_cold.largest_flight_segment)
    (agreed : inc'.agreed = inc.agreed)
    (log : ∃ es, entries inc'.log = entries inc.log ++ es) :
    FlightCover row' inc' :=
  flightCover_of h four (by rw [send]) (Nat.le_of_eq (by rw [send])) (Nat.le_of_eq (by rw [send]))
    (fun p hp => by rw [send]; exact hp) (Nat.le_of_eq (by rw [largest])) agreed log

/-- **A send.** The new entry is a stream send starting at `σ` at or below the old SND.MAX;
the octets it adds (from the old SND.MAX up to the new one, data only) lie within its
occupied positions and within the new `largest_flight_segment` of its start. -/
theorem flightCover_sent {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {tx : Tx} {more : SendMore} {σ : Nat}
    (h : FlightCover row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (iss : row'.send.iss = row.send.iss)
    (una : row.send.una.val ≤ row'.send.una.val)
    (fin : ∀ p, row.send.fin = .Sent p → row'.send.fin = .Sent p)
    (largest : row.send_cold.largest_flight_segment.val ≤
      row'.send_cold.largest_flight_segment.val)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ [.sent tx more])
    (stream : streamSend inc.agreed (proj (entries inc.log)) tx.seg = true)
    (seq : tx.seg.header.seq = UInt32.ofNat σ)
    (start : σ ≤ row.send.max.val)
    (cover : ∀ k, row.send.max.val ≤ k → k < row'.send.max.val → k ≠ row'.send.iss.val →
      (∀ p, row'.send.fin = .Sent p → k ≠ p.val) →
      k < σ + tx.seg.segLen ∧ k < σ + row'.send_cold.largest_flight_segment.val) :
    FlightCover row' inc' := by
  intro hf k hlo hhi hiss hfin
  by_cases hold : k < row.send.max.val
  · obtain ⟨i, s, n, σ', hi, hs, hseq, h1, h2, h3⟩ :=
      h (four hf) k (Nat.le_trans una hlo) hold (by rw [← iss]; exact hiss)
        (fun p hp => hfin p (fin p hp))
    have hlt : i < (entries inc.log).length := (List.getElem?_eq_some_iff.mp hi).1
    refine ⟨i, s, n, σ', ?_, ?_, hseq, h1, h2,
      Nat.lt_of_lt_of_le h3 (Nat.add_le_add_left largest σ')⟩
    · rw [log, List.getElem?_append_left hlt]; exact hi
    · rw [agreed, log, List.take_append_of_le_length (Nat.le_of_lt hlt)]; exact hs
  · obtain ⟨c1, c2⟩ := cover k (Nat.le_of_not_lt hold) hhi hiss hfin
    refine ⟨(entries inc.log).length, tx, more, σ, ?_, ?_, seq,
      Nat.le_trans start (Nat.le_of_not_lt hold), c1, c2⟩
    · rw [log]; simp
    · rw [agreed, log, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      exact stream

/-! ## Consumer forms -/

/-- NewReno's recovery end against the row's `recover`, the form the fresh
loss steps take (`hnewreno`). -/
theorem RowRecovery.newreno {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : RowRecovery row inc) (four : HasFourTuple row.state)
    (syn : row.send.iss.val < row.send.max.val) :
    ∀ e, newRenoRecoveryEnd inc.agreed (entries inc.log) = some e →
      row.send.una.val ≤ row.congestion.recover.val + 1 :=
  fun e he => ((h.newreno_sync four syn).1 e he).2.1

/-- No active NewReno recovery end means SND.UNA is past `recover + 1`, the
form the SACK loss entry step takes (`hnewrenoNone`). -/
theorem RowRecovery.newrenoNone {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : RowRecovery row inc) (four : HasFourTuple row.state)
    (syn : row.send.iss.val < row.send.max.val) :
    newRenoRecoveryEnd inc.agreed (entries inc.log) = none →
      row.congestion.recover.val + 1 < row.send.una.val :=
  (h.newreno_sync four syn).2

/-- A post-RTO RecoveryPoint lies strictly above SND.UNA, the form the SACK
loss entry step takes (`hrtoStrict`). -/
theorem RowRecovery.rtoStrict {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : RowRecovery row inc) (four : HasFourTuple row.state)
    (syn : row.send.iss.val < row.send.max.val) :
    rtoRecoveryPoint inc.agreed (entries inc.log) ≠ none →
      row.send.una.val ≤ row.congestion.recover.val := by
  intro hne
  obtain ⟨rp, hrp⟩ := Option.ne_none_iff_exists'.mp hne
  exact (h.rto_sync four syn rp hrp).2.1

/-- The selected retry clock and saturated count of a row whose first
segment is still held below TCP. -/
theorem RowRecovery.retryDeferred {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : RowRecovery row inc) (four : HasFourTuple row.state)
    (idle : row.send.una = row.send.max) (held : row.retrans.first_handoff = .Deferred) :
    earliestRtoPosition inc.agreed (entries inc.log) = some (UInt32.ofNat row.send.una.val) ∧
    ordinaryRtoStallSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) =
      some row.retrans.retry_since.val ∧
    row.retrans.retransmissions.val =
      min (retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val))
        U8.max := by
  obtain ⟨o, ho, hseq, htime, hpos, hcount⟩ := (h.handoff_sync four idle).1 held
  refine ⟨hpos, ?_, hcount⟩
  unfold ordinaryRtoStallSince
  simp [ho, Option.filter, hseq, htime]

/-- The selected retry clock and saturated count of a row with its first
segment outstanding, the form `SynRetryMatches` and `BackoffRetry` read. -/
theorem RowRecovery.retry {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : RowRecovery row inc) (four : HasFourTuple row.state)
    (flight : row.send.una.val < row.send.max.val) :
    ordinaryRtoStallSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) =
      some row.retrans.retry_since.val ∧
    row.retrans.retransmissions.val =
      min (retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val))
        U8.max :=
  ⟨(h.retrans_origin_sync four flight).2.1, (h.retrans_origin_sync four flight).2.2⟩

/-! ## Entries that leave the recovery history unchanged -/

/-- A log entry that is no protocol event other than a congestion window
reduction, and no timeout, lower-layer deferral or loss detection: user calls
other than CLOSE, reports, RTT samples, congestion records, ICMP notes,
`cwndReduced` and the like. -/
def Quiet (e : Entry Msg) : Prop :=
  (e.event? = none ∨ ∃ t, e = .wire (.cwndReduced t)) ∧ (∀ t, e ≠ .timerExpired t) ∧
    (∀ t y s, e ≠ .lowerDeferred t y s) ∧ (∀ t y, e ≠ .lossDetected t y)

theorem proj_snoc_none (tr : List (Entry Msg)) (e : Entry Msg) (h : e.event? = none) :
    proj (tr ++ [e]) = proj tr := by
  unfold proj
  rw [List.filterMap_append]
  simp [h]

theorem proj_snoc_cwnd (tr : List (Entry Msg)) (t : Nat) :
    proj (tr ++ [.wire (.cwndReduced t)]) = proj tr ++ [.cwndReduced t] := by
  unfold proj
  rw [List.filterMap_append]
  simp [Entry.event?]

theorem sndState_snoc_quiet (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg) (q : Quiet e) :
    sndState a (proj (tr ++ [e])) = sndState a (proj tr) := by
  rcases q.1 with h | ⟨t, rfl⟩
  · rw [proj_snoc_none tr e h]
  · rw [proj_snoc_cwnd]
    exact TcpProtoSpec.Progress.sndState_quiet
      (TcpLayerTopTimersTickRtoRmiQuiet.quiet_cwndReduced t) _ a

theorem txs_snoc_quiet (tr : List (Entry Msg)) (e : Entry Msg) (q : Quiet e) :
    txs (proj (tr ++ [e])) = txs (proj tr) := by
  rcases q.1 with h | ⟨t, rfl⟩
  · rw [proj_snoc_none tr e h]
  · rw [proj_snoc_cwnd]
    exact TcpProtoSpec.Progress.txs_quiet (TcpLayerTopTimersTickRtoRmiQuiet.quiet_cwndReduced t) _

theorem established_snoc_quiet (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (q : Quiet e) : established a (proj (tr ++ [e])) = established a (proj tr) := by
  rcases q.1 with h | ⟨t, rfl⟩
  · rw [proj_snoc_none tr e h]
  · rw [proj_snoc_cwnd]
    unfold established
    rw [TcpProtoSpec.Progress.peerSyn_quiet (TcpLayerTopTimersTickRtoRmiQuiet.quiet_cwndReduced t),
      TcpProtoSpec.Progress.sndState_quiet (TcpLayerTopTimersTickRtoRmiQuiet.quiet_cwndReduced t)]

theorem earliestOutstanding_snoc_quiet (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (q : Quiet e) : earliestOutstanding a (proj (tr ++ [e])) = earliestOutstanding a (proj tr) := by
  unfold earliestOutstanding
  rw [sndState_snoc_quiet a tr e q]

theorem not_received {e : Entry Msg} (q : Quiet e) : ∀ x m, e ≠ .received x m := by
  rintro x m rfl
  rcases q.1 with ev | ⟨t, h⟩
  · simp [Entry.event?] at ev
  · cases h

/-- Closes a goal about one fold step on a quiet entry `e`: the quiet
constructors fall to the default arm (`rfl` after `cases`), the others
contradict `Quiet`. -/
macro "quiet_step" ev:ident ht:ident hd:ident hl:ident : tactic =>
  `(tactic| first
    | rfl
    | (simp [Entry.event?] at $ev:ident; done)
    | exact absurd rfl ($ht _)
    | exact absurd rfl ($hd _ _ _)
    | exact absurd rfl ($hl _ _))

/-- A fold over the log's prefixes whose step is the identity on every quiet
entry. -/
theorem fold_snoc_quiet {β : Type} (step : β → List (Entry Msg) × Entry Msg → β) (init : β)
    (tr : List (Entry Msg)) (e : Entry Msg) (q : Quiet e)
    (hstep : ∀ acc, (∀ x m, e ≠ .sent x m) → (∀ x m, e ≠ .received x m) → step acc (tr, e) = acc) :
    (prefixes (tr ++ [e])).foldl step init = (prefixes tr).foldl step init := by
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  refine hstep _ ?_ (not_received q)
  rintro x m rfl
  rcases q.1 with ev | ⟨t, h⟩
  · simp [Entry.event?] at ev
  · cases h

theorem newRenoRecoveryEnd_snoc_quiet (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (q : Quiet e) : newRenoRecoveryEnd a (tr ++ [e]) = newRenoRecoveryEnd a tr := by
  unfold newRenoRecoveryEnd
  refine fold_snoc_quiet _ _ tr e q (fun acc hs hr => ?_)
  obtain ⟨_, ht, _, hl⟩ := q
  cases e with
  | sent x m => exact absurd rfl (hs x m)
  | received x m => exact absurd rfl (hr x m)
  | timerExpired t => exact absurd rfl (ht t)
  | lossDetected t y => exact absurd rfl (hl t y)
  | _ => rfl

theorem limitedSent_snoc_quiet (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (q : Quiet e) : limitedSent a (tr ++ [e]) = limitedSent a tr := by
  unfold limitedSent
  refine fold_snoc_quiet _ _ tr e q (fun acc hs hr => ?_)
  obtain ⟨_, ht, _, _⟩ := q
  cases e with
  | sent x m => exact absurd rfl (hs x m)
  | received x m => exact absurd rfl (hr x m)
  | timerExpired t => exact absurd rfl (ht t)
  | _ => rfl

theorem lossEpisode_snoc_quiet (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (q : Quiet e) : lossEpisode a (tr ++ [e]) = lossEpisode a tr := by
  unfold lossEpisode
  refine fold_snoc_quiet _ _ tr e q (fun acc hs hr => ?_)
  obtain ⟨_, ht, _, hl⟩ := q
  cases e with
  | sent x m => exact absurd rfl (hs x m)
  | received x m => exact absurd rfl (hr x m)
  | timerExpired t => exact absurd rfl (ht t)
  | lossDetected t y => exact absurd rfl (hl t y)
  | _ => rfl

/-- A quiet entry keeps the opening of the active loss episode. -/
theorem lossEpisodeStart_snoc_quiet (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (q : Quiet e) : lossEpisodeStart a (tr ++ [e]) = lossEpisodeStart a tr := by
  have hl := lossEpisode_snoc_quiet a tr e q
  unfold lossEpisodeStart
  rw [hl, TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.filter_append]
  obtain ⟨_, _, _, hd⟩ := q
  cases e with
  | lossDetected t y => exact absurd rfl (hd t y)
  | _ => simp

theorem dupAcks_snoc_quiet (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (q : Quiet e) : dupAcks a (tr ++ [e]) = dupAcks a tr := by
  unfold dupAcks
  refine fold_snoc_quiet _ _ tr e q (fun acc hs hr => ?_)
  obtain ⟨_, ht, _, _⟩ := q
  cases e with
  | received x m => exact absurd rfl (hr x m)
  | timerExpired t => exact absurd rfl (ht t)
  | _ => rfl

/-- An entry that is no receipt and no timeout keeps the duplicate-ACK count. -/
theorem dupAcks_snoc_nonrx (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (hr : ∀ x m, e ≠ .received x m) (ht : ∀ t, e ≠ .timerExpired t) :
    dupAcks a (tr ++ [e]) = dupAcks a tr := by
  unfold dupAcks
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases e with
  | received x m => exact absurd rfl (hr x m)
  | timerExpired t => exact absurd rfl (ht t)
  | _ => rfl

/-- A timeout restarts the duplicate-ACK count. -/
theorem dupAcks_snoc_timer_zero (a : Agreed) (tr : List (Entry Msg)) (t : Nat) :
    dupAcks a (tr ++ [.timerExpired t]) = 0 := by
  unfold dupAcks
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem deferredRtoOrigin_snoc_quiet (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (q : Quiet e) : deferredRtoOrigin a (tr ++ [e]) = deferredRtoOrigin a tr := by
  unfold deferredRtoOrigin
  refine fold_snoc_quiet _ _ tr e q (fun acc hs hr => ?_)
  obtain ⟨hw, _, hd, _⟩ := q
  cases e with
  | received x m => exact absurd rfl (hr x m)
  | lowerDeferred t y s => exact absurd rfl (hd t y s)
  | wire w =>
    rcases hw with ev | ⟨t, h⟩
    · simp [Entry.event?] at ev
    · cases h; rfl
  | _ => rfl

theorem earliestRtoPosition_snoc_quiet (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (q : Quiet e) : earliestRtoPosition a (tr ++ [e]) = earliestRtoPosition a tr := by
  simp only [earliestRtoPosition, earliestOutstanding_snoc_quiet a tr e q,
    deferredRtoOrigin_snoc_quiet a tr e q]

theorem stalledSince_snoc_quiet (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (q : Quiet e) (y : UInt32) (hout : outstanding (sndState a (proj tr)) y = true) :
    stalledSince a (tr ++ [e]) y = stalledSince a tr y := by
  have hs := sndState_snoc_quiet a tr e q
  unfold stalledSince
  refine fold_snoc_quiet _ _ tr e q (fun acc hsent hr => ?_)
  cases e with
  | sent x m => exact absurd rfl (hsent x m)
  | received x m => exact absurd rfl (hr x m)
  | _ => simp only [hs, hout, ite_true]

/-- An oldest RTO position `y` that is outstanding, or the position of the
deferred origin when nothing is. -/
theorem rto_position_cases (a : Agreed) (tr : List (Entry Msg)) (y : UInt32)
    (hpos : earliestRtoPosition a tr = some y) :
    outstanding (sndState a (proj tr)) y = true ∨
      ∃ o, deferredRtoOrigin a tr = some o ∧ o.seq = y := by
  cases hout : earliestOutstanding a (proj tr) with
  | some z =>
    have hz : z = y := by
      simp only [earliestRtoPosition, hout, Option.some_or] at hpos
      exact Option.some.inj hpos
    subst hz
    exact Or.inl (TcpLayerTopHandshakeTickTrace.outstanding_of_earliestOutstanding hout)
  | none =>
    simp only [earliestRtoPosition, hout, Option.none_or] at hpos
    obtain ⟨o, ho, hseq⟩ := Option.map_eq_some_iff.mp hpos
    exact Or.inr ⟨o, ho, hseq⟩

theorem ordinary_of_origin (a : Agreed) (tr tr' : List (Entry Msg)) (y : UInt32)
    (o : DeferredSend) (ho : deferredRtoOrigin a tr = some o) (hseq : o.seq = y)
    (hsame : deferredRtoOrigin a tr' = deferredRtoOrigin a tr) :
    ordinaryRtoStallSince a tr' y = ordinaryRtoStallSince a tr y := by
  unfold ordinaryRtoStallSince
  rw [hsame, ho]
  simp [Option.filter, hseq]

/-- With `y` the oldest RTO position, a quiet entry keeps its ordinary RTO
origin. -/
theorem ordinaryRtoStallSince_snoc_quiet (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (q : Quiet e) (y : UInt32) (hpos : earliestRtoPosition a tr = some y) :
    ordinaryRtoStallSince a (tr ++ [e]) y = ordinaryRtoStallSince a tr y := by
  rcases rto_position_cases a tr y hpos with hout | ⟨o, ho, hseq⟩
  · unfold ordinaryRtoStallSince
    rw [deferredRtoOrigin_snoc_quiet a tr e q, stalledSince_snoc_quiet a tr e q y hout]
  · exact ordinary_of_origin a tr _ y o ho hseq (deferredRtoOrigin_snoc_quiet a tr e q)

theorem retransmissionTimeouts_snoc_quiet (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (q : Quiet e) (y : UInt32) (hpos : earliestRtoPosition a tr = some y) :
    retransmissionTimeouts a (tr ++ [e]) y = retransmissionTimeouts a tr y := by
  rw [retransmissionTimeouts_snoc_other a tr y e q.2.1 (not_received q),
    earliestRtoPosition_snoc_quiet a tr e q, hpos]
  simp

/-! ## A due retransmission timeout -/

theorem newRenoRecoveryEnd_snoc_timer (a : Agreed) (tr : List (Entry Msg)) (t : Nat) :
    newRenoRecoveryEnd a (tr ++ [.timerExpired t]) =
      if (earliestOutstanding a (proj tr)).isSome then some (sndState a (proj tr)).nxt
      else match deferredRtoOrigin a tr with
        | some o => some (o.seq + 1)
        | none => newRenoRecoveryEnd a tr := by
  unfold newRenoRecoveryEnd
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

theorem limitedSent_snoc_timer (a : Agreed) (tr : List (Entry Msg)) (t : Nat) :
    limitedSent a (tr ++ [.timerExpired t]) = 0 := by
  unfold limitedSent
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem proj_snoc_timer (tr : List (Entry Msg)) (t : Nat) :
    proj (tr ++ [.timerExpired t]) = proj tr :=
  proj_snoc_none tr _ rfl

theorem ordinaryRtoStallSince_snoc_timer (a : Agreed) (tr : List (Entry Msg)) (t : Nat)
    (y : UInt32) (hpos : earliestRtoPosition a tr = some y) :
    ordinaryRtoStallSince a (tr ++ [.timerExpired t]) y = ordinaryRtoStallSince a tr y := by
  rcases rto_position_cases a tr y hpos with hout | ⟨o, ho, hseq⟩
  · unfold ordinaryRtoStallSince
    rw [deferredRtoOrigin_snoc_timer]
    unfold stalledSince
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [proj_snoc_timer, hout, ite_true]
  · exact ordinary_of_origin a tr _ y o ho hseq (deferredRtoOrigin_snoc_timer a tr t)

theorem lt32_ofNat {a b : Nat} (h : a < b) (hd : b - a < 2147483648) :
    lt32 (UInt32.ofNat a) (UInt32.ofNat b) = true := by
  rw [TcpLayerArrive.lt32_nat]
  simp only [UInt32.toNat_ofNat', decide_eq_true_eq]
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h32]
  omega

theorem lt32_ofNat_le {a b : Nat} (h : lt32 (UInt32.ofNat a) (UInt32.ofNat b) = true)
    (hd : a - b < 2147483648) (hab : b ≤ a) : False := by
  rw [TcpLayerArrive.lt32_nat] at h
  simp only [UInt32.toNat_ofNat', decide_eq_true_eq] at h
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h32] at h
  omega

theorem rtoRecoveryPoint_snoc_quiet (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (q : Quiet e) : rtoRecoveryPoint a (tr ++ [e]) = rtoRecoveryPoint a tr := by
  unfold rtoRecoveryPoint
  refine fold_snoc_quiet _ _ tr e q (fun acc hs hr => ?_)
  obtain ⟨_, ht, _, _⟩ := q
  cases e with
  | received x m => exact absurd rfl (hr x m)
  | timerExpired t => exact absurd rfl (ht t)
  | _ => rfl

theorem rtoRecoveryPoint_snoc_timer (a : Agreed) (tr : List (Entry Msg)) (t : Nat) :
    rtoRecoveryPoint a (tr ++ [.timerExpired t]) =
      if (earliestOutstanding a (proj tr)).isSome then
        match rtoRecoveryPoint a tr with
        | none => some (sndState a (proj tr)).nxt
        | some rp => some (if lt32 rp (sndState a (proj tr)).nxt then (sndState a (proj tr)).nxt else rp)
      else rtoRecoveryPoint a tr := by
  unfold rtoRecoveryPoint
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

/-- A timeout with nothing outstanding and no held first segment keeps the NewReno end. -/
theorem newRenoRecoveryEnd_snoc_timer_idle (a : Agreed) (tr : List (Entry Msg)) (t : Nat)
    (hout : earliestOutstanding a (proj tr) = none) (hdef : deferredRtoOrigin a tr = none) :
    newRenoRecoveryEnd a (tr ++ [.timerExpired t]) = newRenoRecoveryEnd a tr := by
  rw [newRenoRecoveryEnd_snoc_timer, hout, hdef]; rfl

/-! ## Appending quiet entries -/

theorem ourSyns_snoc_quiet (tr : List (Entry Msg)) (e : Entry Msg) (q : Quiet e) :
    ourSyns (proj (tr ++ [e])) = ourSyns (proj tr) := by
  rcases q.1 with hn | ⟨t, rfl⟩
  · rw [proj_snoc_none tr e hn]
  · rw [proj_snoc_cwnd]
    unfold ourSyns txs
    simp [List.filterMap_append, Event.tx?]

/-- A function of the log that every quiet entry leaves unchanged is
unchanged by a run of them. -/
theorem append_quiet_of_snoc {β : Type} (f : List (Entry Msg) → β)
    (hsnoc : ∀ tr e, Quiet e → f (tr ++ [e]) = f tr) (tr es : List (Entry Msg))
    (q : ∀ e ∈ es, Quiet e) : f (tr ++ es) = f tr := by
  induction es generalizing tr with
  | nil => simp
  | cons e es ih =>
    rw [show tr ++ e :: es = (tr ++ [e]) ++ es by simp,
      ih (tr ++ [e]) (fun x hx => q x (List.mem_cons_of_mem e hx)),
      hsnoc tr e (q e List.mem_cons_self)]

/-! ## The log side of `IwCount` and `LtCredit`

`IwCount` reads the log through ESTABLISHED, the first ACK of new data, recovery entered, the
new-text sends and a lost SYN; entries that are no protocol event (or the cwnd-reduced event)
keep all of them but recovery entered, which only turns on (`iwLogKept_append_silent`).
`LtCredit` reads whether a Limited Transmit send is allowed: entries that are no arrival and
no timeout keep it (`ltLogKept_append_ltQuiet`), since a congestion record that starts
recovery answers a third duplicate ACK (`dupAcks_three_of_fastRetransmitRecord`) while Limited
Transmit needs one or two. -/

/-- An entry that is no protocol event, or the cwnd-reduced event. -/
def Silent (e : Entry Msg) : Prop := e.event? = none ∨ ∃ t, e = .wire (.cwndReduced t)

/-- A silent entry that is no timeout. -/
def LtQuiet (e : Entry Msg) : Prop := Silent e ∧ ∀ t, e ≠ .timerExpired t

theorem Quiet.silent {e : Entry Msg} (q : Quiet e) : Silent e := q.1

theorem Quiet.ltQuiet {e : Entry Msg} (q : Quiet e) : LtQuiet e := ⟨q.1, q.2.1⟩

theorem Silent.not_sent {e : Entry Msg} (h : Silent e) : ∀ t m, e ≠ .sent t m := by
  rintro t m rfl
  rcases h with h | ⟨_, h⟩
  · simp [Entry.event?] at h
  · cases h

theorem Silent.not_received {e : Entry Msg} (h : Silent e) : ∀ x m, e ≠ .received x m := by
  rintro x m rfl
  rcases h with h | ⟨_, h⟩
  · simp [Entry.event?] at h
  · cases h

theorem append_of_snoc {β : Type} (P : Entry Msg → Prop) (f : List (Entry Msg) → β)
    (hsnoc : ∀ tr e, P e → f (tr ++ [e]) = f tr) (tr es : List (Entry Msg))
    (q : ∀ e ∈ es, P e) : f (tr ++ es) = f tr := by
  induction es generalizing tr with
  | nil => simp
  | cons e es ih =>
    rw [show tr ++ e :: es = (tr ++ [e]) ++ es by simp,
      ih (tr ++ [e]) (fun x hx => q x (List.mem_cons_of_mem e hx)),
      hsnoc tr e (q e List.mem_cons_self)]

theorem ourSyns_snoc_silent (tr : List (Entry Msg)) (e : Entry Msg) (q : Silent e) :
    ourSyns (proj (tr ++ [e])) = ourSyns (proj tr) := by
  rcases q with hn | ⟨t, rfl⟩
  · rw [proj_snoc_none tr e hn]
  · rw [proj_snoc_cwnd]
    unfold ourSyns txs
    simp [List.filterMap_append, Event.tx?]

theorem rxs_snoc_silent (tr : List (Entry Msg)) (e : Entry Msg) (q : Silent e) :
    rxs (proj (tr ++ [e])) = rxs (proj tr) := by
  rcases q with hn | ⟨t, rfl⟩
  · rw [proj_snoc_none tr e hn]
  · rw [proj_snoc_cwnd]; unfold rxs; simp [List.filterMap_append, Event.rx?]

theorem established_snoc_silent (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (q : Silent e) : established a (proj (tr ++ [e])) = established a (proj tr) := by
  rcases q with h | ⟨t, rfl⟩
  · rw [proj_snoc_none tr e h]
  · rw [proj_snoc_cwnd]
    unfold established
    rw [TcpProtoSpec.Progress.peerSyn_quiet (TcpLayerTopTimersTickRtoRmiQuiet.quiet_cwndReduced t),
      TcpProtoSpec.Progress.sndState_quiet (TcpLayerTopTimersTickRtoRmiQuiet.quiet_cwndReduced t)]

theorem synLost_snoc_silent (tr : List (Entry Msg)) (e : Entry Msg) (q : Silent e) :
    synLost (proj (tr ++ [e])) = synLost (proj tr) := by
  unfold synLost; rw [ourSyns_snoc_silent tr e q, rxs_snoc_silent tr e q]

theorem firstDataAcked_snoc_false (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (h : firstDataAcked a (proj (tr ++ [e])) = false) :
    firstDataAcked a (proj tr) = false := by
  cases hd : firstDataAcked a (proj tr) with
  | false => rfl
  | true =>
    have : proj (tr ++ [e]) = proj tr ++ (proj (tr ++ [e])).drop (proj tr).length := by
      unfold proj; rw [List.filterMap_append]; simp
    rw [this, TcpLayerTopRowIwCount.firstDataAcked_append a _ _ hd] at h
    exact absurd h (by simp)

theorem firstDataAcked_append_false (a : Agreed) (es : List (Entry Msg)) :
    ∀ tr : List (Entry Msg), firstDataAcked a (proj (tr ++ es)) = false →
      firstDataAcked a (proj tr) = false := by
  induction es with
  | nil => intro tr h; simpa using h
  | cons e es ih =>
    intro tr h
    exact firstDataAcked_snoc_false a tr e (ih (tr ++ [e]) (by simpa using h))

theorem recoveryEntered_false_of_append (a : Agreed) (tr es : List (Entry Msg))
    (h : recoveryEntered a (tr ++ es) = false) : recoveryEntered a tr = false := by
  cases hr : recoveryEntered a tr with
  | false => rfl
  | true => rw [recoveryEntered_append a tr es hr] at h; exact absurd h (by simp)

theorem IwLogKept_trans {i1 i2 i3 : Inc Msg} (h12 : TcpLayerTopRowIwCount.IwLogKept i1 i2)
    (h23 : TcpLayerTopRowIwCount.IwLogKept i2 i3) : TcpLayerTopRowIwCount.IwLogKept i1 i3 := by
  intro e d r
  obtain ⟨e2, d2, r2, c2, s2⟩ := h23 e d r
  obtain ⟨e1, d1, r1, c1, s1⟩ := h12 e2 d2 r2
  exact ⟨e1, d1, r1, Nat.le_trans c2 c1, fun s => s1 (s2 s)⟩

theorem LtLogKept_trans {i1 i2 i3 : Inc Msg} (h12 : TcpLayerTopRowIwCount.LtLogKept i1 i2)
    (h23 : TcpLayerTopRowIwCount.LtLogKept i2 i3) : TcpLayerTopRowIwCount.LtLogKept i1 i3 := by
  intro e
  obtain ⟨e2, l2⟩ := h23 e
  obtain ⟨e1, l1⟩ := h12 e2
  exact ⟨e1, fun l => l2 (l1 l)⟩

/-- The log side of `IwCount` across silent entries. -/
theorem iwLogKept_append_silent {inc inc' : Inc Msg} {es : List (Entry Msg)}
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ es)
    (silent : ∀ e ∈ es, Silent e) : TcpLayerTopRowIwCount.IwLogKept inc inc' := by
  have hest : established inc.agreed (proj (entries inc.log ++ es)) =
      established inc.agreed (proj (entries inc.log)) :=
    append_of_snoc Silent (fun tr => established inc.agreed (proj tr))
      (fun tr e q => established_snoc_silent _ tr e q) _ _ silent
  have hsyn : synLost (proj (entries inc.log ++ es)) = synLost (proj (entries inc.log)) :=
    append_of_snoc Silent (fun tr => synLost (proj tr)) (fun tr e q => synLost_snoc_silent tr e q)
      _ _ silent
  intro e d r
  change established inc'.agreed (proj (entries inc'.log)) = true at e
  change firstDataAcked inc'.agreed (proj (entries inc'.log)) = false at d
  rw [agreed, log] at e d r
  refine ⟨?_, ?_, recoveryEntered_false_of_append _ _ _ r, ?_, ?_⟩
  · change established inc.agreed (proj (entries inc.log)) = true
    rw [← hest]; exact e
  · exact firstDataAcked_append_false _ es _ d
  · rw [agreed, log, TcpLayerTopRowIwCount.iwSends_append_not_sent _ _ _
      (fun x hx => (silent x hx).not_sent)]
  · intro hs
    change synLost (proj (entries inc'.log)) = true at hs
    change synLost (proj (entries inc.log)) = true
    rw [log, hsyn] at hs; exact hs

theorem fastRetransmitRecord_false_of_lt {a : Agreed} {tr : List (Entry Msg)}
    (h : limitedTransmitAllowed a tr = true) : fastRetransmitRecord a tr = false := by
  cases hf : fastRetransmitRecord a tr with
  | false => rfl
  | true =>
    have h3 := dupAcks_three_of_fastRetransmitRecord a hf
    unfold limitedTransmitAllowed at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    omega

theorem inRecovery_snoc_ltQuiet (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (q : LtQuiet e) (hf : fastRetransmitRecord a tr = false) :
    inRecovery a (tr ++ [e]) = inRecovery a tr := by
  unfold inRecovery
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  obtain ⟨hn, ht⟩ := q
  cases e with
  | received x m => exact absurd rfl ((Silent.not_received hn) x m)
  | timerExpired t => exact absurd rfl (ht t)
  | congestion t c => simp [hf]
  | _ => rfl

theorem dupAcks_snoc_ltQuiet (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (q : LtQuiet e) : dupAcks a (tr ++ [e]) = dupAcks a tr := by
  unfold dupAcks
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  obtain ⟨hn, ht⟩ := q
  cases e with
  | received x m => exact absurd rfl ((Silent.not_received hn) x m)
  | timerExpired t => exact absurd rfl (ht t)
  | _ => rfl

theorem newSackInfo_snoc_not_received (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (h : ∀ x m, e ≠ .received x m) : newSackInfo a (tr ++ [e]) = newSackInfo a tr := by
  unfold newSackInfo
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.filter_append]
  have hnil : ([(tr, e)] : List (List (Entry Msg) × Entry Msg)).filter (dupAckEntry a) = [] := by
    cases e with
    | received x m => exact absurd rfl (h x m)
    | _ => rfl
  rw [hnil, List.append_nil]

theorem limitedTransmitAllowed_snoc_ltQuiet {a : Agreed} {tr : List (Entry Msg)} {e : Entry Msg}
    (q : LtQuiet e) (h : limitedTransmitAllowed a tr = true) :
    limitedTransmitAllowed a (tr ++ [e]) = true := by
  have hr := inRecovery_snoc_ltQuiet a tr e q (fastRetransmitRecord_false_of_lt h)
  have hd := dupAcks_snoc_ltQuiet a tr e q
  have hs : sackAgreed (proj (tr ++ [e])) = sackAgreed (proj tr) := by
    unfold sackAgreed peerSyn; rw [ourSyns_snoc_silent tr e q.1, rxs_snoc_silent tr e q.1]
  have hn := newSackInfo_snoc_not_received a tr e (Silent.not_received q.1)
  unfold limitedTransmitAllowed at h ⊢
  simp only at h ⊢
  rw [hr, hd, hs, hn]; exact h

theorem limitedTransmitAllowed_append_ltQuiet (a : Agreed) (es : List (Entry Msg)) :
    ∀ tr : List (Entry Msg), (∀ e ∈ es, LtQuiet e) → limitedTransmitAllowed a tr = true →
      limitedTransmitAllowed a (tr ++ es) = true := by
  induction es with
  | nil => intro tr _ h; simpa using h
  | cons x xs ih =>
    intro tr q h
    rw [show tr ++ x :: xs = (tr ++ [x]) ++ xs by simp]
    exact ih (tr ++ [x]) (fun e he => q e (List.mem_cons_of_mem x he))
      (limitedTransmitAllowed_snoc_ltQuiet (q x List.mem_cons_self) h)

/-- The log side of `LtCredit` across entries that are no arrival and no timeout. -/
theorem ltLogKept_append_ltQuiet {inc inc' : Inc Msg} {es : List (Entry Msg)}
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ es)
    (quiet : ∀ e ∈ es, LtQuiet e) : TcpLayerTopRowIwCount.LtLogKept inc inc' := by
  have hest : established inc.agreed (proj (entries inc.log ++ es)) =
      established inc.agreed (proj (entries inc.log)) :=
    append_of_snoc LtQuiet (fun tr => established inc.agreed (proj tr))
      (fun tr e q => established_snoc_silent _ tr e q.1) _ _ quiet
  intro e
  change established inc'.agreed (proj (entries inc'.log)) = true at e
  rw [agreed, log, hest] at e
  refine ⟨e, fun hl => ?_⟩
  rw [agreed, log]
  exact limitedTransmitAllowed_append_ltQuiet _ es _ quiet hl

/-- Both log sides across a run of quiet entries. -/
theorem iwLogKept_append_quiet {inc inc' : Inc Msg} {es : List (Entry Msg)}
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ es)
    (quiet : ∀ e ∈ es, Quiet e) : TcpLayerTopRowIwCount.IwLogKept inc inc' :=
  iwLogKept_append_silent agreed log (fun e he => (quiet e he).silent)

theorem ltLogKept_append_quiet {inc inc' : Inc Msg} {es : List (Entry Msg)}
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ es)
    (quiet : ∀ e ∈ es, Quiet e) : TcpLayerTopRowIwCount.LtLogKept inc inc' :=
  ltLogKept_append_ltQuiet agreed log (fun e he => (quiet e he).ltQuiet)

/-- The RTO position and the ordinary origin and count at it, over a run of
quiet entries. -/
theorem rto_append_quiet (a : Agreed) (tr es : List (Entry Msg)) (q : ∀ e ∈ es, Quiet e)
    (y : UInt32) (hpos : earliestRtoPosition a tr = some y) :
    earliestRtoPosition a (tr ++ es) = some y ∧
    ordinaryRtoStallSince a (tr ++ es) y = ordinaryRtoStallSince a tr y ∧
    retransmissionTimeouts a (tr ++ es) y = retransmissionTimeouts a tr y := by
  induction es generalizing tr with
  | nil => simp [hpos]
  | cons e es ih =>
    have qe := q e List.mem_cons_self
    have hpos' : earliestRtoPosition a (tr ++ [e]) = some y := by
      rw [earliestRtoPosition_snoc_quiet a tr e qe, hpos]
    obtain ⟨h1, h2, h3⟩ := ih (tr ++ [e]) (fun x hx => q x (List.mem_cons_of_mem e hx)) hpos'
    rw [show tr ++ e :: es = (tr ++ [e]) ++ es by simp]
    refine ⟨h1, ?_, ?_⟩
    · rw [h2, ordinaryRtoStallSince_snoc_quiet a tr e qe y hpos]
    · rw [h3, retransmissionTimeouts_snoc_quiet a tr e qe y hpos]

/-- A run of quiet entries keeps the sending state. -/
theorem sndState_append_quiet (a : Agreed) (tr es : List (Entry Msg)) (q : ∀ e ∈ es, Quiet e) :
    sndState a (proj (tr ++ es)) = sndState a (proj tr) :=
  append_quiet_of_snoc (fun tr => sndState a (proj tr)) (fun tr e qe => sndState_snoc_quiet a tr e qe)
    tr es q

/-- A quiet entry is no expiry, send, receive or loss detection, so it keeps
the timer-resent observer at every position. -/
theorem timerResentPosition_snoc_quiet (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (q : Quiet e) (y : UInt32) :
    timerResentPosition a (tr ++ [e]) y = timerResentPosition a tr y := by
  unfold timerResentPosition
  refine fold_snoc_quiet _ _ tr e q (fun acc hs hr => ?_)
  obtain ⟨_, ht, _, hl⟩ := q
  cases e with
  | sent x m => exact absurd rfl (hs x m)
  | received x m => exact absurd rfl (hr x m)
  | timerExpired t => exact absurd rfl (ht t)
  | lossDetected t z => exact absurd rfl (hl t z)
  | _ => rfl

theorem timerResentPosition_append_quiet (a : Agreed) (tr es : List (Entry Msg))
    (q : ∀ e ∈ es, Quiet e) (y : UInt32) :
    timerResentPosition a (tr ++ es) y = timerResentPosition a tr y :=
  append_quiet_of_snoc (fun tr => timerResentPosition a tr y)
    (fun tr e qe => timerResentPosition_snoc_quiet a tr e qe y) tr es q

/-- The empty log: no timeout bit, nothing resent. -/
theorem timerResentPosition_nil (a : Agreed) (y : UInt32) :
    timerResentPosition a ([] : List (Entry Msg)) y = (false, false) := by
  simp [timerResentPosition, prefixes, prefixesAux]

/-- An expiry sets the timeout-recovery bit from the oldest outstanding
position and the zero-window regime, and records no resend. -/
theorem timerResentPosition_snoc_timer (a : Agreed) (tr : List (Entry Msg)) (t : Nat)
    (y : UInt32) :
    timerResentPosition a (tr ++ [.timerExpired t]) y =
      ((earliestOutstanding a (proj tr)).isSome && !zeroWindowRegime a (proj tr),
        (timerResentPosition a tr y).2) := by
  unfold timerResentPosition
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- An entry that is no expiry, send, receive or loss detection (a CLOSE call,
a lower-layer deferral, a closed record) keeps the timer-resent observer. -/
theorem timerResentPosition_snoc_other (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (y : UInt32) (ht : ∀ t, e ≠ .timerExpired t) (hs : ∀ x m, e ≠ .sent x m)
    (hr : ∀ x m, e ≠ .received x m) (hl : ∀ t z, e ≠ .lossDetected t z) :
    timerResentPosition a (tr ++ [e]) y = timerResentPosition a tr y := by
  unfold timerResentPosition
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases e with
  | timerExpired t => exact absurd rfl (ht t)
  | sent x m => exact absurd rfl (hs x m)
  | received x m => exact absurd rfl (hr x m)
  | lossDetected t z => exact absurd rfl (hl t z)
  | _ => rfl

/-- A received segment that acknowledges nothing new keeps the timeout bit. -/
theorem timerResentPosition_snoc_received_bit (a : Agreed) (tr : List (Entry Msg)) (x : Rx)
    (m : RecvMore) (y : UInt32) (noAck : acksNew a (proj tr) x = false) :
    (timerResentPosition a (tr ++ [.received x m]) y).1 = (timerResentPosition a tr y).1 := by
  rw [TcpLayerTopDataProcRetransObs.timerResentPosition_snoc_received]
  simp [noAck]

/-- **The quiet frame of the timer-resent record.** -/
theorem ResentSync.append_quiet {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {es : List (Entry Msg)} (h : ResentSync row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (iss : row'.send.iss = row.send.iss)
    (una : row'.send.una = row.send.una) (smax : row'.send.max = row.send.max)
    (resentEnd : row'.send_cold.timer_resent_end = row.send_cold.timer_resent_end)
    (recovery : row'.congestion.recovery = row.congestion.recovery)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ es) (quiet : ∀ e ∈ es, Quiet e) :
    ResentSync row' inc' :=
  h.of_same four iss una smax resentEnd recovery (fun y => by
    rw [agreed, log, timerResentPosition_append_quiet _ _ _ quiet])
    (fun y => by
      change outstanding (sndState inc'.agreed (proj (entries inc'.log))) y =
        outstanding (sndState inc.agreed (proj (entries inc.log))) y
      rw [agreed, log, sndState_append_quiet _ _ _ quiet])

/-- **A retransmission timer expiry, then quiet entries** (a backoff, an ECN
hold release, a waiting first segment's backoff): the expiry records no resend
and sets the timeout bit as `bit` says; the step keeps SND.UNA, SND.MAX and the
native end. -/
theorem ResentSync.timer {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {t : Nat} {es : List (Entry Msg)} (h : ResentSync row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (iss : row'.send.iss = row.send.iss)
    (una : row'.send.una = row.send.una) (smax : row'.send.max = row.send.max)
    (resentEnd : row'.send_cold.timer_resent_end = row.send_cold.timer_resent_end)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .timerExpired t :: es)
    (quiet : ∀ e ∈ es, Quiet e)
    (bit : ((earliestOutstanding inc.agreed (proj (entries inc.log))).isSome &&
        !zeroWindowRegime inc.agreed (proj (entries inc.log))) = true ↔
      row'.congestion.recovery = .Timeout)
    (timeoutFlight : row'.congestion.recovery = .Timeout → row'.send.una.val < row'.send.max.val) :
    ResentSync row' inc' := by
  intro hf
  obtain ⟨range, bound, unsent, _, _⟩ := h (four hf)
  have hlog : entries inc'.log = (entries inc.log ++ [.timerExpired t]) ++ es := by
    rw [log]; simp
  have hpos : ∀ y, timerResentPosition inc'.agreed (entries inc'.log) y =
      ((earliestOutstanding inc.agreed (proj (entries inc.log))).isSome &&
          !zeroWindowRegime inc.agreed (proj (entries inc.log)),
        (timerResentPosition inc.agreed (entries inc.log) y).2) := fun y => by
    rw [agreed, hlog, timerResentPosition_append_quiet _ _ _ quiet, timerResentPosition_snoc_timer]
  have snd : sndState inc'.agreed inc'.proto = sndState inc.agreed inc.proto := by
    change sndState inc'.agreed (proj (entries inc'.log)) = sndState inc.agreed (proj (entries inc.log))
    rw [agreed, hlog, sndState_append_quiet _ _ _ quiet, proj_snoc_timer]
  refine ⟨fun pos start finish live => ?_, ?_, ?_, ?_, timeoutFlight⟩
  · rw [hpos, resentEnd]
    rw [una] at start
    rw [smax] at finish
    rw [snd] at live
    exact range pos start finish live
  · rw [resentEnd, smax]; exact bound
  · rw [resentEnd, smax, iss]; exact unsent
  · rw [hpos]; exact bit

/-- **An expiry with nothing outstanding** (an ECN hold release, the backoff of a
first segment held below TCP): the timeout bit stays off and the native recovery
state is kept, so it is not timeout recovery. -/
theorem ResentSync.timer_idle {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {t : Nat} {es : List (Entry Msg)} (h : ResentSync row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (iss : row'.send.iss = row.send.iss)
    (una : row'.send.una = row.send.una) (smax : row'.send.max = row.send.max)
    (resentEnd : row'.send_cold.timer_resent_end = row.send_cold.timer_resent_end)
    (recovery : row'.congestion.recovery = row.congestion.recovery)
    (idle : row.send.max.val ≤ row.send.una.val)
    (none : earliestOutstanding inc.agreed (proj (entries inc.log)) = none)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .timerExpired t :: es)
    (quiet : ∀ e ∈ es, Quiet e) :
    ResentSync row' inc' := by
  intro hf
  have notT := h.not_timeout (four hf) idle
  refine h.timer four iss una smax resentEnd agreed log quiet ?_ ?_ hf
  · rw [none, recovery]
    exact ⟨fun on => by simp at on, fun t => absurd t notT⟩
  · intro t; rw [recovery] at t; exact absurd t notT

/-- **A received segment that acknowledges nothing, on a row with nothing
outstanding** (TIME-WAIT, an idle connection), then quiet entries: the timeout bit
stays off, and the row keeps its send variables, native end and recovery state. -/
theorem ResentSync.received_idle {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)} (h : ResentSync row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (iss : row'.send.iss = row.send.iss)
    (una : row'.send.una = row.send.una) (smax : row'.send.max = row.send.max)
    (resentEnd : row'.send_cold.timer_resent_end = row.send_cold.timer_resent_end)
    (recovery : row'.congestion.recovery = row.congestion.recovery)
    (idle : row.send.max.val ≤ row.send.una.val)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .received x m :: es)
    (quiet : ∀ e ∈ es, Quiet e)
    (noAck : acksNew inc.agreed (proj (entries inc.log)) x = false) :
    ResentSync row' inc' := by
  intro hf
  have four0 := four hf
  have bit := h.bit_off four0 idle
  have notT := h.not_timeout four0 idle
  have hlog : entries inc'.log = (entries inc.log ++ [.received x m]) ++ es := by
    rw [log]; simp
  refine ResentSync.of_idle (by rw [una, smax]; exact idle)
    (by rw [resentEnd, smax]; exact (h four0).2.1)
    (by rw [resentEnd, smax, iss]; exact (h four0).2.2.1) ?_ (by rw [recovery]; exact notT) hf
  rw [agreed, hlog, timerResentPosition_append_quiet _ _ _ quiet,
    timerResentPosition_snoc_received_bit _ _ _ _ _ noAck]
  exact bit

/-- A run of reaction entries (quiet entries, loss detections) leaves the
timeout bit off: a loss detection clears it, a quiet entry keeps it. -/
theorem timerResentPosition_bit_append_reaction (a : Agreed) (y : UInt32) :
    ∀ (tr es : List (Entry Msg)), (∀ e ∈ es, Quiet e ∨ ∃ t z, e = .lossDetected t z) →
      (timerResentPosition a tr y).1 = false → (timerResentPosition a (tr ++ es) y).1 = false
  | tr, [], _, h => by simpa using h
  | tr, e :: es, q, h => by
    rw [show tr ++ e :: es = (tr ++ [e]) ++ es by simp]
    refine timerResentPosition_bit_append_reaction a y (tr ++ [e]) es
      (fun x hx => q x (List.mem_cons_of_mem e hx)) ?_
    rcases q e List.mem_cons_self with hq | ⟨t, z, rfl⟩
    · rw [timerResentPosition_snoc_quiet a tr e hq y]; exact h
    · unfold timerResentPosition
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- A fresh log of quiet entries then one received segment: no timeout bit. -/
theorem timerResentPosition_bit_quiet_received (a : Agreed) (tr : List (Entry Msg)) (x : Rx)
    (m : RecvMore) (q : ∀ e ∈ tr, Quiet e) (y : UInt32) :
    (timerResentPosition a (tr ++ [.received x m]) y).1 = false := by
  have h0 : timerResentPosition a tr y = (false, false) := by
    have := timerResentPosition_append_quiet a [] tr q y
    rw [List.nil_append, timerResentPosition_nil] at this
    exact this
  rw [TcpLayerTopDataProcRetransObs.timerResentPosition_snoc_received]
  simp [h0]

/-- A quiet `<RST>` (no SYN, FIN or text) retransmits nothing and keeps the
timer-resent observer. -/
theorem timerResentPosition_snoc_sent_rst (a : Agreed) (tr : List (Entry Msg)) (tx : Tx)
    (more : SendMore) (y : UInt32) (hq : TcpLayerTopHandshakeSynRecvRstObs.QuietRst tx) :
    timerResentPosition a (tr ++ [.sent tx more]) y = timerResentPosition a tr y := by
  rw [TcpLayerTopDataProcRetransObs.timerResentPosition_snoc_sent]
  simp [retransmits, streamSend, hq.rst]

/-- A quiet `<RST>` keeps the sending state. -/
theorem sndState_snoc_sent_rst (a : Agreed) (tr : List (Entry Msg)) (tx : Tx) (more : SendMore)
    (hq : TcpLayerTopHandshakeSynRecvRstObs.QuietRst tx) :
    sndState a (proj (tr ++ [.sent tx more])) = sndState a (proj tr) := by
  rw [TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent,
    TcpLayerTopHandshakeSynRecvRstObs.sndState_snoc_quiet a (proj tr) tx hq]

theorem established_append_quiet (a : Agreed) (tr es : List (Entry Msg))
    (q : ∀ e ∈ es, Quiet e) : established a (proj (tr ++ es)) = established a (proj tr) :=
  append_quiet_of_snoc (fun tr => established a (proj tr)) (established_snoc_quiet a) tr es q

theorem prefix_snoc_cases {α : Type} {pre tr : List α} {e : α}
    (h : pre <+: tr ++ [e]) : pre <+: tr ∨ pre = tr ++ [e] := by
  obtain ⟨suf, hs⟩ := h
  cases suf using List.reverseRecOn with
  | nil =>
    simp only [List.append_nil] at hs
    exact Or.inr hs
  | append_singleton suf' _ =>
    rw [← List.append_assoc] at hs
    exact Or.inl ⟨suf', List.append_inj_left' hs rfl⟩

/-- `syn_prefix_sync` over a run of quiet entries: a quiet entry leaves both the
deferred origin and `synAcked` unchanged. -/
theorem syn_prefix_sync_append_quiet (a : Agreed) (tr es : List (Entry Msg))
    (quiet : ∀ e ∈ es, Quiet e)
    (h : ∀ pre, pre <+: tr → ∀ o, deferredRtoOrigin a pre = some o →
      o.syn = !(sndState a (proj pre)).synAcked) :
    ∀ pre, pre <+: tr ++ es → ∀ o, deferredRtoOrigin a pre = some o →
      o.syn = !(sndState a (proj pre)).synAcked := by
  induction es generalizing tr with
  | nil => simpa only [List.append_nil] using h
  | cons e es ih =>
    rw [show tr ++ e :: es = (tr ++ [e]) ++ es by simp]
    refine ih (tr ++ [e]) (fun x hx => quiet x (List.mem_cons_of_mem e hx)) ?_
    intro pre hpre o ho
    rcases prefix_snoc_cases hpre with hp | rfl
    · exact h pre hp o ho
    · have qe := quiet e List.mem_cons_self
      rw [deferredRtoOrigin_snoc_quiet a tr e qe] at ho
      rw [sndState_snoc_quiet a tr e qe]
      exact h tr (List.prefix_refl _) o ho

/-- `syn_prefix_sync` across a timer expiry: it moves neither the deferred
origin nor `synAcked`. -/
theorem syn_prefix_sync_snoc_timer (a : Agreed) (tr : List (Entry Msg)) (t : Nat)
    (h : ∀ pre, pre <+: tr → ∀ o, deferredRtoOrigin a pre = some o →
      o.syn = !(sndState a (proj pre)).synAcked) :
    ∀ pre, pre <+: tr ++ [.timerExpired t] → ∀ o, deferredRtoOrigin a pre = some o →
      o.syn = !(sndState a (proj pre)).synAcked := by
  intro pre hpre o ho
  rcases prefix_snoc_cases hpre with hp | rfl
  · exact h pre hp o ho
  · rw [deferredRtoOrigin_snoc_timer] at ho
    have hpr : proj (tr ++ [.timerExpired t]) = proj tr := by
      unfold proj; simp [Entry.event?]
    rw [hpr]
    exact h tr (List.prefix_refl _) o ho

/-- **The quiet frame of the deferred first-handoff record.** A step that keeps
the row fields the record reads and appends only quiet entries keeps it. -/
theorem DeferredOriginRowInv.append_quiet {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    {inc inc' : Inc Msg} {es : List (Entry Msg)} (h : DeferredOriginRowInv row inc)
    (state : row'.state = row.state)
    (send : row'.send = row.send)
    (retransmit : row'.timers.retransmit = row.timers.retransmit)
    (hold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (handoff : row'.retrans.first_handoff = row.retrans.first_handoff)
    (probe : row'.retrans.probe_since = row.retrans.probe_since)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ es) (quiet : ∀ e ∈ es, Quiet e) :
    DeferredOriginRowInv row' inc' where
  unheld_deferred := fun h1 h2 h3 h4 h5 h6 => by
    rw [handoff]; rw [state] at h1 h2 h3; rw [send] at h4; rw [retransmit] at h5
    rw [hold] at h6
    exact h.unheld_deferred h1 h2 h3 h4 h5 h6
  flight_no_handoff := fun hfl => by
    rw [send] at hfl; rw [handoff]; exact h.flight_no_handoff hfl
  non_live_no_handoff := fun hnl => by
    rw [state] at hnl; rw [handoff]; exact h.non_live_no_handoff hnl
  fin_acked_no_handoff := fun hfw => by
    rw [state] at hfw; rw [handoff]; exact h.fin_acked_no_handoff hfw
  syn_prefix_sync := by
    rw [agreed, log]
    exact syn_prefix_sync_append_quiet inc.agreed (entries inc.log) es quiet h.syn_prefix_sync
  idle_probe_sync := fun h4 huna hdef o ho => by
    rw [agreed, log, append_quiet_of_snoc _ (deferredRtoOrigin_snoc_quiet inc.agreed) _ _ quiet]
      at ho
    rw [state] at h4; rw [send] at huna ⊢; rw [handoff] at hdef; rw [probe, retransmit]
    exact h.idle_probe_sync h4 huna hdef o ho
  idle_probe_far := h.idle_probe_far.of_send (fun f => state ▸ f) send handoff probe

/-- The deferred first-handoff record of a row with data outstanding and no
hand-off pending. -/
theorem DeferredOriginRowInv.of_flight {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (flight : row.send.una.val < row.send.max.val)
    (handoff : row.retrans.first_handoff = .None)
    (sync : ∀ pre, pre <+: entries inc.log → ∀ o, deferredRtoOrigin inc.agreed pre = some o →
      o.syn = !(sndState inc.agreed (proj pre)).synAcked) :
    DeferredOriginRowInv row inc where
  unheld_deferred := fun _ _ _ idle _ _ => by rw [idle] at flight; exact absurd flight (Nat.lt_irrefl _)
  flight_no_handoff := fun _ => handoff
  non_live_no_handoff := fun _ => handoff
  fin_acked_no_handoff := fun _ => handoff
  syn_prefix_sync := sync
  idle_probe_sync := fun _ idle => by rw [idle] at flight; exact absurd flight (Nat.lt_irrefl _)
  idle_probe_far := IdleProbeFar.of_flight flight

/-- **Arming the retry timer for a first segment held below TCP**
(`arm_deferred_first`): the log gains `.lowerDeferred t SND.UNA syn` with
`syn` the SYN state, the row marks the hand-off `Deferred`, starts the probe
clock at `t` in the zero-window regime and arms the timer at
`t.saturating_add(rto)`. An origin started at the clock's last value has the
saturated timer (`idle_probe_sync`'s second case). -/
theorem DeferredOriginRowInv.lowerDeferred {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    {inc inc' : Inc Msg} {t : U64} {rto : Nat}
    (sync : ∀ pre, pre <+: entries inc.log → ∀ o, deferredRtoOrigin inc.agreed pre = some o →
      o.syn = !(sndState inc.agreed (proj pre)).synAcked)
    (live : row.state ≠ .Closed ∧ row.state ≠ .Listen ∧ row.state ≠ .TimeWait)
    (finUnacked : row.state ≠ .FinWait2)
    (state : row'.state = row.state) (send : row'.send = row.send)
    (idle : row.send.una = row.send.max)
    (handoff : row'.retrans.first_handoff = .Deferred)
    (probe : row'.retrans.probe_since =
      (if row.send.una != row.send.iss then
        if row.send.window = 0#u64 then t else row.retrans.probe_since
      else row.retrans.probe_since))
    (deadline : row'.timers.retransmit.val = min (t.val + rto) seq.FAR.val)
    (flight : earliestOutstanding inc.agreed inc.proto = none)
    (noOrigin : deferredRtoOrigin inc.agreed (entries inc.log) = none)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++
      [.lowerDeferred t.val (UInt32.ofNat row.send.una.val) (decide (row.send.una = row.send.iss))])
    (synIff : (sndState inc.agreed inc.proto).synAcked = false ↔ row.send.una = row.send.iss)
    (zwIff : row.send.una ≠ row.send.iss →
      (zeroWindowRegime inc.agreed inc.proto = true ↔ row.send.window = 0#u64))
    (probeFar : IdleProbeFar row) :
    DeferredOriginRowInv row' inc' := by
  have hflight : earliestOutstanding inc.agreed (proj (entries inc.log)) = none := flight
  have horigin := deferredRtoOrigin_snoc_lowerDeferred inc.agreed (entries inc.log) t.val
    (UInt32.ofNat row.send.una.val) (decide (row.send.una = row.send.iss)) hflight noOrigin
  refine
    { unheld_deferred := fun _ _ _ _ _ _ => handoff
      flight_no_handoff := fun hfl => by
        rw [send, idle] at hfl; exact absurd hfl (Nat.lt_irrefl _)
      non_live_no_handoff := fun hnl => by
        rw [state] at hnl
        rcases hnl with h | h | h
        · exact absurd h live.1
        · exact absurd h live.2.1
        · exact absurd h live.2.2
      fin_acked_no_handoff := fun hfw => by
        rw [state] at hfw; exact absurd hfw finUnacked
      syn_prefix_sync := ?_
      idle_probe_sync := ?_
      idle_probe_far := ?_ }
  · rw [agreed, log]
    intro pre hpre o ho
    rcases prefix_snoc_cases hpre with hp | rfl
    · exact sync pre hp o ho
    · rw [horigin] at ho
      obtain rfl := Option.some.inj ho
      rw [proj_snoc_lowerDeferred]
      change decide (row.send.una = row.send.iss) = !(sndState inc.agreed inc.proto).synAcked
      by_cases h : row.send.una = row.send.iss
      · simp [h, synIff.mpr h]
      · have hacked : (sndState inc.agreed inc.proto).synAcked = true := by
          cases hs : (sndState inc.agreed inc.proto).synAcked
          · exact absurd (synIff.mp hs) h
          · rfl
        simp [h, hacked]
  · intro _ _ _ o ho
    rw [agreed, log, horigin] at ho
    obtain rfl := Option.some.inj ho
    change (if zeroWindowRegime inc.agreed inc.proto then some t.val else none) = _ ∨ _
    rw [send, probe]
    by_cases hsyn : row.send.una = row.send.iss
    · have hnotZw : zeroWindowRegime inc.agreed inc.proto = false := by
        unfold zeroWindowRegime
        rw [synIff.mpr hsyn]; rfl
      left
      simp [hnotZw, hsyn]
    · by_cases hw : row.send.window = 0#u64
      · have hzw : zeroWindowRegime inc.agreed inc.proto = true := (zwIff hsyn).mpr hw
        have hbne : (row.send.una != row.send.iss) = true := bne_iff_ne.mpr hsyn
        by_cases hfar : t = seq.FAR
        · right
          refine ⟨by simp [hfar]; exact hzw, by simp [hbne, hw, hfar], ?_⟩
          apply UScalar.eq_of_val_eq
          rw [deadline, hfar]
          omega
        · left
          simp [hzw, hsyn, hw, hbne, hfar]
      · have hnotZw : zeroWindowRegime inc.agreed inc.proto = false := by
          cases hz : zeroWindowRegime inc.agreed inc.proto
          · rfl
          · exact absurd ((zwIff hsyn).mp hz) hw
        left
        simp [hnotZw, hw]
  · -- The clock starts only past our SYN; at our SYN it keeps its old value, off.
    intro four' _ hcase
    have hsyn : row.send.una = row.send.iss := by
      rcases hcase with ⟨-, h⟩ | h
      · rw [handoff] at h; cases h
      · rw [send] at h; exact h
    rw [probe]
    simp only [hsyn, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact probeFar (by rw [state] at four'; exact four') idle (Or.inr hsyn)

/-- The deferred first-handoff record of a row with no hand-off pending and no
retransmission timer armed. -/
theorem DeferredOriginRowInv.of_none {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (handoff : row.retrans.first_handoff = .None)
    (disarmed : row.timers.retransmit = seq.FAR)
    (sync : ∀ pre, pre <+: entries inc.log → ∀ o, deferredRtoOrigin inc.agreed pre = some o →
      o.syn = !(sndState inc.agreed (proj pre)).synAcked)
    (probeFar : IdleProbeFar row) :
    DeferredOriginRowInv row inc where
  unheld_deferred := fun _ _ _ _ armed _ => absurd disarmed armed
  flight_no_handoff := fun _ => handoff
  non_live_no_handoff := fun _ => handoff
  fin_acked_no_handoff := fun _ => handoff
  syn_prefix_sync := sync
  idle_probe_sync := fun _ _ held => by rw [handoff] at held; cases held
  idle_probe_far := probeFar

/-- The deferred first-handoff record of a row with no hand-off pending, no
armed retransmission timer and no deferred origin in any prefix of its log. -/
theorem DeferredOriginRowInv.of_clear {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (handoff : row.retrans.first_handoff = .None)
    (disarmed : row.timers.retransmit = seq.FAR ∨ row.send.una ≠ row.send.max ∨
      row.ecn.timer_hold = true ∨
      (row.state = .Closed ∨ row.state = .Listen ∨ row.state = .TimeWait))
    (noOrigin : ∀ pre, pre <+: entries inc.log → deferredRtoOrigin inc.agreed pre = none)
    (probeFar : IdleProbeFar row) :
    DeferredOriginRowInv row inc where
  unheld_deferred := fun h1 h2 h3 h4 h5 h6 => by
    rcases disarmed with h | h | h | h | h | h
    · exact absurd h h5
    · exact absurd h4 h
    · rw [h] at h6; cases h6
    · exact absurd h h1
    · exact absurd h h2
    · exact absurd h h3
  flight_no_handoff := fun _ => handoff
  non_live_no_handoff := fun _ => handoff
  fin_acked_no_handoff := fun _ => handoff
  syn_prefix_sync := fun pre hpre o ho => by rw [noOrigin pre hpre] at ho; cases ho
  idle_probe_sync := fun _ _ held => by rw [handoff] at held; cases held
  idle_probe_far := probeFar

/-! ## Karn clause basics -/

/-- Timestamps on: Karn's rule is not used. -/
theorem karnUnsampled_of_stamps {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.agreed.stamps ≠ .Off) : KarnUnsampled row inc := fun _ off => absurd off h

/-- A row without a four-tuple. -/
theorem karnUnsampled_of_not_four {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ HasFourTuple row.state) : KarnUnsampled row inc := fun four => absurd four h

/-- Every once-sent stream send of the log that occupies sequence space has a settling entry
after it. -/
theorem karnUnsampled_of_ev {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ∀ i s n, (entries inc.log)[i]? = some (.sent s n) →
      streamSend inc.agreed (proj ((entries inc.log).take i)) s.seg = true →
      sentOnce inc.agreed (entries inc.log) i s → 0 < s.seg.segLen →
      KarnEv inc.agreed (entries inc.log) i) : KarnUnsampled row inc :=
  fun _ _ i s n hi hs ho hl hne => absurd (h i s n hi hs ho hl) hne

/-- A log with no send. -/
theorem karnUnsampled_of_no_sends {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ∀ e ∈ entries inc.log, ∀ z m, e ≠ .sent z m) : KarnUnsampled row inc :=
  karnUnsampled_of_ev fun _ s n hi _ _ _ =>
    absurd rfl (h _ (List.mem_of_getElem? hi) s n)

/-- A settling entry stays one as the log grows. -/
theorem KarnEv.append {a : Agreed} {tr : List (Entry Msg)} {i : Nat} (es : List (Entry Msg))
    (h : KarnEv a tr i) : KarnEv a (tr ++ es) i := by
  rcases h with ⟨k, t, r, hik, hk, hkr⟩ | ⟨k, e, hik, hk, hke, hm⟩
  · exact Or.inl ⟨k, t, r, hik, by simp only [List.length_append]; omega,
      by rw [List.getElem?_append_left hk]; exact hkr⟩
  · refine Or.inr ⟨k, e, hik, by simp only [List.length_append]; omega,
      by rw [List.getElem?_append_left hk]; exact hke, ?_⟩
    rw [List.take_append_of_le_length (Nat.le_of_lt hk)]
    exact hm

/-- A send in a log with entries that are no sends appended is a send of the old log. -/
theorem lt_of_sent_append {tr es : List (Entry Msg)} (hes : ∀ e ∈ es, ∀ z m, e ≠ .sent z m)
    {j : Nat} {z : Tx} {m : SendMore} (h : (tr ++ es)[j]? = some (.sent z m)) :
    j < tr.length := by
  by_contra hge
  rw [List.getElem?_append_right (by omega)] at h
  exact hes _ (List.mem_of_getElem? h) z m rfl

/-- **A settling step.** A step that appends entries that are no sends, one of them an RTT
sample, a loss detection or a retransmission timeout (the steps that clear the marker,
`arrive.rs` `sample_karn`, loss recovery, `output.rs` RTO): every send of the new log has
that entry after it. -/
theorem karnUnsampled_of_settle {Bf Rn : Type} {row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {es : List (Entry Msg)}
    (log : entries inc'.log = entries inc.log ++ es)
    (hes : ∀ e ∈ es, ∀ z m, e ≠ .sent z m)
    (settle : ∃ e ∈ es, (∃ t r, e = .rtt t r) ∨ (∃ t y, e = .lossDetected t y) ∨
      (∃ t, e = .timerExpired t)) : KarnUnsampled row' inc' := by
  refine karnUnsampled_of_ev fun i s n his _ _ _ => ?_
  rw [log] at his ⊢
  have hilt : i < (entries inc.log).length := lt_of_sent_append hes his
  obtain ⟨e, hmem, he⟩ := settle
  obtain ⟨p, hp, hpe⟩ := List.getElem_of_mem hmem
  have hk : (entries inc.log ++ es)[(entries inc.log).length + p]? = some e := by
    rw [List.getElem?_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem?_eq_getElem hp, hpe]
  have hklt : (entries inc.log).length + p < (entries inc.log ++ es).length := by
    simp only [List.length_append]; omega
  rcases he with ⟨t, r, rfl⟩ | ⟨t, y, rfl⟩ | ⟨t, rfl⟩
  · exact Or.inl ⟨_, t, r, by omega, hklt, hk⟩
  · exact Or.inr ⟨_, _, by omega, hklt, hk, trivial⟩
  · exact Or.inr ⟨_, _, by omega, hklt, hk, trivial⟩

#print axioms karnUnsampled_of_settle

/-- A quiet entry is no send. -/
theorem Quiet.not_sent {e : Entry Msg} (h : Quiet e) : ∀ z m, e ≠ .sent z m := by
  rintro z m rfl
  rcases h.1 with h0 | ⟨t, h0⟩
  · simp [Entry.event?] at h0
  · cases h0

/-- **A retransmission timeout** (`output.rs` RTO, which clears the marker): the log gets the
expiry, then quiet entries. -/
theorem karnUnsampled_of_timeout {Bf Rn : Type} {row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {t : Nat} {es : List (Entry Msg)}
    (log : entries inc'.log = (entries inc.log ++ [.timerExpired t]) ++ es)
    (quiet : ∀ e ∈ es, Quiet e) : KarnUnsampled row' inc' :=
  karnUnsampled_of_settle (inc := inc) (es := .timerExpired t :: es) (by rw [log]; simp)
    (fun e he z m => by
      rcases List.mem_cons.mp he with rfl | h
      · intro h'; cases h'
      · exact (quiet e h).not_sent z m)
    ⟨_, List.mem_cons_self .., Or.inr (Or.inr ⟨t, rfl⟩)⟩

#print axioms karnUnsampled_of_timeout

/-- `FastGate` over quiet entries, the clause fields kept. -/
theorem FastGate.append_quiet {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {es : List (Entry Msg)} (h : FastGate row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (state : row'.state = .SynSent ↔ row.state = .SynSent)
    (next : row'.send.next = row.send.next) (smax : row'.send.max = row.send.max)
    (recovery : row'.congestion.recovery = row.congestion.recovery)
    (recover : row'.congestion.recover = row.congestion.recover)
    (repair : row'.congestion.repair = row.congestion.repair)
    (sackA : row'.agreed.sack = row.agreed.sack)
    (resend : row'.incarnation.resend = row.incarnation.resend)
    (credit : row'.send_cold.limited_credit = row.send_cold.limited_credit)
    (budget : row'.send_cold.ep_seg_budget = row.send_cold.ep_seg_budget)
    (sent : row'.send_cold.ep_seg_sent = row.send_cold.ep_seg_sent)
    (epPartial : row'.send_cold.ep_partial = row.send_cold.ep_partial)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ es)
    (quiet : ∀ e ∈ es, Quiet e)
    (limited : (row.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0 →
      (row'.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0 := by intro h; exact h) :
    FastGate row' inc' :=
  h.of_same (limited := limited) four state next smax recovery recover repair sackA resend credit
    budget sent epPartial
    (fun _ _ he => by
      have hest : established inc.agreed inc.proto = true := by
        change established inc'.agreed (proj (entries inc'.log)) = true at he
        rw [agreed, log, established_append_quiet _ _ _ quiet] at he
        exact he
      refine ⟨hest, fun s => ?_⟩
      rw [agreed, log]
      exact s.append (append_quiet_of_snoc _ (lossEpisodeStart_snoc_quiet inc.agreed) _ _ quiet))

/-- **A timeout's rewind with data outstanding** (`retransmit_timeout`): SND.NXT back to
SND.UNA with SND.UNA and SND.MAX kept, the log gaining the expiry and then quiet entries. -/
theorem GoBackPending.of_rewind {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {t : Nat} {es : List (Entry Msg)}
    (log : entries inc'.log = entries inc.log ++ [.timerExpired t] ++ es)
    (quiet : ∀ e ∈ es, Quiet e) (agreed : inc'.agreed = inc.agreed)
    (hout : earliestOutstanding inc.agreed inc.proto = some (UInt32.ofNat row.send.una.val))
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val)
    (una : row'.send.una = row.send.una) (smax : row'.send.max = row.send.max)
    (rewind : row'.send.next.val = row'.send.una.val)
    (flightLe : row.send.max.val - row.send.una.val ≤ 1073741826) :
    GoBackPending row' inc' :=
  GoBackPending.of_timer es log (fun e he => (quiet e he).not_sent) (fun _ z hz1 _ hz2 => by
    rw [agreed]
    have hout' : earliestOutstanding inc.agreed (proj (entries inc.log)) =
        some (UInt32.ofNat row.send.una.val) := hout
    have hnxt' : (sndState inc.agreed (proj (entries inc.log))).nxt =
        UInt32.ofNat row.send.max.val := hnxt
    rw [rewind, una] at hz1
    rw [smax] at hz2
    exact ⟨by rw [hout']; exact Option.some_ne_none _,
      outstanding_of_lift hout' hnxt' hz1 hz2 (by omega)⟩)

/-- The send sequence kept across an expiry followed by quiet entries. -/
theorem GoBackPending.of_send_timer {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {t : Nat} {es : List (Entry Msg)} (h : GoBackPending row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (send : row'.send = row.send) (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ [.timerExpired t] ++ es)
    (quiet : ∀ e ∈ es, Quiet e) : GoBackPending row' inc' := by
  have hsyn : ourSyns inc'.proto = ourSyns inc.proto := by
    change ourSyns (proj (entries inc'.log)) = ourSyns (proj (entries inc.log))
    rw [log, append_quiet_of_snoc (fun tr => ourSyns (proj tr))
      (fun tr e q => ourSyns_snoc_quiet tr e q) _ _ quiet, proj_snoc_none _ _ rfl]
  refine h.of_same four send agreed ([.timerExpired t] ++ es) (by rw [log, List.append_assoc])
    (fun e he s n hs => ?_) hsyn
  rcases List.mem_append.mp he with he | he
  · simp at he; subst he; cases hs
  · exact (quiet e he).not_sent s n hs

end TcpLayerTopRowRecovery

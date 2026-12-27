import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs.End
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Row.TimerRun
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Quiet
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowRecovery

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
its current outstanding run exactly when it is in the native
`timer_resent` (RFC 5681 section 3.1). With the row matched to the log
(`RowMatchesInc`) every lifted position is outstanding, which gives
`TcpLayerTopTimersTickRtoOk.TimerResentRange`. -/
def ResentRange {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  ∀ pos, row.send.una.val ≤ pos → pos < row.send.max.val →
    outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat pos) = true →
    (timerResentPosition inc.agreed (entries inc.log) (UInt32.ofNat pos)).2 =
      decide (InRun row.send_cold.timer_resent pos)

/-- The timer-resent record of a row with a four-tuple: the timer-resent range
(`ResentRange`); the native `timer_resent` from at most one octet past SND.UNA to at
most SND.MAX (a send moves it so, `output.rs` `sent`), and empty while the SYN
has not gone (OPEN and the incarnation start from `SendCold::EMPTY`, and only a
send moves it), so seating the ISS keeps it below SND.MAX; the spec's timeout bit
of `timerResentPosition` on exactly when the native row is in timeout recovery;
and timeout recovery only with data outstanding (any ACK of new data ends it). -/
def ResentSync {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  HasFourTuple row.state →
    ResentRange row inc ∧
    (row.send_cold.timer_resent.start.val ≤ row.send.una.val + 1 ∧
      row.send_cold.timer_resent.end.val ≤ row.send.max.val) ∧
    (row.send.max = row.send.iss → row.send_cold.timer_resent = assemble.Run.EMPTY) ∧
    ((timerResentPosition inc.agreed (entries inc.log) 0).1 = true ↔
      row.congestion.recovery = .Timeout) ∧
    (row.congestion.recovery = .Timeout → row.send.una.val < row.send.max.val)

/-- With nothing outstanding the spec counts no duplicate ACK (RFC 5681 section 2: a duplicate
ACK needs "outstanding data"; the count restarts at an ACK of new data and at a timeout). The
native row counts a duplicate only with data outstanding and resets the count at an ACK that
advances SND.UNA, so with SND.UNA = SND.MAX the count is zero. -/
def DupIdle {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  HasFourTuple row.state → row.send.una = row.send.max → dupAcks inc.agreed (entries inc.log) = 0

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

/-- SND.NXT at or below SND.UNA (after a timeout's rewind, an open or a crossing SYN):
nothing to cover. -/
theorem GoBackCover.of_caught {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.send.next.val ≤ row.send.una.val) : GoBackCover row inc :=
  fun _ _ _ _ _ _ _ _ lo hi => absurd (Nat.lt_of_le_of_lt lo hi) (Nat.not_lt.mpr h)

/-- SND.NXT at SND.MAX: nothing is being sent again. -/
theorem GoBackCover.of_full {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.send.max.val ≤ row.send.next.val) : GoBackCover row inc :=
  fun _ lt => absurd (Nat.lt_of_lt_of_le lt h) (Nat.lt_irrefl _)

/-- The positions still owed again after a rewind (RFC 5681 section 3.1 go-back-N, RFC 9293
section 3.5): every lifted position from SND.NXT to SND.MAX was outstanding when a
retransmission timer expired with data outstanding and has not been taken by a stream send
since, or it is the ISS rewound by a crossing SYN (the peer's SYN is in the log) before this
side sent any <SYN,ACK>, or it is the ISS rewound by the passive SYN retry: a <SYN,ACK> went
out and the log owes one again (positions below SND.UNA are not outstanding and need no
reason). `retransmit_timeout` sets SND.NXT := SND.UNA (the ISS for the SYN) with every
position up to SND.MAX outstanding; a crossing SYN in SYN-SENT sets SND.NXT := ISS with only
our SYN outstanding; the passive SYN retry (`retry_passive_syn`) sets SND.NXT := ISS in
SYN-RECEIVED with its <SYN,ACK> sent, and the specification owes the <SYN,ACK> again
(`passiveSynRetry`); every other step moves SND.NXT up or to SND.MAX, and a send moves it
past every position it takes. -/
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
        (peerSyn inc.proto).isSome = true) ∨
      (z = row.send.iss.val ∧ (ourSyns inc.proto).any (·.isSynAck) = true ∧
        Reply.synAck ∈ owedReplies inc.agreed inc.proto)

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

/-- SND.NXT at SND.MAX: nothing is owed again. -/
theorem GoBackPending.of_full {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.send.max.val ≤ row.send.next.val) : GoBackPending row inc :=
  fun _ _ lo _ hi => absurd (Nat.lt_of_le_of_lt lo hi) (Nat.not_lt.mpr h)

/-- Nothing outstanding: nothing is owed again. -/
theorem GoBackPending.of_idle {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.send.max.val ≤ row.send.una.val) : GoBackPending row inc :=
  fun _ _ _ lo hi => absurd (Nat.lt_of_le_of_lt lo hi) (Nat.not_lt.mpr h)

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

/-- Nothing outstanding: nothing to cover. -/
theorem flightCover_of_idle {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (idle : row.send.max.val ≤ row.send.una.val) : FlightCover row inc :=
  fun _ _ hlo hhi _ _ => absurd (Nat.lt_of_le_of_lt hlo hhi) (Nat.not_lt.mpr idle)

/-- Only the SYN outstanding: nothing to cover. -/
theorem flightCover_of_syn_only {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (syn : row.send.max.val ≤ row.send.iss.val + 1) (le : row.send.iss.val ≤ row.send.una.val) :
    FlightCover row inc :=
  fun _ k hlo hhi hiss _ => absurd (show k = row.send.iss.val by omega) hiss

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

theorem fastRetransmitRecord_false_of_lt {a : Agreed} {tr : List (Entry Msg)}
    (h : limitedTransmitAllowed a tr = true) : fastRetransmitRecord a tr = false := by
  cases hf : fastRetransmitRecord a tr with
  | false => rfl
  | true =>
    have h3 := dupAcks_three_of_fastRetransmitRecord a hf
    unfold limitedTransmitAllowed at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    omega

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

/-- A run of quiet entries keeps the sending state. -/
theorem sndState_append_quiet (a : Agreed) (tr es : List (Entry Msg)) (q : ∀ e ∈ es, Quiet e) :
    sndState a (proj (tr ++ es)) = sndState a (proj tr) :=
  append_quiet_of_snoc (fun tr => sndState a (proj tr)) (fun tr e qe => sndState_snoc_quiet a tr e qe)
    tr es q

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

/-- A send in a log with entries that are no sends appended is a send of the old log. -/
theorem lt_of_sent_append {tr es : List (Entry Msg)} (hes : ∀ e ∈ es, ∀ z m, e ≠ .sent z m)
    {j : Nat} {z : Tx} {m : SendMore} (h : (tr ++ es)[j]? = some (.sent z m)) :
    j < tr.length := by
  by_contra hge
  rw [List.getElem?_append_right (by omega)] at h
  exact hes _ (List.mem_of_getElem? h) z m rfl

/-- A quiet entry is no send. -/
theorem Quiet.not_sent {e : Entry Msg} (h : Quiet e) : ∀ z m, e ≠ .sent z m := by
  rintro z m rfl
  rcases h.1 with h0 | ⟨t, h0⟩
  · simp [Entry.event?] at h0
  · cases h0

end TcpLayerTopRowRecovery

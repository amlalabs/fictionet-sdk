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
import TcpLayer.Lemmas.Row.IdleProbeFar
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RetryOwedKept
import TcpLayer.Lemmas.Row.Recovery.Base.RecoverCover
import TcpLayer.Lemmas.Row.Recovery.Base.HoldStart
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.R1
import TcpLayer.Lemmas.Row.Recovery.Retx
import TcpLayer.Lemmas.Row.Recovery.Round
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowRecovery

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

/-- **A send.** Every position of the new range was in the old range and the send does not
take it; a crossing ISS left in the range keeps no <SYN,ACK> of ours, and an ISS the passive
retry left in the range stays owed (`RetryOwedKept`). -/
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
    (log : entries inc'.log = entries inc.log ++ [.sent tx more])
    (iss : row'.send.iss = row.send.iss) (retry : RetryOwedKept row row' inc inc') :
    GoBackPending row' inc' := by
  intro hf z hz1 hzu hz2
  obtain ⟨hf0, hlo, hlu, hhi, hnot, hsyn⟩ := range hf z hz1 hzu hz2
  have hget : ∀ j, j < (entries inc.log).length →
      (entries inc'.log)[j]? = (entries inc.log)[j]? := by
    intro j hj; rw [log, List.getElem?_append_left hj]
  have htake : ∀ j, j ≤ (entries inc.log).length →
      (entries inc'.log).take j = (entries inc.log).take j := by
    intro j hj; rw [log, List.take_append_of_le_length hj]
  rcases h hf0 z hlo hlu hhi with ⟨k, t, hk, hout, hpos, hno⟩ | ⟨hz, hsa, hps⟩ |
      ⟨hz, hsa, howed⟩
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
  · exact Or.inr (Or.inl ⟨(hsyn hz hsa).1, (hsyn hz hsa).2, by
      show (peerSyn (proj (entries inc'.log))).isSome = true
      rw [log]; exact peerSyn_isSome_append hps⟩)
  · have hiss' : row'.send.iss.val = row.send.iss.val := by rw [iss]
    refine Or.inr (Or.inr ⟨by rw [iss]; exact hz, ?_,
      retry hf (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hsa howed⟩)
    show (ourSyns (proj (entries inc'.log))).any (·.isSynAck) = true
    rw [log]; exact ourSyns_synAck_append hsa

/-- The frame with the row's send sequence and four-tuple kept and our segments unchanged. -/
theorem GoBackPending.of_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : GoBackPending row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (send : row'.send = row.send)
    (agreed : inc'.agreed = inc.agreed) (es : List (Entry Msg))
    (log : entries inc'.log = entries inc.log ++ es)
    (quiet : ∀ e ∈ es, ∀ s n, e ≠ .sent s n)
    (syns : ourSyns inc'.proto = ourSyns inc.proto) (retry : RetryOwedKept row row' inc inc') :
    GoBackPending row' inc' :=
  h.of_step (fun hf _ => ⟨four hf, Nat.le_of_eq (by rw [send]), Nat.le_of_eq (by rw [send]),
    by rw [send], Nat.le_of_eq (by rw [send])⟩) agreed es log quiet (fun hs => by rw [syns]; exact hs)
    retry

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
* `r1`: `R1Row`.
* `recover_cover`: `RecoverCover`.
* `timer_start`: `TimerStart`.
* `hold_start`: `HoldStart`. -/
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
  recover_cover : RecoverCover row inc
  timer_start : TimerStart row inc
  hold_start : HoldStart row inc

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

/-- **The quiet frame of the timer-resent record.** -/
theorem ResentSync.append_quiet {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {es : List (Entry Msg)} (h : ResentSync row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (iss : row'.send.iss = row.send.iss)
    (una : row'.send.una = row.send.una) (smax : row'.send.max = row.send.max)
    (resentEnd : row'.send_cold.timer_resent = row.send_cold.timer_resent)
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
    (resentEnd : row'.send_cold.timer_resent = row.send_cold.timer_resent)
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
  · rw [resentEnd, una, smax]; exact bound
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
    (resentEnd : row'.send_cold.timer_resent = row.send_cold.timer_resent)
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
    (resentEnd : row'.send_cold.timer_resent = row.send_cold.timer_resent)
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
    (by rw [resentEnd, una, smax]; exact (h four0).2.1)
    (by rw [resentEnd, smax, iss]; exact (h four0).2.2.1) ?_ (by rw [recovery]; exact notT) hf
  rw [agreed, hlog, timerResentPosition_append_quiet _ _ _ quiet,
    timerResentPosition_snoc_received_bit _ _ _ _ _ noAck]
  exact bit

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

end TcpLayerTopRowRecovery

namespace TcpLayerTopRowsInvPlusClose

/-- `rtoStep` modifies `.estimate` only on `.rtt` or `.rttCleared`. -/
theorem rtoStep_estimate_other {M : Type} (p : RtoProfile) (a : Agreed) (st : RtoState)
    (pre : List (Entry M)) (e : Entry M)
    (hrtt : ∀ t r, e ≠ .rtt t r) (hclr : ∀ t, e ≠ .rttCleared t) :
    (rtoStep p a st (pre, e)).estimate = st.estimate := by
  unfold rtoStep
  cases e with
  | rtt t r => exact absurd rfl (hrtt t r)
  | rttCleared t => exact absurd rfl (hclr t)
  | timerExpired _ =>
    dsimp only
    split <;> (try split) <;> (try split) <;> rfl
  | _ =>
    dsimp only
    split <;> rfl

/-- Appending any entry other than `.rtt` and `.rttCleared` preserves `(rtoAfter p a tr).estimate`. -/
theorem rtoAfter_estimate_snoc {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (e : Entry M)
    (hrtt : ∀ t r, e ≠ .rtt t r) (hclr : ∀ t, e ≠ .rttCleared t) :
    (rtoAfter p a (tr ++ [e])).estimate = (rtoAfter p a tr).estimate := by
  unfold rtoAfter
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact rtoStep_estimate_other p a _ tr e hrtt hclr

end TcpLayerTopRowsInvPlusClose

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
import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Row.IdleProbeFar
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RetryOwedKept
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowRecovery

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
times a segment, at or after the timed send. A record opened from a cookie
(`inc.own.any Ev.isRebuilt`) does not time its rebuilt <SYN,ACK>, which was never really
sent at its clock (the exemption `PendingRttSamplesOkWith` and `RttPerRttOkWith` carry). So the marker is active, and of the outstanding
positions below the marker's end the send occupies only ones of the timed segment: then it
also occupies the timed segment's last octet. (The timed send is named by its log history,
not by its clock and 32-bit position: more than 2^32 octets can go at one clock value.) -/
def KarnUnsampled {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  HasFourTuple row.state → row.agreed.stamps = .Off →
    ∀ i s n, (entries inc.log)[i]? = some (.sent s n) →
      (inc.own.any Ev.isRebuilt = false ∨ s.seg.header.flags.syn = false) →
      streamSend inc.agreed (proj ((entries inc.log).take i)) s.seg = true →
      sentOnce inc.agreed (entries inc.log) i s →
      0 < s.seg.segLen →
      ¬ KarnEv inc.agreed (entries inc.log) i →
      row.karn.active = true ∧
      ∀ y : Nat, row.send.una.val ≤ y → y < row.send.max.val →
        occupies s.seg (UInt32.ofNat y) = true → y < row.karn.seq.val →
        occupies s.seg (UInt32.ofNat (row.karn.seq.val - 1)) = true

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

/-- The record carries over to a row and log that keep every part it reads. -/
theorem ResentSync.of_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : ResentSync row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (iss : row'.send.iss = row.send.iss)
    (una : row'.send.una = row.send.una) (smax : row'.send.max = row.send.max)
    (resentEnd : row'.send_cold.timer_resent = row.send_cold.timer_resent)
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
  · rw [resentEnd, una, smax]; exact bound
  · rw [resentEnd, smax, iss]; exact unsent
  · rw [positions, recovery]; exact bit
  · rw [recovery, una, smax]; exact flight

/-- A row with nothing outstanding, the native run within its bounds, the
timeout bit off and no timeout recovery. -/
theorem ResentSync.of_idle {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (idle : row.send.max.val ≤ row.send.una.val)
    (bound : row.send_cold.timer_resent.start.val ≤ row.send.una.val + 1 ∧
      row.send_cold.timer_resent.end.val ≤ row.send.max.val)
    (unsent : row.send.max = row.send.iss → row.send_cold.timer_resent = assemble.Run.EMPTY)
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
    (zero : row.send_cold.timer_resent = assemble.Run.EMPTY)
    (bit : (timerResentPosition inc.agreed (entries inc.log) 0).1 = false)
    (recovery : row.congestion.recovery ≠ .Timeout) : ResentSync row inc :=
  ResentSync.of_idle idle (by rw [zero]; simp [assemble.Run.EMPTY]) (fun _ => zero) bit recovery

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
    (resentEnd : row'.send_cold.timer_resent = row.send_cold.timer_resent)
    (recovery : row'.congestion.recovery = row.congestion.recovery) : ResentSync row' inc :=
  have zero : row.send_cold.timer_resent = assemble.Run.EMPTY := (h four).2.2.1 unsent
  have notT := h.not_timeout four (Nat.le_of_eq (congrArg UScalar.val idle.symm))
  have bit := h.bit_off four (Nat.le_of_eq (congrArg UScalar.val idle.symm))
  ResentSync.of_fresh (Nat.le_of_eq (congrArg UScalar.val una.symm))
    (by rw [resentEnd]; exact zero) bit (by rw [recovery]; exact notT)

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

/-- **The frame.** The log grows with no send that takes a position of the new range, the
new range lies within the old one, ISS is kept, no <SYN,ACK> of ours is added to a log that
had none, and a <SYN,ACK> the passive retry owes stays owed (`RetryOwedKept`). -/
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
      (ourSyns inc'.proto).any (·.isSynAck) = false)
    (retry : RetryOwedKept row row' inc inc') :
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
    ⟨k, t, hk, hout, hpos, hno⟩ | ⟨hz, hsa, hps⟩ | ⟨hz, hsa, howed⟩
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
  · exact Or.inr (Or.inl ⟨by rw [hiss]; exact hz, syns hsa, by
      show (peerSyn (proj (entries inc'.log))).isSome = true
      rw [log]; exact peerSyn_isSome_append hps⟩)
  · have hiss' : row'.send.iss.val = row.send.iss.val := by rw [hiss]
    refine Or.inr (Or.inr ⟨by rw [hiss]; exact hz, ?_,
      retry hf (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hsa howed⟩)
    show (ourSyns (proj (entries inc'.log))).any (·.isSynAck) = true
    rw [log]; exact ourSyns_synAck_append hsa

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
      (ourSyns inc'.proto).any (·.isSynAck) = false)
    (retry : RetryOwedKept row row' inc inc') :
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
    ⟨k, t, hk, hout, hpos, hno⟩ | ⟨hz, hsa, hps⟩ | ⟨hz, hsa, howed⟩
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
  · exact Or.inr (Or.inl ⟨by rw [hiss]; exact hz, syns hsa, by
      show (peerSyn (proj (entries inc'.log))).isSome = true
      rw [log]; exact peerSyn_isSome_append hps⟩)
  · have hiss' : row'.send.iss.val = row.send.iss.val := by rw [hiss]
    refine Or.inr (Or.inr ⟨by rw [hiss]; exact hz, ?_,
      retry hf (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hsa howed⟩)
    show (ourSyns (proj (entries inc'.log))).any (·.isSynAck) = true
    rw [log]; exact ourSyns_synAck_append hsa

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

theorem rtoRecoveryPoint_snoc_quiet (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (q : Quiet e) : rtoRecoveryPoint a (tr ++ [e]) = rtoRecoveryPoint a tr := by
  unfold rtoRecoveryPoint
  refine fold_snoc_quiet _ _ tr e q (fun acc hs hr => ?_)
  obtain ⟨_, ht, _, _⟩ := q
  cases e with
  | received x m => exact absurd rfl (hr x m)
  | timerExpired t => exact absurd rfl (ht t)
  | _ => rfl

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

/-! ## Karn clause basics -/

/-- Timestamps on: Karn's rule is not used. -/
theorem karnUnsampled_of_stamps {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.agreed.stamps ≠ .Off) : KarnUnsampled row inc := fun _ off => absurd off h

/-- Every once-sent stream send of the log that occupies sequence space has a settling entry
after it. -/
theorem karnUnsampled_of_ev {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ∀ i s n, (entries inc.log)[i]? = some (.sent s n) →
      streamSend inc.agreed (proj ((entries inc.log).take i)) s.seg = true →
      sentOnce inc.agreed (entries inc.log) i s → 0 < s.seg.segLen →
      KarnEv inc.agreed (entries inc.log) i) : KarnUnsampled row inc :=
  fun _ _ i s n hi _ hs ho hl hne => absurd (h i s n hi hs ho hl) hne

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

end TcpLayerTopRowRecovery

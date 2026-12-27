import TcpProtoSpec.Progress
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.Rfc.Loss.ValidTraceUntimedSnocCwndReduced
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx
open TcpLayerTopDataRfcLoss

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataTickBurst

variable {Message : Type}

/-! # Pure `TcpProtoSpec` / `HostForm` multi-event tick-burst theorems (`TcpLayerTopDataTickBurst`)

Composes `RfcTick`, `RfcTickClose`, `ProcNoPend`, `ProcBurstObs`, `ProcTail`, and
`ProcRetransObs` into the three exact multi-event trace-preservation theorems
needed by `output.Conn.tick` on open data rows:
* `tick_rto_nonClose_burst_ok`: non-closing `retransmit_timeout` burst
  `tr ++ [.timerExpired t, .congestion t c'] ++ cwndRed ++ r1Rep ++ r1Adv`
* `tick_r2_close_burst_ok`: R2-closing `retransmit_timeout` burst
  `tr ++ [.timerExpired t, .wire (.closed t .timeout), .report t .aborted]`
* `tick_idle_close_burst_ok`: user-timeout / keep-alive-closing `idle_due` burst
  `tr ++ [.wire (.closed t .timeout), .report t rep]`

100% independent of Aeneas layer structs and `RowMatchesInc`.
-/

/-! ## Local helpers (`AgreedOk`/`EventOk` for `.cwndReduced`, `reached`/`thresholds`, timestamps) -/

private theorem peerSyns_snoc_cwndReduced (p : List Event) (t : Nat) :
    peerSyns (p ++ [.cwndReduced t]) = peerSyns p := by
  unfold peerSyns
  rw [rxs_snoc_cwndReduced, withPrefix_snoc, List.findSome?_append]
  cases List.findSome?
      (fun pe => match pe.2 with
        | .received r =>
          if r.seg.isSynAck && (r.d.action == .process || crossingSynAck pe.1 r) then some r.seg
          else none
        | _ => none) (withPrefix p) <;> simp

private theorem crossingAckSeen_snoc_cwndReduced (p : List Event) (t : Nat) :
    crossingAckSeen (p ++ [.cwndReduced t]) = crossingAckSeen p :=
  TcpProtoSpec.Progress.crossingAckSeen_snoc_other p _ rfl rfl

theorem agreedOk_snoc_cwndReduced (v : IpVersion) (r : Nat) (p : List Event) (t : Nat) (a : Agreed)
    (h : AgreedOk v r p a) :
    AgreedOk v r (p ++ [.cwndReduced t]) a := by
  have hps : peerSyn (p ++ [.cwndReduced t]) = peerSyn p := by
    unfold peerSyn; rw [rxs_snoc_cwndReduced]
  have hos : ourSyns (p ++ [.cwndReduced t]) = ourSyns p := ourSyns_snoc_cwndReduced p t
  have hpss : peerSyns (p ++ [.cwndReduced t]) = peerSyns p := peerSyns_snoc_cwndReduced p t
  have hhs : handshakeSeen (p ++ [.cwndReduced t]) = handshakeSeen p := by
    unfold handshakeSeen; rw [hps, hos]
  have hcs : crossingSyns (p ++ [.cwndReduced t]) = crossingSyns p := by
    unfold crossingSyns; rw [hos, rxs_snoc_cwndReduced]
  have hws : windowScaleSeen (p ++ [.cwndReduced t]) = windowScaleSeen p := by
    unfold windowScaleSeen; rw [hos, hpss]
  have hcos : crossingOptionsSettled (p ++ [.cwndReduced t]) = crossingOptionsSettled p := by
    unfold crossingOptionsSettled; rw [crossingAckSeen_snoc_cwndReduced, hos, hpss]
  unfold AgreedOk at h ⊢
  rw [hps, hhs, hpss, hos, hcs, hws, hcos]
  exact h

theorem eventOk_cwndReduced_of_open {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {a : Agreed} {p : List Event} {t : Nat}
    (hvu : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (hend : ended p = false)
    (hrst : awaitingRstClose p = false)
    (hab : pendingAbort a p = false)
    (hla : lastAck a p = true → ourFinAcked a p = false)
    (htw : timeWait a p = false) :
    EventOk net (cfgOf secret) a (p, .cwndReduced t) := by
  have hag := TcpLayerTopHandshakeReclaim.agreedOk_of_validTraceUntimed hvu
  exact ⟨agreedOk_snoc_cwndReduced net.version (cfgOf secret).rcvShiftWanted p t a hag,
    hend,
    (fun h => by rw [hrst] at h; cases h),
    (fun h => by rw [hab] at h; cases h),
    (fun h hf => by rw [hla h] at hf; cases hf),
    (fun h _ => by rw [htw] at h; cases h),
    trivial⟩

/-- `eventOk_cwndReduced_of_open` for the window cut a processed receive `x` owes, with no
TIME-WAIT premise. The receive was itself a correct next entry, so when the log is in TIME-WAIT
after it the timer runs past `x.t`: it started at `x.t` when `x` entered TIME-WAIT or restarted
the timer, and otherwise `x` came before the expiry (at or after it the entry must be the
deletion, RFC 9293 section 3.10.8). RFC 3168 section 6.1.2 reduces the window on the ACK's
ECN-Echo in the ACK processing, before the FIN moves the state (Linux `tcp_ack` calls
`tcp_enter_cwr` before `tcp_fin`), so the cut on the way into TIME-WAIT is a correct entry. -/
theorem eventOk_cwndReduced_of_rx {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {a : Agreed} {p : List Event} {x : Rx}
    (hvu : ValidTraceUntimed cfgOf secret net tolPpm a (p ++ [.received x]))
    (hend : ended (p ++ [.received x]) = false)
    (hrst : awaitingRstClose (p ++ [.received x]) = false)
    (hab : pendingAbort a (p ++ [.received x]) = false)
    (hla : lastAck a (p ++ [.received x]) = true → ourFinAcked a (p ++ [.received x]) = false) :
    EventOk net (cfgOf secret) a (p ++ [.received x], .cwndReduced x.t) := by
  have hag := TcpLayerTopHandshakeReclaim.agreedOk_of_validTraceUntimed hvu
  refine ⟨agreedOk_snoc_cwndReduced net.version (cfgOf secret).rcvShiftWanted _ x.t a hag,
    hend,
    (fun h => by rw [hrst] at h; cases h),
    (fun h => by rw [hab] at h; cases h),
    (fun h hf => by rw [hla h] at hf; cases hf),
    ?_, trivial⟩
  intro htw hlate
  dsimp only at htw hlate
  have hfold : twAnchor a (p ++ [.received x]) =
      if timeWait a (p ++ [.received x]) then
        (if !timeWait a p then x.t else if restartsTimeWait a p x then x.t else twAnchor a p)
      else twAnchor a p := by
    unfold twAnchor
    rw [TcpProtoSpec.Progress.withPrefix_append, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    rfl
  rw [hfold, htw] at hlate
  have hmsl : 0 < 2 * mslMs := by unfold mslMs; omega
  cases hpre : timeWait a p with
  | false =>
    simp [hpre, Event.time] at hlate; omega
  | true =>
    by_cases hr : restartsTimeWait a p x
    · simp [hpre, hr, Event.time] at hlate; omega
    · simp [hpre, hr, Event.time] at hlate
      have hev := hvu.2.2.2.2.2.2.2.2.2.2 (p, .received x)
        (by rw [TcpProtoSpec.Progress.withPrefix_append]; simp)
      obtain ⟨t, ht⟩ := hev.2.2.2.2.2.1 hpre (by simp only [Event.time]; omega)
      cases ht

theorem entry_event?_time {e : Entry Message} {ev : Event} (h : e.event? = some ev) :
    ev.time = e.time := by
  cases e with
  | wire _ | sent _ _ | received _ _ => simp [Entry.event?] at h; subst h; rfl
  | user _ uc =>
    cases uc with
    | close => simp [Entry.event?] at h; subst h; rfl
    | _ => simp [Entry.event?] at h
  | _ => simp [Entry.event?] at h

theorem proj_time_le_of_all {tr : List (Entry Message)} {t : Nat}
    (htime : ∀ x ∈ tr, x.time ≤ t) :
    ∀ last, (proj tr).getLast? = some last → last.time ≤ t := by
  intro last hlast
  have hmem : last ∈ proj tr := List.mem_of_getLast? hlast
  unfold proj at hmem
  rw [List.mem_filterMap] at hmem
  obtain ⟨e, he, hev⟩ := hmem
  rw [entry_event?_time hev]
  exact htime e he

#print axioms agreedOk_snoc_cwndReduced
#print axioms eventOk_cwndReduced_of_open
end TcpLayerTopDataTickBurst
